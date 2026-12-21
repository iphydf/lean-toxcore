import Tox.Session.Types

/-!
The `Session` layer: authenticated, encrypted connections to identity keys shared
by `Messaging` and `Conference`.

`Session` tracks per-caller references so a conference release can never drop a
messaging contact, discovers node IDs and relays through `Rendezvous`, routes
packets through the `Overlay` node endpoint, manages keep-alive pings and relay
sharing, and holds back reliable packets in the session window when the client
has no window space.
-/

namespace Tox.Session

open Crypto Framework Net Wire

section Helpers

variable {β σ : Type} [WireBytes β]

private def allocEpoch {ε : Type} : Handler β σ (Below β) ε (State β σ) Epoch := do
  let s ← get
  set { s with nextEpoch := s.nextEpoch + 1 }
  return ⟨s.nextEpoch⟩

private def storePeer {ε : Type} (key : PublicKey β .identity) (l : PeerEntry β σ) :
    Handler β σ (Below β) ε (State β σ) Unit :=
  modify fun s => s.putPeer key l

private def recordCount {ε : Type} (type : UInt8) (bytes : Nat) :
    Handler β σ (Below β) ε (State β σ) Unit :=
  modify fun s => { s with counts := s.counts.record type bytes }

/-- Remove `node` from the overlay endpoint only when `key` is the sole claimant. -/
private def removeEndpointPeerIfSole {ε : Type} (key : PublicKey β .identity)
    (node : PublicKey β .node) : Handler β σ (Below β) ε (State β σ) Unit := do
  let s ← get
  if s.isSoleDhtOwner node key then
    Handler.ask (Overlay.EndpointOp.removePeer s.nodeEndpoint node)

private def sendWire {ε : Type} (node : PublicKey β .node) (purpose : Overlay.Purpose)
    (pkt : SessionPacket β) : Handler β σ (Below β) ε (State β σ) Overlay.SentRoutes := do
  let endpoint := (← get).nodeEndpoint
  Handler.ask (Overlay.EndpointOp.send endpoint node purpose (Wire.encode pkt))

/-- Send a `0x1b` data packet and record its inner kind and unpadded size when
at least one route accepts it. -/
private def sendDataWire {ε : Type} (node : PublicKey β .node) (pkt : CryptoData β)
    (type : UInt8) (innerBytes : Nat) :
    Handler β σ (Below β) ε (State β σ) Overlay.SentRoutes := do
  let sent ← sendWire node .data (.data pkt)
  if sent.any then recordCount type innerBytes
  return sent

/-- Send a setup packet, falling back to `replyRoute` when it is an OOB route
and the endpoint has not yet selected a route. -/
private def sendSetupWire {ε : Type} (node : PublicKey β .node) (pkt : SessionPacket β)
    (replyRoute : Option (Overlay.Route β .node) := none) :
    Handler β σ (Below β) ε (State β σ) Overlay.SentRoutes := do
  let endpoint := (← get).nodeEndpoint
  let wire := Wire.encode pkt
  let sent ← Handler.ask (Overlay.EndpointOp.send endpoint node .setup wire)
  if sent.any then return sent
  match replyRoute with
  | some r@(.oob ..) =>
    let ok ← Handler.ask (Overlay.EndpointOp.sendOn endpoint r wire)
    return if ok then { relay := true } else sent
  | _ => return sent

/-- Tie a few of the stored relays of a contact. We start at a random one, because some of them may
not work any more. -/
private def assignStoredRelays {ε : Type} (node : PublicKey β .node)
    (relays : BoundedArray maxStoredRelays (NodeInfo β)) (first : Nat := 0) :
    Handler β σ (Below β) ε (State β σ) Unit := do
  let endpoint := (← get).nodeEndpoint
  let mut tied := 0
  for relay in relays.items.extract first relays.size ++ relays.items.extract 0 first do
    if tied ≥ initialPeerRelays then break
    let added ← Handler.ask (Overlay.EndpointOp.addPeerRelay endpoint node relay)
    if added then tied := tied + 1

/-- Register `node` with `Rendezvous` and the overlay endpoint. This also ties up to
`initialPeerRelays` stored relays. -/
private def attachNodeId {ε : Type} (key : PublicKey β .identity)
    (node : PublicKey β .node) (seedAddr : Option SocketAddr)
    (relays : BoundedArray maxStoredRelays (NodeInfo β)) :
    Handler β σ (Below β) ε (State β σ) (Option Transport) := do
  let endpoint := (← get).nodeEndpoint
  Handler.ask (Rendezvous.Op.setNodeId key node)
  let route ← Handler.ask (Overlay.EndpointOp.addPeer endpoint node seedAddr)
  assignStoredRelays node relays
  return route

private def maybeEmitWindow (key : PublicKey β .identity) (epoch : Epoch)
    (prev : Nat × Bool) (l : PeerEntry β σ) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  if windowGrew prev l then
    if let some (a, e, live) := l.live? then
      if live.windowNotifyAt.isSome then
        storePeer key (l.withLive a e { live with windowNotifyAt := none })
    Handler.tell (.window key epoch)

/-- Store new state for the established session `a`. Tell the client if the window
grew. -/
private def storeLive (key : PublicKey β .identity) (old : PeerEntry β σ)
    (a : ActiveSession β σ) (e : Established β σ) (live : LiveState) (emitWindow : Bool := true) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let l := old.withLive a e live
  storePeer key l
  if emitWindow then maybeEmitWindow key a.epoch old.windowSnapshot l

private def updateRouteAndAddr (key : PublicKey β .identity) (l : PeerEntry β σ)
    (newRoute : Option Transport) (newAddr : Option SocketAddr) (clearAddr : Bool)
    (now : Time) : Handler β σ (Below β) (Event β) (State β σ) (PeerEntry β σ) := do
  let oldRoute := l.route
  let oldAddr := l.dhtAddr
  let addr : Option KnownAddr :=
    match newAddr with
    | some a => some ⟨a, now⟩
    | none => if clearAddr then none else l.addr
  let session :=
    l.session.map fun a =>
      match a.established? with
      | some (e, live) =>
        let e :=
          if oldRoute != newRoute then { e with pacing := e.pacing.onRouteChanged now } else e
        let live :=
          match newRoute with
          | some r => { live with lastRoute := r }
          | none => live
        a.withEstablished e live
      | none => a
  let l' := { l with route := newRoute, addr, session }
  if oldRoute != newRoute then Handler.tell (.route key newRoute)
  if oldAddr != l'.dhtAddr then Handler.tell (.addr key l'.dhtAddr)
  return l'

/-- Clear `key`'s DHT node ID in `Rendezvous`, local state, and optionally the
overlay endpoint (when `key` is the sole claimant). -/
private def detachNodeId (key : PublicKey β .identity) (node : PublicKey β .node)
    (removeEndpoint : Bool) (now : Time) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  if removeEndpoint then
    removeEndpointPeerIfSole key node
  Handler.ask (Rendezvous.Op.clearNodeId key)
  match (← get).peers.get? key with
  | some l =>
    let l := { l with dht := none, session := none, reconnectAt := none, forwardedRelays := 0 }
    let l ← updateRouteAndAddr key l none none true now
    storePeer key l
  | none =>
    modify fun st => { st with byNodeId := State.eraseDhtOwner st.byNodeId (some node) key }

@[inline] private def directAddrOf : Overlay.Route β .node → Option SocketAddr
  | .direct a => some a
  | _ => none

/-- Keep the existing endpoint entry only when a packet arrived through a relay on
the connection for `node` itself. `Overlay.Endpoint.authRelay` cannot reassign a relay after
`removePeer` disconnects it. -/
@[inline] private def keepRelayEndpoint (route : Overlay.Route β .node)
    (node : PublicKey β .node) : Bool :=
  match route with
  | .relay _ peer => peer == node
  | _ => false

@[inline] private def oobSenderOk (route : Overlay.Route β .node)
    (nodeId : PublicKey β .node) : Bool :=
  match route with
  | .oob _ sender _ => nodeId == sender
  | _ => true

private def applyAuth (key : PublicKey β .identity) (node : PublicKey β .node)
    (route : Overlay.Route β .node) (l : PeerEntry β σ) (now : Time) :
    Handler β σ (Below β) (Event β) (State β σ) (PeerEntry β σ) := do
  let endpoint := (← get).nodeEndpoint
  let newRoute ← Handler.ask (Overlay.EndpointOp.authenticated endpoint node route)
  updateRouteAndAddr key l newRoute (directAddrOf route) false now

/-- Note on which route we heard the peer. -/
private def noteRoute (l : PeerEntry β σ) (route : Overlay.Route β .node) (type : UInt8)
    (now : Time) : Handler β σ (Below β) (Event β) (State β σ) (PeerEntry β σ) := do
  let some (a, e, live) := l.live? | return l
  let watch ←
    match route with
    | .relay relay _ =>
      let routes ← Handler.ask (Overlay.EndpointOp.routes (← get).nodeEndpoint a.node)
      if routes[0]? == some route then pure e.watch.hear
      else
        let watch := if isReliable type then e.watch.reportOn now relay else e.watch
        pure <| if routes[0]?.any (· matches .relay ..) then watch
          else watch.answer (now + e.pacing.patience) relay
    | _ => pure e.watch.hear
  return l.withLive a { e with watch } live

private def refreshSelfConnection : Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let s ← get
  let next := computeSelfConnection s.announced s.reach
  if next != s.selfConn then
    set { s with selfConn := next }
    Handler.tell (.selfConnection next)

@[inline] private def canResend (e : Established β σ) : Bool :=
  !e.delivery.sendBlocked && e.delivery.hasUnsent && e.pacing.credit > 0

/-- Take the ready reliable packets of one peer, while `clientWindow` allows. -/
private def takeReady {ε : Type} (l : PeerEntry β σ) (now : Time) :
    Handler β σ (Below β) ε (State β σ) (PeerEntry β σ × Array (UInt8 × β)) := do
  let some (a, e, live) := l.live? | return (l, #[])
  let mut delivery := e.delivery
  let mut ready := #[]
  for _ in [0 : windowCapacity] do
    if !delivery.hasPending then break
    if !(← Handler.takeWindow 1) then break
    let some (kind, payload, next) := delivery.popPending now | break
    delivery := next
    ready := ready.push (kind, payload)
  return (if ready.isEmpty then l else l.withLive a { e with delivery } live, ready)

/-- Hand up ready reliable packets while `clientWindow` allows. We take one packet of each
peer in turn. Returns the next peer if the window closes. -/
private def deliverReady (keys : Array (PublicKey β .identity)) (now : Time) :
    Handler β σ (Below β) (Event β) (State β σ) (Option (PublicKey β .identity)) := do
  let mut active := keys
  for _ in [0 : windowCapacity] do
    let mut waiting := #[]
    for key in active do
      let some l := (← get).peers.get? key | continue
      let some (a, e, live) := l.live? | continue
      if !e.delivery.hasPending then continue
      if !(← Handler.takeWindow 1) then return some key
      let some (kind, payload, delivery) := e.delivery.popPending now | continue
      Handler.tell (.reliable key a.epoch kind payload)
      storePeer key (l.withLive a { e with delivery } live)
      if delivery.hasPending then waiting := waiting.push key
    if waiting.isEmpty then break
    active := waiting
  return none

end Helpers

section CryptoOps

variable {β σ : Type} [WireBytes β] [Primitives β σ]

private def sendCloseQuiet {ε : Type} (node : PublicKey β .node) (e : Established β σ) :
    Handler β σ (Below β) ε (State β σ) Unit := do
  if let some (pkt, _) := e.sealClose then
    discard <| sendDataWire node pkt dataClose 1

private def sendUnconfirmedSetup {ε : Type} (node : PublicKey β .node)
    (u : Unconfirmed β σ) (now : Time)
    (replyRoute : Option (Overlay.Route β .node) := none) :
    Handler β σ (Below β) ε (State β σ) (Unconfirmed β σ) := do
  let some (pkt, _, _) := u.setupPacket? | return u
  let sent ← sendSetupWire node pkt replyRoute
  return u.markSetupSent now sent.any

private def sendUnconfirmedRequest {ε : Type} (node : PublicKey β .node)
    (u : Unconfirmed β σ) (now : Time) :
    Handler β σ (Below β) ε (State β σ) (Unconfirmed β σ) := do
  let some (pkt, u) := u.sealRequest | return u.markRequestResult now false
  let sent ← sendDataWire node pkt dataRequest 1
  return u.markRequestResult now sent.any

private def sendEstablishedRequest {ε : Type} (node : PublicKey β .node)
    (e : Established β σ) (now : Time) :
    Handler β σ (Below β) ε (State β σ) (Established β σ) := do
  let some (pkt, innerBytes, e) := e.sealRequest (← get).roomLeft
    | return { e with delivery := e.delivery.markRequestResult now false false }
  let sent ← sendDataWire node pkt dataRequest innerBytes
  return { e with delivery := e.delivery.markRequestResult now sent.any sent.direct }

/-- Send a packet of an established session on this route. -/
private def sendElsewhere {ε : Type} (route : Overlay.Route β .node) (pkt : CryptoData β)
    (type : UInt8) (innerBytes : Nat) : Handler β σ (Below β) ε (State β σ) Unit := do
  let wire := Wire.encode (SessionPacket.data pkt)
  if ← Handler.ask (Overlay.EndpointOp.sendOn (← get).nodeEndpoint route wire) then
    recordCount type innerBytes

/-- Get all relays that connect us to `node` if we use one and have a choice. The current one is the
first. -/
private def relayChoice {ε : Type} (node : PublicKey β .node) :
    Handler β σ (Below β) ε (State β σ) (Array (PublicKey β .node)) := do
  let routes ← Handler.ask (Overlay.EndpointOp.routes (← get).nodeEndpoint node)
  if !routes[0]?.any (· matches .relay ..) then return #[]
  let relays := routes.filterMap fun | .relay relay _ => some relay | _ => none
  return if relays.size < 2 then #[] else relays

/-- Send the peer a cookie request through each of these relays. -/
private def questionOn {ε : Type} (node : PublicKey β .node) (relays : Array (PublicKey β .node))
    (now : Time) : Handler β σ (Below β) ε (State β σ) (Array (Question β)) :=
  relays.filterMapM fun relay => do
    let s ← get
    let echo ← Handler.randU64
    let some req ← Session.makeCookieRequest s.nodeHandle s.nodePub s.idPub node echo
      | return none
    let wire := Wire.encode (SessionPacket.cookieRequest req)
    discard <| Handler.ask (Overlay.EndpointOp.sendOn s.nodeEndpoint (.relay relay node) wire)
    return some { relay, echo, asked := now }

/-- Send the oldest and the newest packet on the way on all other routes. We can't know which one
still works. If there's no other relay, try those that we stored. One that failed earlier may work
again. If we use a relay, also ask on all of them. -/
private def askElsewhere {ε : Type} (node : PublicKey β .node)
    (relays : BoundedArray maxStoredRelays (NodeInfo β)) (e : Established β σ) (now : Time) :
    Handler β σ (Below β) ε (State β σ) (Established β σ) := do
  let endpoint := (← get).nodeEndpoint
  let others := (← Handler.ask (Overlay.EndpointOp.routes endpoint node)).toList.drop 1
  let mut e := e
  for route in others do
    for number in e.delivery.ends do
      if let some (pkt, type, innerBytes, e') := e.sealQueued number then
        e := e'
        sendElsewhere route pkt type innerBytes
  let checks ← questionOn node (← relayChoice node) now
  let earlier := if e.pacing.silences == 0 then #[] else e.watch.checks
  Handler.ask (Overlay.EndpointOp.checkRelays endpoint node e.pacing.patience)
  if !others.any (· matches .relay ..) then
    assignStoredRelays node relays (← Handler.randBelow relays.size)
  return { e with watch.checks := checks ++ earlier }

/-- Send as many unsent packets as `e.pacing.credit` allows if we aren't blocked, stopping
on the first send failure and marking `sendBlocked`. -/
private def resendPending {ε : Type} (node : PublicKey β .node) (e : Established β σ)
    (now : Time) : Handler β σ (Below β) ε (State β σ) (Established β σ) := do
  if !canResend e then return e
  let mut e := e
  for num in e.delivery.nextUnsent e.pacing.credit do
    match e.sealQueued num with
    | none =>
      e := { e with delivery := { e.delivery with unsent := e.delivery.unsent.erase num } }
    | some (pkt, kind, innerBytes, e') =>
      let sent ← sendDataWire node pkt kind innerBytes
      e := e'.markSendResult num now sent.any sent.direct
      if !sent.any then break
  return e

/-- Attempt to transmit a new reliable packet immediately, and enqueue it. The
outgoing nonce stays advanced even when no route accepts the packet. Failed
sends cost no credit, because `resendPending` pays when the packet actually goes
out. When a send clears `sendBlocked`, queued unsent packets are retried right
away. -/
private def enqueueAndSend {ε : Type} (node : PublicKey β .node) (e : Established β σ)
    (cls : SendClass) (type : UInt8) (payload : β) (now : Time) :
    Handler β σ (Below β) ε (State β σ) (Except Refused (UInt32 × Established β σ)) := do
  if let some refused := e.delivery.refusal? cls payload (e.pacing.room e.delivery.flight) then
    return .error refused
  let number := e.delivery.send.stop
  -- Wait behind packets that haven't left. The peer delivers them in order anyway.
  if e.delivery.isHeld then return .ok (number, ← resendPending node (e.hold type payload now) now)
  let some (pkt, sealed) := e.sealNext type payload | return .error .tooLarge
  let sent ← sendDataWire node pkt type (1 + WireBytes.size payload)
  let next := sealed.append type payload now sent.any sent.direct
  if e.delivery.sendBlocked && sent.any then
    return .ok (number, ← resendPending node next now)
  return .ok (number, next)

private def sendSetupStep {ε : Type} (a : ActiveSession β σ) (now : Time)
    (replyRoute : Option (Overlay.Route β .node) := none) :
    Handler β σ (Below β) ε (State β σ) (ActiveSession β σ) := do
  let some (pkt, _, _) := a.state.setupPacket? | return a
  let sent ← sendSetupWire a.node pkt replyRoute
  return a.markSetupSent now sent.any

/-- Start a new outgoing session for `key` if it has a node ID and no active
session. -/
private def startSession {ε : Type} (key : PublicKey β .identity)
    (replyRoute : Option (Overlay.Route β .node) := none) :
    Handler β σ (Below β) ε (State β σ) Unit := do
  let s ← get
  let some l := s.peers.get? key | return
  if l.session.isSome then return
  let some node := l.nodeId | return
  if l.route.isNone then
    assignStoredRelays node l.relays (← Handler.randBelow l.relays.size)
  let some req ← Session.startOutgoing s.nodeHandle s.nodePub s.idPub node | return
  let epoch ← allocEpoch
  let now ← Handler.now
  let a ← sendSetupStep ⟨epoch, node, .requesting req, ()⟩ now replyRoute
  let some l := (← get).peers.get? key | return
  storePeer key { l with session := some a, reconnectAt := none }

/-- Adopt an initial unauthenticated node ID when `l.dht` is `none` (used from
`call`, so it emits no events). -/
private def adoptNodeIdQuiet (key : PublicKey β .identity) (node : PublicKey β .node) :
    Handler β σ (Below β) Empty (State β σ) Unit := do
  let s ← get
  if !s.canClaimDht node key then return
  let some l := s.peers.get? key | return
  if l.dht.isSome then return
  let now ← Handler.now
  let route ← attachNodeId key node l.dhtAddr l.relays
  storePeer key { l with dht := some ⟨node, now, false⟩, route, reconnectAt := none }
  startSession key

/-- Record a TCP relay learned for `key`, applying the loopback rewrite rule.
Before a node ID is known, skips forwarding loopback relays and caps
`NetOp.addSharedRelay` calls per peer at `initialPeerRelays`. -/
private def addContactRelay {ε : Type} (key : PublicKey β .identity) (relay : NodeInfo β) :
    Handler β σ (Below β) ε (State β σ) Unit := do
  let s ← get
  let some l := s.peers.get? key | return
  let relay ←
    if relay.addr.ip.isLoopback && l.nodeId == some relay.key && relay.key != s.nodePub then
      match l.dhtAddr with
      | some addr => pure { relay with addr := { relay.addr with ip := addr.ip } }
      | none => return
    else pure relay
  let isNew := !l.relays.any (·.key == relay.key)
  let kept := l.relays.items.filter (·.key != relay.key)
  let relays := BoundedArray.truncate (#[relay] ++ kept)
  match l.nodeId with
  | some node =>
    storePeer key { l with relays }
    discard <| Handler.ask (Overlay.EndpointOp.addPeerRelay s.nodeEndpoint node relay)
  | none =>
    if isNew && !relay.addr.ip.isLoopback && l.forwardedRelays < initialPeerRelays then
      storePeer key { l with relays, forwardedRelays := l.forwardedRelays + 1 }
      Handler.ask (Overlay.NetOp.addSharedRelay relay)
    else
      storePeer key { l with relays }

private def sendAlive (key : PublicKey β .identity) (now : Time) (emitWindow : Bool := true) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let some l := (← get).peers.get? key | return
  let some (a, e, live) := l.live? | return
  match ← enqueueAndSend a.node e .alive dataAlive WireBytes.empty now with
  | .ok (_, e) =>
    storeLive key l a e { live with pingSent := now, pingWaitingWindow := false } emitWindow
  | .error _ =>
    storePeer key (l.withLive a e { live with pingWaitingWindow := true })

/-- Send up to `sharedRelayBatch` of our connected relays to `key` without
storing them in `l.relays`. Pauses until `Overlay.Event.sharedRelays` when no
relays are connected. -/
private def tryShareRelays (key : PublicKey β .identity) (now : Time) (emitWindow : Bool := true) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let s ← get
  let some l := s.peers.get? key | return
  let some (a, e, live) := l.live? | return
  let nodes := s.sharedRelays
  if nodes.isEmpty then
    storePeer key (l.withLive a e { live with relaysWaiting := .noRelays })
    return
  let first := l.relaysIndex % nodes.size
  let batch := (nodes.extract first nodes.size ++ nodes.extract 0 first).extract 0 sharedRelayBatch
  let nextIdx := (first + batch.size) % nodes.size
  for relay in batch do
    discard <| Handler.ask (Overlay.EndpointOp.addPeerRelay s.nodeEndpoint a.node relay)
  let codec : Codec β .toEnd (Array (AnyNode β)) :=
    Codec.untilEnd sharedRelayBatch (Wire.codec (β := β) (α := AnyNode β))
  let payload := codec.encode (batch.map AnyNode.ofTcp)
  match ← enqueueAndSend a.node e .unpaced dataShareRelays payload now with
  | .ok (_, e) =>
    storeLive key { l with relaysIndex := nextIdx } a e
      { live with relaysSent := some now, relaysWaiting := .none } emitWindow
  | .error _ =>
    storePeer key (l.withLive a e { live with relaysWaiting := .noWindow })

/-- Close the active session on `key`, optionally sending `PACKET_ID_KILL` and
scheduling a reconnect. -/
private def closeSession (key : PublicKey β .identity) (sendClose scheduleReconnect : Bool)
    (now : Time) : Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let some l := (← get).peers.get? key | return
  let some a := l.session | return
  let wasEst := a.state.isEstablished
  if sendClose then
    if let some (e, _) := a.established? then
      sendCloseQuiet a.node e
  let reconnectAt :=
    if scheduleReconnect && l.dht.isSome then
      some (now + l.cfg.sendInterval.positive)
    else none
  let dht := if wasEst then l.dht.map ({ · with seenAt := now }) else l.dht
  storePeer key { l with session := none, reconnectAt, dht }
  if wasEst then
    Handler.ask (Rendezvous.Op.setOnline key false)
    Handler.tell (.down key a.epoch)

/-- Move `key` to `newNode`, closing any old session on a different node ID and
clearing any stale cached address. Unverified claims may share `newNode` with
other unverified claimants up to `maxDhtClaimants`, and fail against a verified
owner. A verified claim detaches every other claimant and clears `Rendezvous`.
When `keepEndpoint` is false, a displaced endpoint entry is removed and re-added to drop
stale relays and addresses. -/
private def moveNodeId (key : PublicKey β .identity) (newNode : PublicKey β .node)
    (initialAddr : Option SocketAddr) (verified keepEndpoint : Bool) (now : Time) :
    Handler β σ (Below β) (Event β) (State β σ) Bool := do
  let s ← get
  if newNode == s.nodePub then return false
  let some l := s.peers.get? key | return false
  if !verified && !s.canClaimDht newNode key then return false
  if verified then
    let conflicts := s.otherDhtOwners newNode key
    if !conflicts.isEmpty then
      for owner in conflicts do
        closeSession owner false false now
        detachNodeId owner newNode false now
      if !keepEndpoint then
        Handler.ask (Overlay.EndpointOp.removePeer s.nodeEndpoint newNode)
  let oldNode := l.nodeId
  let changed := oldNode.isSome && oldNode != some newNode
  if changed then
    closeSession key true false now
    if let some old := oldNode then
      removeEndpointPeerIfSole key old
  let some l := (← get).peers.get? key | return false
  let seedAddr := if changed then initialAddr else initialAddr <|> l.dhtAddr
  let newRoute ← attachNodeId key newNode seedAddr l.relays
  let l := { l with dht := some ⟨newNode, now, verified⟩, reconnectAt := none, missedNode := none }
  let l ← updateRouteAndAddr key l newRoute initialAddr changed now
  storePeer key l
  return true

/-- Ensure `key` is the sole verified owner of `node`, displacing any competing
claimants and moving from any prior node ID. -/
private def claimVerifiedNode (key : PublicKey β .identity) (node : PublicKey β .node)
    (route : Overlay.Route β .node) (now : Time) :
    Handler β σ (Below β) (Event β) (State β σ) Bool := do
  let s ← get
  let some l := s.peers.get? key | return false
  if l.nodeId == some node && (s.otherDhtOwners node key).isEmpty then
    return true
  moveNodeId key node (directAddrOf route) true (keepRelayEndpoint route node) now

/-- Retry setup, `dataRequest`, and queued packets that were waiting for a route
or relay buffer room. The request also tells the peer what got lost before that. -/
private def retryBlocked (key : PublicKey β .identity) (now : Time) (emitWindow : Bool := true) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let some l := (← get).peers.get? key | return
  let some a := l.session | return
  match a with
  | ⟨_, _, .requesting _, ()⟩ | ⟨_, _, .offered _, ()⟩ =>
    if a.state.setupPacket?.any (·.2.2) then
      let a' ← sendSetupStep a now
      storePeer key { l with session := some a' }
  | ⟨epoch, node, .unconfirmed u, ()⟩ =>
    let mut u := u
    if u.setupWaitingRoute then
      u ← sendUnconfirmedSetup node u now
    if u.requestWaitingRoute then
      u ← sendUnconfirmedRequest node u now
    storePeer key { l with session := some ⟨epoch, node, .unconfirmed u, ()⟩ }
  | ⟨_, node, .established e, live⟩ =>
    let mut e := e
    -- A relay can say that the peer is there as often as it likes.
    let isRecent := e.watch.askedAt.any (now < · + reappearInterval)
    if e.delivery.requestWaitingRoute || (!e.delivery.send.isEmpty && !isRecent) then
      e ← sendEstablishedRequest node { e with watch.askedAt := some now } now
    if e.delivery.sendBlocked then
      e := { e with delivery := { e.delivery with sendBlocked := false } }
    storeLive key l a (← resendPending node e now) live emitWindow

/-- Ask on each relay now and then. We need the time without a queue, so we don't ask while other
packets are on the way. -/
private def askRelays (key : PublicKey β .identity) (now : Time) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let some l := (← get).peers.get? key | return
  let some (a, e, live) := l.live? | return
  if !e.delivery.send.isEmpty then return
  let relays ← relayChoice a.node
  let due := e.watch.toAsk now relays
  if due.isEmpty then return
  let new ← questionOn a.node due now
  storePeer key (l.withLive a { e with watch := e.watch.ask relays new } live)

/-- Send data to the peer through another relay. -/
private def takeRelay (key : PublicKey β .identity) (l : PeerEntry β σ)
    (node relay : PublicKey β .node) (now : Time) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let route ← Handler.ask (Overlay.EndpointOp.useRelay (← get).nodeEndpoint node relay)
  storePeer key (← updateRouteAndAddr key l route none false now)

/-- The peer answered on a relay, so this one works. If it was silent, the first answer decides
where we go. Otherwise, take the closest relay if it's much closer. -/
private def relayAnswered (key : PublicKey β .identity) (echo : UInt64) (now : Time) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let some l := (← get).peers.get? key | return
  let some (a, e, live) := l.live? | return
  let relays ← relayChoice a.node
  let some ours := relays[0]? | return
  if let some check := e.watch.checks.find? (·.echo == echo) then
    let e :=
      -- The peer needs longer to confirm our packets than we thought.
      if check.relay == ours then { e with watch := e.watch.hear, pacing := e.pacing.bePatient }
      else
        let wait := if e.watch.isCloser check.relay ours then .zero else e.pacing.patience
        { e with watch := e.watch.answer (now + wait) check.relay }
    storePeer key (l.withLive a e live)
  else
    let watch := e.watch.time now echo
    match watch.closest ours (relays.extract 1 relays.size) with
    | none => storePeer key (l.withLive a { e with watch } live)
    | some relay =>
      -- Packets on the old relay still arrive.
      let e := { e with watch := watch.startAgain, pacing := e.pacing.onRouteChanged now }
      takeRelay key (l.withLive a e live) a.node relay now

private def handleCookieRequest (route : Overlay.Route β .node) (req : CookieRequest β) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let s ← get
  if !oobSenderOk route req.sender then return
  if let some resp ← s.jar.answer s.nodeHandle s.idPub req then
    let wire := Wire.encode (SessionPacket.cookieResponse resp)
    discard <| Handler.ask (Overlay.EndpointOp.sendOn s.nodeEndpoint route wire)

private def handleCookieResponse (route : Overlay.Route β .node)
    (guess : Option (PublicKey β .node)) (resp : CookieResponse β) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let s ← get
  let some dhtGuess := guess | return
  let sessions := s.sessionsByGuess guess
  let waiters := sessions.filterMap fun (key, l, a) =>
    match a.state with
    | .requesting r => some (key, l, a, r)
    | _ => none
  let asking := sessions.filterMap fun (key, _, a) =>
    match a.state with
    | .established e => if e.watch.awaitsAnswer then some key else none
    | _ => none
  if waiters.isEmpty && asking.isEmpty then return
  let some answer ← Session.openCookieResponse s.nodeHandle dhtGuess resp | return
  for key in asking do
    relayAnswered key answer.echo (← Handler.now)
  let some (key, l, a, r) := waiters.find? fun (_, _, _, r) => r.cookieEcho == answer.echo
    | return
  let some offered ← Session.onCookieResponseContents s.cfg.handshakeMode r s.jar s.idHandle s.idPub
      key a.node answer
    | return
  let now ← Handler.now
  let l ← applyAuth key a.node route l now
  let a' ← sendSetupStep ⟨a.epoch, a.node, .offered offered, ()⟩ now (some route)
  storePeer key { l with session := some a' }

private def finishUnconfirmed (key : PublicKey β .identity) (epoch : Epoch)
    (node : PublicKey β .node) (route : Overlay.Route β .node) (u : Unconfirmed β σ)
    (sendHs sendReq : Bool) (now : Time) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  if !(← claimVerifiedNode key node route now) then return
  let some l := (← get).peers.get? key | return
  let l ← applyAuth key node route l now
  let mut u := u
  if sendHs then
    u ← sendUnconfirmedSetup node u now (some route)
  if sendReq then
    u ← sendUnconfirmedRequest node u now
  storePeer key
    { l with
      dht := l.dht.map ({ · with seenAt := now, verified := true })
      session := some ⟨epoch, node, .unconfirmed u, ()⟩
      reconnectAt := none }

private def handleHandshake (route : Overlay.Route β .node)
    (guess : Option (PublicKey β .node)) (hs : Handshake β) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let s ← get
  if !allowsClassic s.cfg.handshakeMode then return
  -- Open by cookie so NAT port reuse (a stale `guess`) still finds the sender.
  let some opened ← openHandshake s.jar s.idHandle s.idPub hs | return
  if opened.nodeId == s.nodePub || !oobSenderOk route opened.nodeId then return
  let key := opened.identity
  -- Check that the peer is accepted before touching or killing any session.
  let some l := s.peers.get? key | return
  if !l.isUsed || l.hasCommittedNoise then return
  let now ← Handler.now
  if l.nodeId != some opened.nodeId then
    -- Build the replacement before closing the old session so a reflected
    -- inner cookie or bad session key cannot drop a live connection.
    let some u ← Session.acceptIncoming s.jar s.idHandle s.idPub opened now | return
    if !(← claimVerifiedNode key opened.nodeId route now) then return
    let epoch ← allocEpoch
    finishUnconfirmed key epoch opened.nodeId route u true true now
    return
  let newSource := guess != some opened.nodeId || (route matches .oob ..)
  match l.session with
  | none =>
    let some u ← Session.acceptIncoming s.jar s.idHandle s.idPub opened now | return
    let epoch ← allocEpoch
    finishUnconfirmed key epoch opened.nodeId route u true true now
  | some a =>
    match a.state with
    | .requesting r =>
      let some u ← Session.onHandshakeRequesting r s.jar s.idHandle s.idPub opened now | return
      finishUnconfirmed key a.epoch opened.nodeId route u true true now
    | .offered o =>
      let some (u, rebuilt) ←
        Session.onHandshakeOffered o s.jar s.idHandle s.idPub opened newSource now | return
      let sendHs := rebuilt || newSource || u.setupWaitingRoute
      finishUnconfirmed key a.epoch opened.nodeId route u sendHs true now
    | .unconfirmed u =>
      let some (u', rekeyed) ←
        Session.onHandshakeUnconfirmedReply u s.jar s.idHandle s.idPub opened | return
      -- Don't reply to every handshake here. The peer may be `unconfirmed` as well, and
      -- then the replies never stop. The setup timer resends our handshake.
      -- Somebody can send a copy of the handshake from another address.
      let isWaiting := u'.setupWaitingRoute || u'.requestWaitingRoute
      if !rekeyed && !isWaiting && (route matches .direct _) then return
      let sendHs := rekeyed || u'.setupWaitingRoute
      let sendReq := rekeyed || u'.requestWaitingRoute
      finishUnconfirmed key a.epoch opened.nodeId route u' sendHs sendReq now
    | .established _ =>
      -- Ignore repeated `0x1a` with the same node ID while established so a
      -- replayed handshake inside the cookie lifetime cannot reset the session.
      return

private def respondNoiseInit (key : PublicKey β .identity) (opened : OpenedNoise β σ)
    (route : Overlay.Route β .node) (reuseEpoch : Option Epoch) (now : Time) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let s ← get
  let some u ← Session.acceptNoiseIncoming s.jar opened now | return
  if !(← claimVerifiedNode key opened.nodeId route now) then return
  let epoch ← match reuseEpoch with | some e => pure e | none => allocEpoch
  finishUnconfirmed key epoch opened.nodeId route u true true now

private def handleNoiseInit (route : Overlay.Route β .node) (msg : NoiseInitiation β) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let s ← get
  if !usesNoise s.cfg.handshakeMode then return
  -- Open by cookie so NAT port reuse (a stale `guess`) still finds the sender.
  let some opened ← NoiseIk.openInitiation s.jar s.idHandle s.idPub s.nodePub msg | return
  if !oobSenderOk route opened.nodeId || s.jar.isOurs opened.otherCookie then return
  let key := opened.identity
  let some l := s.peers.get? key | return
  if !l.isUsed then return
  let now ← Handler.now
  let sameNode := l.nodeId == some opened.nodeId
  match l.session with
  | none =>
    respondNoiseInit key opened route none now
  | some a =>
    match a.state with
    | .requesting _ | .offered (.noise _) =>
      -- Simultaneous open: the greater static public key stays initiator.
      match compare s.idPub opened.identity with
      | .eq => return
      | .gt =>
        if !(← claimVerifiedNode key opened.nodeId route now) then return
        let some l := (← get).peers.get? key | return
        let l ← applyAuth key opened.nodeId route l now
        let mut l := { l with dht := l.dht.map ({ · with seenAt := now, verified := true }) }
        if sameNode then
          if let some cur := l.session.filter (·.state.setupPacket?.any (·.2.2)) then
            l := { l with session := some (← sendSetupStep cur now (some route)) }
        storePeer key l
        if !sameNode then startSession key (some route)
      | .lt =>
        let reuse := if sameNode && a.node == opened.nodeId then some a.epoch else none
        respondNoiseInit key opened route reuse now
    | .offered (.classic _) => return
    | .unconfirmed _ | .established _ =>
      -- Ignore retransmits on the same node ID. A new node ID will replace the session.
      if !sameNode then
        respondNoiseInit key opened route none now

private def tryNoiseResponse (key : PublicKey β .identity) (a : ActiveSession β σ)
    (route : Overlay.Route β .node) (msg : NoiseResponse β) (now : Time) :
    Handler β σ (Below β) (Event β) (State β σ) Bool := do
  let .offered (.noise o) := a.state | return false
  let s ← get
  let some u ← Session.onNoiseResponse o s.jar s.idHandle key a.node msg now | return false
  finishUnconfirmed key a.epoch a.node route u false true now
  return true

private def handleNoiseResponse (route : Overlay.Route β .node)
    (guess : Option (PublicKey β .node)) (msg : NoiseResponse β) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let s ← get
  if !usesNoise s.cfg.handshakeMode || msg.version != noiseVersion then return
  let now ← Handler.now
  let mut tried := #[]
  for (key, _, a) in s.sessionsByGuess guess do
    tried := tried.push key
    if ← tryNoiseResponse key a route msg now then return
  if let .direct source := route then
    for (key, a) in s.noiseReplyCandidates source.ip tried do
      if ← tryNoiseResponse key a route msg now then return

private def handleData (route : Overlay.Route β .node)
    (guess : Option (PublicKey β .node)) (pkt : CryptoData β) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let arrived : Transport ←
    match route with
    | .direct _ => pure .udp
    | .relay .. => pure .tcp
    | .oob .. => return
  let s ← get
  let some (key, l, a) := s.sessionByGuess? guess | return
  let prevWindow := l.windowSnapshot
  let oldRoute := l.route
  let now ← Handler.now
  match a.state.onData pkt now (s.load key now) s.roomLeft with
  | .rejected => return
  | .authenticatedInvalid state' =>
    let l := { l with session := some (a.replaceSame state') }
    let l ← applyAuth key a.node route l now
    storePeer key l
    if (oldRoute.isNone && l.route.isSome) || l.hasBlockedSend then
      retryBlocked key now
  | .closed _ innerBytes =>
    recordCount dataClose innerBytes
    let l ← applyAuth key a.node route l now
    storePeer key l
    closeSession key false true now
  | .ok outcome =>
    recordCount outcome.type outcome.innerBytes
    let live :=
      match a.established? with
      | some (_, live) => live
      | none => { pingSent := now, pingReceived := now, lastRoute := arrived }
    let (isNew, watch) := outcome.established.watch.isNew a.state.windowStart pkt.nonceTail
    -- Any new packet shows that the peer is still there. A peer with a full window can't send
    -- `dataAlive`, and toxcore keeps no room for it.
    let live :=
      if isNew || outcome.internal matches some .alive then { live with pingReceived := now }
      else live
    let l := l.withLive a { outcome.established with watch } live
    -- An old packet says nothing about the route.
    let l ←
      if isNew then noteRoute (← applyAuth key a.node route l now) route outcome.type now
      else pure l
    -- We store the peer only once, because this is most of the work for a packet.
    let (l, ready) ← takeReady l now
    storePeer key l
    let needRetry := (oldRoute.isNone && l.route.isSome) || l.hasBlockedSend
    if outcome.becameEstablished then
      Handler.ask (Rendezvous.Op.setOnline key true)
      if let some info := l.sessionInfo? then
        Handler.tell (.up key info)
      sendAlive key now
      tryShareRelays key now
    else if needRetry then
      retryBlocked key now (emitWindow := false)
    if let some (.shareRelays payload) := outcome.internal then
      let relays := Codec.decodePrefix sharedRelayBatch
        (Wire.codec (β := β) (α := AnyNode β)) payload
      for entry in relays.items do
        if entry.transport == .tcp then
          addContactRelay key entry.toNodeInfo
    if let some below := outcome.delivered then
      Handler.tell (.delivered key a.epoch below)
      if let some (_, live) := ((← get).peers.get? key).bind (·.established?) then
        if live.pingWaitingWindow then sendAlive key now (emitWindow := false)
        if live.relaysWaiting == .noWindow then tryShareRelays key now (emitWindow := false)
    if let some cur := (← get).peers.get? key then
      if let some (a, e, live) := cur.live? then
        if canResend e then
          storePeer key (cur.withLive a (← resendPending a.node e now) live)
    if !outcome.becameEstablished then
      if let some cur := (← get).peers.get? key then
        maybeEmitWindow key a.epoch prevWindow cur
    for (kind, payload) in ready do
      Handler.tell (.reliable key a.epoch kind payload)
    if let some (kind, payload) := outcome.unreliable then
      if ← Handler.takeWindow 1 then
        Handler.tell (.unreliable key a.epoch kind payload)

private def handleSessionPacket (route : Overlay.Route β .node)
    (guess : Option (PublicKey β .node)) :
    SessionPacket β → Handler β σ (Below β) (Event β) (State β σ) Unit
  | .cookieRequest req => handleCookieRequest route req
  | .cookieResponse resp => handleCookieResponse route guess resp
  | .handshake hs => handleHandshake route guess hs
  | .data pkt => handleData route guess pkt
  | .noiseInit msg => handleNoiseInit route msg
  | .noiseResponse msg => handleNoiseResponse route guess msg

private def fireTimer (key : PublicKey β .identity) (kind : TimerKind) :
    Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let now ← Handler.now
  let some l := (← get).peers.get? key | return
  match kind with
  | .pingTimeout =>
    closeSession key true true now
  | .windowNotify =>
    let some (a, e, live) := l.live? | return
    storePeer key (l.withLive a e { live with windowNotifyAt := none })
    if e.pacedWindow > 0 then
      Handler.tell (.window key a.epoch)
  | .setup =>
    let some a := l.session | return
    let some (_, tries, _) := a.state.setupPacket? | return
    if tries ≥ l.cfg.maxTries then
      closeSession key false true now
    else
      if tries ≥ relayAnswerTries && l.route == some .tcp then
        discard <| Handler.ask (Overlay.EndpointOp.peerSilent (← get).nodeEndpoint a.node)
      let a' ← sendSetupStep a now
      storePeer key { l with session := some a' }
  | .leave =>
    let some (a, e, live) := l.live? | return
    let some (_, relay) := e.watch.leave | return
    let e := match (← relayChoice a.node)[0]? with
      | some silent => { e with watch := e.watch.forget silent }
      | none => e
    takeRelay key (l.withLive a (e.startAgain now) live) a.node relay now
    retryBlocked key now
  | .report =>
    let some (a, e, live) := l.live? | return
    let some (_, relay) := e.watch.report | return
    let e := { e with watch := { e.watch with report := none, reportedAt := some now } }
    let some (pkt, innerBytes, e) := e.sealRequest (← get).roomLeft | return
    storePeer key (l.withLive a e live)
    sendElsewhere (.relay relay a.node) pkt dataRequest innerBytes
  | .request =>
    let some a := l.session | return
    match a with
    | ⟨epoch, node, .unconfirmed u, ()⟩ =>
      -- A Noise initiator has no pending setup packet. Time out on request tries instead.
      if u.setupPacket?.isNone && u.requestTries ≥ l.cfg.maxTries then
        closeSession key false true now
      else
        if u.setupPacket?.isNone && u.requestTries ≥ relayAnswerTries && l.route == some .tcp then
          discard <| Handler.ask (Overlay.EndpointOp.peerSilent (← get).nodeEndpoint node)
        let u' ← sendUnconfirmedRequest node u now
        storePeer key { l with session := some ⟨epoch, node, .unconfirmed u', ()⟩ }
    | ⟨_, node, .established e, live⟩ =>
      -- End the sample first so a silent peer's rate decays before checking `requestDue`.
      let e := { e with arrivals := e.arrivals.advance now }.refill now ((← get).load key now)
      let stillDue :=
        (e.delivery.requestDue l.cfg.sendInterval l.cfg.idleKeepalive l.route l.cfg.udp
          e.arrivals.rate).any (·.earliest ≤ now)
      let e ← if stillDue then sendEstablishedRequest node e now else pure e
      storeLive key l a (← resendPending node e now) live
    | _ => pure ()
  | .pace =>
    let some (a, e, live) := l.live? | return
    let e ← if e.isSilent now then askElsewhere a.node l.relays e now else pure e
    let e := e.wakeUp now ((← get).load key now)
    storeLive key l a (← resendPending a.node e now) live
  | .ping =>
    askRelays key now
    sendAlive key now
  | .shareRelays =>
    tryShareRelays key now
  | .nodeId =>
    if l.isEstablished then return
    let some oldNode := l.nodeId | return
    detachNodeId key oldNode true now
    let s ← get
    if s.isCutOff then
      modify ({ · with peers := s.peers.modify key ({ · with missedNode := some oldNode }) })
  | .dhtAddr =>
    if l.isEstablished then return
    let l ← updateRouteAndAddr key l l.route none true now
    storePeer key l
  | .reconnect =>
    storePeer key { l with reconnectAt := none }
    startSession key

private def timed : Timed β σ (Below β) (Event β) (State β σ)
    (PublicKey β .identity) (PeerEntry β σ) TimerKind where
  deadlines := peerDeadlines
  fire := fireTimer

@[nospecialize]
private def handleCall : {α : Type} → Op β α → Handler β σ (Below β) Empty (State β σ) α
  | _, .use tag key node => do
    let s ← get
    if key == s.idPub then return { session := none, dataReady := false }
    let bump (l : PeerEntry β σ) : PeerEntry β σ :=
      match tag with
      | .messaging => { l with messagingUsed := true }
      | .conference => { l with conferenceUsers := l.conferenceUsers + 1 }
    match s.peers.get? key with
    | some l =>
      let l := bump l
      storePeer key l
      if l.dht.isNone then
        if let some nodeId := node then adoptNodeIdQuiet key nodeId
    | none =>
      let dataReady ← Handler.ask (Rendezvous.Op.watch key)
      let l := bump { cfg := s.cfg, dataReady }
      storePeer key l
      if let some nodeId := node then adoptNodeIdQuiet key nodeId
    return ((← get).peers.get? key).map PeerEntry.connection
      |>.getD { session := none, dataReady := false }
  | _, .release tag key => do
    let s ← get
    let some l := s.peers.get? key | return false
    let l :=
      match tag with
      | .messaging => { l with messagingUsed := false }
      | .conference => { l with conferenceUsers := l.conferenceUsers - 1 }
    if l.isUsed then
      storePeer key l
      return false
    if let some ⟨_, node, .established e, _⟩ := l.session then
      sendCloseQuiet node e
    if let some node := l.nodeId then
      removeEndpointPeerIfSole key node
    Handler.ask (Rendezvous.Op.unwatch key)
    modify fun s => s.erasePeer key
    return true
  | _, .send key priority kind payload => do
    if !isUpperReliable kind then return .error .badType
    if 1 + WireBytes.size payload > maxCryptoData then return .error .tooLarge
    let some l := (← get).peers.get? key | return .error .unknown
    let some (a, e, live) := l.live? | return .error .notEstablished
    let cls := match priority with | .unpaced => SendClass.unpaced | .paced => SendClass.paced
    let now ← Handler.now
    let e := e.refill now ((← get).load key now)
    match ← enqueueAndSend a.node e cls kind payload now with
    | .error err => return .error err
    | .ok (num, e) =>
      if priority == .paced then
        modify fun s =>
          { s with lastFiles := (key, now) :: (s.lastFiles.filter (·.1 != key)).take 1 }
      let grew := windowGrew l.windowSnapshot (l.withLive a e live)
      let windowNotifyAt := live.windowNotifyAt <|> (if grew then some now else none)
      storePeer key (l.withLive a e { live with windowNotifyAt })
      return .ok num
  | _, .sendUnreliable key kind payload => do
    if !isUnreliable kind then return .error .badType
    let innerBytes := 1 + WireBytes.size payload
    if innerBytes > maxCryptoData then return .error .tooLarge
    let some l := (← get).peers.get? key | return .error .unknown
    let some (a, e, live) := l.live? | return .error .notEstablished
    -- Persist the advanced outgoing nonce even if the send fails.
    let some (pkt, e) := e.sealNext kind payload | return .error .tooLarge
    let sent ← sendDataWire a.node pkt kind innerBytes
    let now ← Handler.now
    if !sent.any then
      storePeer key (l.withLive a e live)
      return .error .noRoute
    let delivery := e.delivery.noteAckSent now sent.direct
    storePeer key (l.withLive a { e with delivery, watch := e.watch.await now } live)
    modify ({ · with lastUnreliable := some now })
    return .ok ()
  | _, .window key => do
    return (((← get).peers.get? key).bind PeerEntry.established?).elim 0 fun (e, _) => e.pacedWindow
  | _, .nodeId key => do
    return ((← get).peers.get? key).bind (·.nodeId)
  | _, .addr key => do
    let s ← get
    let some l := s.peers.get? key | return none
    match l.nodeId with
    | some node =>
      let live ← Handler.ask (Overlay.EndpointOp.peerAddr s.nodeEndpoint node)
      return live <|> l.dhtAddr
    | none => return l.dhtAddr
  | _, .selfKeys => do
    let s ← get
    return (s.idPub, s.nodePub)
  | _, .selfConnection => do
    return (← get).selfConn
  | _, .sendData key id payload => do
    let some l := (← get).peers.get? key | return .error .unknown
    if !l.dataReady then return .error .notReady
    let count ← Handler.ask (Rendezvous.Op.sendData key ⟨id, payload⟩)
    return if count == 0 then .error .notReady else .ok count

/-- Look for contacts that we lost while we were cut off. If they still have the same node ID, we find
them without the onion. -/
private def findMissedNodes : Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let now ← Handler.now
  for key in (← get).peers.keys do
    let some l := (← get).peers.get? key | continue
    let some node := l.missedNode | continue
    storePeer key { l with missedNode := none }
    if l.dht.isNone then
      if ← moveNodeId key node none false false now then
        startSession key

@[nospecialize] private def handleOverlay :
    Overlay.Event β → Handler β σ (Below β) (Event β) (State β σ) Unit
  | .datagram owner _ source guess data => do
    if owner != .session then return
    let some pkt := Wire.decode (α := SessionPacket β) data | return
    handleSessionPacket (.direct source) guess pkt
  | .nodeRelayed route data => do
    let some pkt := Wire.decode (α := SessionPacket β) data | return
    let guess :=
      match route with
      | .direct _ => none
      | .relay _ peer => some peer
      | .oob _ peer _ => some peer
    handleSessionPacket route guess pkt
  | .nodePeerRoute peer route addr => do
    let owners := (← get).dhtOwners peer
    if owners.isEmpty then return
    let now ← Handler.now
    for key in owners do
      let some l := (← get).peers.get? key | continue
      if l.nodeId != some peer then continue
      let l ← updateRouteAndAddr key l route addr false now
      storePeer key l
      if route.isSome || addr.isSome then
        retryBlocked key now
  | .nodePeerWritable peer => do
    let owners := (← get).dhtOwners peer
    if owners.isEmpty then return
    let now ← Handler.now
    for key in owners do
      -- Maybe a relay connects us again. If the peer is silent, ask there at once.
      if let some l := (← get).peers.get? key then
        if let some (a, e, live) := l.live? then
          if e.pacing.silences > 0 && e.watch.askedAt.all (· + reappearInterval ≤ now) then
            let e := { e with watch.askedAt := some now }
            storePeer key (l.withLive a (← askElsewhere a.node l.relays e now) live)
      retryBlocked key now
  | .sharedRelays connected _ => do
    let wasCutOff := (← get).isCutOff
    modify ({ · with sharedRelays := connected })
    if !connected.isEmpty then
      if wasCutOff then findMissedNodes
      let now ← Handler.now
      let pending := (← get).waitingRelays.toArray
      for key in pending do
        tryShareRelays key now
  | .dhtReach reach => do
    let wasCutOff := (← get).isCutOff
    modify ({ · with reach })
    refreshSelfConnection
    if wasCutOff && reach.connected then findMissedNodes
  | _ => pure ()

@[nospecialize] private def handleRendezvous :
    Rendezvous.Event β → Handler β σ (Below β) (Event β) (State β σ) Unit
  | .announced up => do
    modify ({ · with announced := up })
    refreshSelfConnection
  | .nodeId peer node => do
    let some l := (← get).peers.get? peer | return
    let now ← Handler.now
    if l.nodeId == some node then
      storePeer peer { l with dht := l.dht.map ({ · with seenAt := now }) }
      if !l.isEstablished then
        assignStoredRelays node l.relays
      if l.session.isNone && l.reconnectAt.isNone then
        startSession peer
    else if ← moveNodeId peer node none false false now then
      startSession peer
    else
      match l.nodeId with
      | some prev => Handler.ask (Rendezvous.Op.setNodeId peer prev)
      | none => Handler.ask (Rendezvous.Op.clearNodeId peer)
  | .relay peer relay =>
    addContactRelay peer relay
  | .dataReady peer ready => do
    let some l := (← get).peers.get? peer | return
    let wasReady := l.dataReady
    storePeer peer { l with dataReady := ready }
    if ready && !wasReady then
      Handler.tell (.dataReady peer)
  | .data sender body =>
    Handler.tell (.data sender body.id body.data)
  | .groupAnnounces .. => pure ()

private def rotateFrom (keys : Array (PublicKey β .identity))
    (start? : Option (PublicKey β .identity)) : Array (PublicKey β .identity) :=
  match start? with
  | none => keys
  | some target =>
    let idx := (keys.findIdx? fun k => compare k target != .lt).getD 0
    keys.extract idx keys.size ++ keys.extract 0 idx

/-- Hand up packets that waited for the client's window. We continue where we stopped last
time. -/
@[nospecialize] private def handleDrain : Handler β σ (Below β) (Event β) (State β σ) Unit := do
  let s ← get
  if (← Handler.clientWindow) == 0 || s.waitingDrain.isEmpty then return
  let drainNext ← deliverReady (rotateFrom s.waitingDrain.toArray s.drainNext) (← Handler.now)
  modify ({ · with drainNext })

/-- Send `PACKET_ID_KILL` on every established session and clear all active
sessions and pending reconnect timers without emitting events. -/
@[nospecialize] private def handleStop : Handler β σ (Below β) Empty (State β σ) Unit := do
  let keys := (← get).peers.keys
  for key in keys do
    let some l := (← get).peers.get? key | continue
    if let some ⟨_, node, .established e, _⟩ := l.session then
      sendCloseQuiet node e
    if l.session.isSome || l.reconnectAt.isSome then
      storePeer key { l with session := none, reconnectAt := none }

private structure SizeTotals where
  established : Nat := 0
  sendCount : Nat := 0
  sendBytes : Nat := 0
  recvCount : Nat := 0
  recvBytes : Nat := 0
  unsentCount : Nat := 0
  relayCount : Nat := 0

@[nospecialize] private def reportSizes (s : State β σ) : List Size :=
  let t := s.peers.foldl (init := ({} : SizeTotals)) fun acc _ l =>
    let acc := { acc with relayCount := acc.relayCount + l.relays.size }
    match l.established? with
    | some (e, _) =>
      { acc with
        established := acc.established + 1
        sendCount := acc.sendCount + e.delivery.send.count
        sendBytes := acc.sendBytes + e.delivery.send.bytes
        recvCount := acc.recvCount + e.delivery.recv.count
        recvBytes := acc.recvBytes + e.delivery.recv.bytes
        unsentCount := acc.unsentCount + e.delivery.unsent.size }
    | none => acc
  let winLimit := some (t.established * windowCapacity)
  let recvLimit := some (maxUndelivered + minRoom * t.established)
  [ { name := "peers", count := s.peers.size, limit := none }
  , { name := "sendWindow", count := t.sendCount, limit := winLimit, bytes := some t.sendBytes }
  , { name := "recvWindow", count := t.recvCount, limit := recvLimit, bytes := some t.recvBytes }
  , { name := "unsent", count := t.unsentCount, limit := winLimit }
  , { name := "relays", count := t.relayCount, limit := some (s.peers.size * maxStoredRelays) }
  , { name := "sharedRelays", count := s.sharedRelays.size, limit := none } ]

@[nospecialize] private def reportStatus (s : State β σ) (_now : Time) : String :=
  let sessions := s.peers.foldl (init := "") fun out _ l =>
    match l.session with
    | some a => out ++ s!" {a.state.stateName}"
    | none => out
  let contacts := s.peers.foldl (init := "") fun out _ l =>
    let dk := (l.nodeId.map PublicKey.shortHex).getD "-"
    let rt := match l.route with
      | some .udp => "udp"
      | some .tcp => "tcp"
      | none => "none"
    out ++ s!"\ncontact: node ID {dk} addr {l.dhtAddr.isSome} route {rt} connected {l.isEstablished}"
  s!"sessions{sessions}{contacts}"

end CryptoOps

/-- Initialise the `Session` layer, reading initial reachability, shared relays,
and announcement state from the layers below. -/
@[nospecialize] def init {β σ : Type} [WireBytes β] [Primitives β σ] (cfg : Config)
    (nodeEndpoint : Overlay.EndpointId .node) (nodeHandle : BoxHandle .node)
    (nodePub : PublicKey β .node) (idHandle : BoxHandle .identity)
    (idPub : PublicKey β .identity) :
    Handler β σ (Below β) Empty Unit (State β σ) := do
  let jarKey ← Handler.randShared
  let reach ← Handler.ask (Overlay.NetOp.dhtReach (β := β))
  let sharedRelays ← Handler.ask (Overlay.NetOp.sharedRelays (β := β))
  let announced ← Handler.ask (Rendezvous.Op.isAnnounced (β := β))
  return {
    cfg
    nodeEndpoint
    nodeHandle
    nodePub
    idHandle
    idPub
    jar := ⟨jarKey⟩
    sharedRelays
    reach
    announced
    selfConn := computeSelfConnection announced reach }

def wantsEvent {β : Type} [WireBytes β] : (Below β).Event → Bool
  | .inl (.datagram .session ..)
  | .inl (.nodeRelayed ..)
  | .inl (.nodePeerRoute ..)
  | .inl (.nodePeerWritable ..)
  | .inl (.sharedRelays ..)
  | .inl (.dhtReach ..) => true
  | .inr (.groupAnnounces ..) => false
  | .inr _ => true
  | _ => false

def latest {β σ : Type} [WireBytes β] (s : State β σ) : Option Time := s.peers.latest
def earliest {β σ : Type} [WireBytes β] (s : State β σ) : Option Time := s.peers.earliest

/-- True when we hold packets back for `clientWindow`. -/
def isHolding {β σ : Type} [WireBytes β] (s : State β σ) : Bool := !s.waitingDrain.isEmpty

@[nospecialize] private def handleTimer {β σ : Type} [WireBytes β] [Primitives β σ] :
    Handler β σ (Below β) (Event β) (State β σ) Unit :=
  timed.handleTimer (·.peers)

/-- The `Session` layer definition. -/
@[inline] def layer (β σ : Type) [WireBytes β] [Primitives β σ] :
    Layer β σ (interface β) (Below β) (State β σ) Unit where
  call := handleCall
  filter := wantsEvent
  handleEvent
    | .inl ev => handleOverlay ev
    | .inr ev => handleRendezvous ev
  handleTimer := handleTimer
  drain := handleDrain
  stop := handleStop
  latest := latest
  earliest := earliest
  buffered := isHolding
  save _ _ := ()
  sizes := reportSizes
  counts s := s.counts
  status := reportStatus

end Tox.Session
