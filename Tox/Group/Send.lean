import Tox.Group.Types

/-!
Endpoint lifecycle, membership, outbound sending, handshakes, and deferred-send
flushing for a single group chat.
-/

namespace Tox.Group

open Crypto Framework Net Wire

namespace Chat

section Send

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-! ### Events and endpoint lifecycle -/

def emitEvent (e : Event β) : ChatE β σ Unit := do
  Handler.spendWindow 1
  Handler.tell e

/-- Change a member if it is still there. -/
def updatePeer (key : PublicKey β .member) (change : Peer β σ → Peer β σ) : ChatH β σ ε Unit :=
  modify (·.modifyPeer key change)

/-- Record whether an update for a member waits for room in its send window. -/
def setPending (key : PublicKey β .member) (kind : PendingSendKind) (pending : Bool) :
    ChatH β σ ε Unit :=
  updatePeer key fun p => { p with pending := p.pending.set kind pending }

/-- Open a fresh overlay endpoint for this group and record its initial snapshot. -/
def openEndpoint : ChatH β σ ε Unit := do
  let c ← get
  if c.endpoint.isSome then return
  let (endpoint, snap) ← Handler.ask
    (Overlay.EndpointOp.openEndpoint c.selfBox c.selfKey.encryption Overlay.groupEndpointParams)
  modify fun c =>
    { c.setEndpointRelays snap.endpointRelays with
      endpoint := some endpoint
      selfAddr := snap.selfAddr <|> c.selfAddr }

/-- Close the overlay endpoint if open. Does not drop long-term keys. -/
def closeEndpoint : ChatH β σ ε Unit := do
  let c ← get
  if let some endpoint := c.endpoint then
    Handler.ask (Overlay.EndpointOp.closeEndpoint (β := β) endpoint)
    modify fun c => { c.setEndpointRelays #[] with endpoint := none }

/-- Build the local public announce, omitting `selfAddr` when UDP is disabled.
LAN addresses (such as loopback) are kept so local public groups work. -/
def makeAnnounce (c : Chat β σ) : Option (PublicAnnounce β) :=
  let addr := if c.cfg.udp then c.selfAddr else none
  let relayNode :=
    (c.announcedRelay.bind fun rk => c.endpointRelays.find? (·.key == rk)) <|> c.endpointRelays[0]?
  let announce : GroupAnnounce β :=
    { key := c.selfKey.encryption, addr, relay := relayNode.map AnyNode.ofTcp }
  if announce.valid then some ⟨c.chatId, announce⟩ else none

/-- Publish or clear the public group announce in `Rendezvous` and `OnionRouter`. -/
def refreshAnnounce : ChatH β σ ε Unit := do
  let c ← get
  if !c.active || !c.searching then return
  let announce := c.makeAnnounce
  Handler.ask (Rendezvous.Op.searchGroup c.chatId announce)
  Handler.ask (OnionRouter.Op.setOwnGroup c.chatId (announce.map PublicAnnounce.announce))
  modify fun c =>
    { c with
      announcedAddr := announce.bind (·.announce.addr)
      announcedRelay := announce.bind fun a => a.announce.relay.map (·.key) }

/-- Stop searching and announcing this group in `Rendezvous` and `OnionRouter`. -/
def stopSearch : ChatH β σ ε Unit := do
  let c ← get
  if c.searching then
    Handler.ask (Rendezvous.Op.stopGroup c.chatId)
    Handler.ask (OnionRouter.Op.setOwnGroup c.chatId none)
  modify fun c =>
    { c with searching := false, announcedAddr := none, announcedRelay := none }

def setSearching (searching : Bool) : ChatH β σ ε Unit := do
  if searching then
    modify ({ · with searching })
    refreshAnnounce
  else
    stopSearch


/-! ### Saved peers and membership -/

/-- Save contact info for a member using one of its relays. We keep the keys of all members. -/
def remember (key : PublicKey β .member) : ChatH β σ ε Unit := do
  let c ← get
  let some p := c.peer? key | return
  let pick ← Handler.randBelow maxPeerRelays
  let informed := WireBytes.isEmpty c.password || (p.informed && c.joinPassword.isNone)
  let entry := { savedOf p pick with informed }
  let here (s : SavedPeer β) := (c.peer? s.key).any (·.confirmed)
  let saved :=
    match c.saved.items.findIdx? (·.key == key) with
    | some i => c.saved.setIfInBounds i entry
    | none =>
      match c.saved.push entry with
      | (next, none) => next
      | (_, some _) =>
        match c.saved.items.findIdx? (!·.valid) <|> c.saved.items.findIdx? (!here ·) with
        | some i => c.saved.setIfInBounds i entry
        | none => c.saved
  let c := if p.confirmed then c.addMember key else c
  set { c with saved }

def broadcastPayload (castType : UInt8) (data : β) : β :=
  WireBytes.push WireBytes.empty castType ++ data

/-- The packet that tells a member that somebody was kicked. -/
private def kickPayload (target : PublicKey β .member) : β :=
  broadcastPayload castKick (Wire.encode target)

/-- Check if a member has acknowledged our kick. We tell it all our kicks when it joins. -/
def knowsKick (p : Peer β σ) (target : PublicKey β .member) : Bool :=
  let payload := kickPayload target
  p.confirmed && !p.pending.kicks.contains target
    && !p.delivery.unacked.foldl (init := false) fun found _ u =>
      found || (u.type == dataBroadcast && u.data == payload)

/-- Remove a member from `Overlay` and `Chat`, returning an `ExitedPeer` when
the member was confirmed. -/
def removePeerQuiet (key : PublicKey β .member) (exit : Exit) (message : ByteArray := .empty) :
    ChatH β σ ε (Option (ExitedPeer β)) := do
  let c ← get
  let some p := c.peer? key | return none
  if let some endpoint := c.endpoint then
    Handler.ask (Overlay.EndpointOp.removePeer (β := β) endpoint key)
  let now ← Handler.now
  let msg := message.extract 0 maxPartMessage
  modify (·.erasePeer key)
  if exit == .timeout && p.confirmed then
    let pick ← Handler.randBelow maxPeerRelays
    let entry : TimedOut β :=
      { peer := savedOf p pick
        lastSeen := now
        nextTry := Interval.periodic now reconnectFirstDelay reconnectFirstSlack
        missedKick := c.kicked.any fun (target, _) => !knowsKick p target }
    if entry.peer.valid then
      modify fun c =>
        let filtered := c.timedOut.filter (·.peer.key != key)
        { c with timedOut := (filtered.pushEvictOldest entry).1 }
  if exit == .timeout && p.handshaked && p.inviteWithheld then
    modify (·.letContact key)
  if p.confirmed then
    let c ← get
    if let some other := c.confirmed.find? fun q => !c.saved.any (·.key == q.key) then
      remember other.key
    return some ⟨key, exit, p.nick, msg⟩
  return none

/-- Start or stop the search after `privacy` changes. Strangers can't enter a closed group. -/
def applyPrivacy : ChatH β σ ε Unit := do
  let c ← get
  setSearching c.isOpen
  let now ← Handler.now
  if !c.isOpen then
    modify fun c => c.confirmed.foldl (fun c p => c.addMember p.key) c
    for p in c.peers.values do
      if !p.confirmed && !p.kicked && !c.isKnownPeer p.key now then
        discard <| removePeerQuiet p.key .disconnected

/-- Remove a member and emit `peerExited` if the member was confirmed. -/
def removePeerEmit (key : PublicKey β .member) (exit : Exit) (message : ByteArray := .empty) :
    ChatE β σ Unit := do
  let id := (← get).chatId
  if let some ex ← removePeerQuiet key exit message then
    emitEvent (.peerExited id ex.key ex.exit ex.nick ex.message)

/-- Remove all tracked members quietly, returning exited confirmed members. -/
def removeAllQuiet (exit : Exit) : ChatH β σ ε (Array (ExitedPeer β)) := do
  let keys := (← get).peers.keys
  let mut exited := #[]
  for key in keys do
    if let some ex ← removePeerQuiet key exit then
      exited := exited.push ex
  modify Chat.clearSyncRetry
  return exited

/-- Stop search, drop all peers, close the endpoint, and move to `.disconnected`.
Returns the confirmed members that exited. -/
def teardownDisconnected (exit : Exit) : ChatH β σ ε (Array (ExitedPeer β)) := do
  stopSearch
  let exited ← removeAllQuiet exit
  closeEndpoint
  modify fun c => (c.setState .disconnected).resetConnection
  return exited

/-- Transition to `.disconnected`, stop search, drop all peers, and close the
overlay endpoint while keeping long-term keys and saved state. -/
def disconnectSelfEmit (kickedBy : Option (PublicKey β .member)) : ChatE β σ Unit := do
  let c ← get
  let id := c.chatId
  let selfEnc := c.selfKey.encryption
  let exited ← teardownDisconnected .selfDisconnected
  for ex in exited do
    emitEvent (.peerExited id ex.key ex.exit ex.nick ex.message)
  if let some src := kickedBy then
    emitEvent (.moderation id src selfEnc .kick)

/-- Add a member entry if absent and within peer limits. Returns `true` when
added. If there's no room, drop the peer that has tried to join for the longest time. Joining takes
less than a second. c-toxcore limits the number of handshakes instead. Then strangers can keep others
out. -/
def addPeer (key : PublicKey β .member) (addr : Option SocketAddr) : ChatH β σ ε Bool := do
  let c ← get
  if !c.active || key == c.selfKey.encryption || c.peers.contains key then return false
  if !c.hasRoom then
    if let some old := c.oldestNewPeer? then
      discard <| removePeerQuiet old .disconnected
    if !(← get).hasRoom then return false
  let now ← Handler.now
  let session ← Handler.randSecret .session
  let route ← match c.endpoint with
    | some endpoint => Handler.ask (Overlay.EndpointOp.addPeer endpoint key addr)
    | none => pure none
  let stagger := Duration.seconds (6 + c.peers.size % 6)
  let p : Peer β σ :=
    { key
      mode := peerModeOf c.state
      hasEndpointRelays := !c.endpointRelays.isEmpty
      addr, route, session
      nextRelayShare := now + stagger
      nextHandshake := now
      lastReceived := now
      nextPing := now + stagger
      lastKeyRotation := now
      closer := c.chatId.compareDistance c.selfKey.encryption key == .lt
      awaitedSince := some now }
  match (← get).insertPeer p with
  | some next =>
    set next
    return true
  | none =>
    if let some endpoint := (← get).endpoint then
      Handler.ask (Overlay.EndpointOp.removePeer (β := β) endpoint key)
    return false

/-- Update the direct address for `key` locally and in `Overlay`. If the peer
already has an active UDP route, we leave the address alone to match `Endpoint`. -/
def setPeerAddr (key : PublicKey β .member) (addr : SocketAddr) (replace : Bool) :
    ChatH β σ ε Unit := do
  let c ← get
  let some p := c.peer? key | return
  if p.route == some .udp then return
  if !replace && p.addr.isSome then return
  let (route, nextAddr) ← match c.endpoint with
    | some endpoint => do
      let rt ← Handler.ask (Overlay.EndpointOp.setPeerAddr endpoint key addr replace)
      let stored ← Handler.ask (Overlay.EndpointOp.peerAddr endpoint key)
      pure (rt, stored <|> p.addr)
    | none => pure (p.route, some addr)
  updatePeer key fun p => { p with addr := nextAddr, route }

private def withRelay (relays : BoundedArray maxPeerRelays (AnyNode β)) (relay : AnyNode β) :
    ChatH β σ ε (BoundedArray maxPeerRelays (AnyNode β)) := do
  if relays.any (·.key == relay.key) then return relays
  match relays.push relay with
  | (next, none) => return next
  | (_, some _) =>
    let idx ← Handler.randBelow relays.size
    return relays.setIfInBounds idx relay

/-- Associate a relay with a member. When `own` is true, the peer advertised
this relay directly and it may be saved and shared with others. Non-public
relays are only saved when `cfg.lan` is true or the key is already in
`endpointRelays`. -/
def addRelay (key : PublicKey β .member) (relay : AnyNode β) (own : Bool := true) :
    ChatH β σ ε Unit := do
  if relay.transport != .tcp then return
  let c ← get
  let some p := c.peer? key | return
  let restricted := !c.cfg.lan && relay.addr.ip.isNonPublic
  let inEndpoint := c.endpointRelays.find? (·.key == relay.key)
  -- Allow tying a locally configured shared relay while the group endpoint is still
  -- connecting to it. Overlay also rejects new non-public relays.
  let endpointTarget ←
    if !restricted then pure (some relay.toNodeInfo)
    else match inEndpoint with
      | some r => pure (some r)
      | none => do
        let shared ← Handler.ask (Overlay.NetOp.sharedRelays (β := β))
        pure (shared.find? (·.key == relay.key))
  if let (some endpoint, some info) := (c.endpoint, endpointTarget) then
    let _ ← Handler.ask (Overlay.EndpointOp.addPeerRelay endpoint key info)
  let some kept := (if restricted then inEndpoint.map AnyNode.ofTcp else some relay) | return
  let relays ← withRelay p.relays kept
  let ownRelays ← if own then withRelay p.ownRelays kept else pure p.ownRelays
  updatePeer key fun p => { p with relays, ownRelays }

/-! ### Sending -/

private def sealPlain (sk : SharedKey σ) (plain : Plain β) : ChatH β σ ε β := do
  let c ← get
  let (nonce, cipher) ← Handler.sealTaggedRaw sk c.nonceKey plain.encode
  return Wire.encode (Packet.data plain.number.isSome c.selfKey.encryption nonce cipher)

/-- Knock at all of these addresses. -/
def knockAt (key : PublicKey β .member) (addrs : Array SocketAddr) : ChatH β σ ε Unit := do
  let c ← get
  let some endpoint := c.endpoint | return
  let some p := c.peer? key | return
  let some sk := p.shared | return
  let knocks := p.knocks + 1
  updatePeer key ({ · with knocks })
  for addr in addrs do
    let knock ← sealPlain sk ⟨unreliablePing, none, knockCodec.encode knocks⟩
    discard <| Handler.ask (Overlay.EndpointOp.sendOn endpoint (.direct addr) knock)

/-- Get the addresses where a member may be. If there are too many, we get other ones for the next
knock. -/
private def doorsOf (c : Chat β σ) (p : Peer β σ) (told : SocketAddr) :
    ChatH β σ ε (Array SocketAddr) := do
  -- At home, the public address often doesn't work. The node of a contact answers somewhere else,
  -- and uses the same port.
  let own ← match p.contact with
    | some contact => Handler.ask (Messaging.InternalOp.contactAddr contact)
    | none => pure none
  -- Another member may be any node in our network. All of these nodes can read our key for the
  -- group from a knock. Nobody can join a closed group to find out who we are.
  let isHome := !c.isOpen && c.selfAddr.any (·.ip.sameHost told.ip)
  let home ← if isHome then Handler.ask (Overlay.NetOp.lanAddrs (β := β)) else pure #[]
  let doors := (own.toArray ++ home).foldl (init := #[told]) fun acc addr =>
    if acc.contains addr then acc else acc.push addr
  let first := p.knocks.toNat * maxDoors % doors.size
  return (doors ++ doors).extract first (first + min maxDoors doors.size)

/-- Seal and send one `Plain` datagram to `key`. Returns the routes that took
the packet. -/
def sendPlain (key : PublicKey β .member) (plain : Plain β)
    (overrideKey : Option (SharedKey σ) := none) : ChatH β σ ε Overlay.SentRoutes := do
  let c ← get
  let some endpoint := c.endpoint | return {}
  let some p := c.peer? key | return {}
  let some sk := overrideKey <|> p.shared | return {}
  let sent ← Handler.ask (Overlay.EndpointOp.send endpoint key .data (← sealPlain sk plain))
  if plain.number.isSome && sent.relayFull && !sent.direct then
    updatePeer key ({ · with sendBlocked := true })
  if let some addr := sent.knock then
    knockAt key (← doorsOf c p addr)
  return sent

/-- Send an unreliable packet to a handshaked member. Returns `true` if a route
accepted it. -/
def sendUnreliable (key : PublicKey β .member) (type : UInt8) (data : β) : ChatH β σ ε Bool := do
  let some p := (← get).peer? key | return false
  if !p.handshaked then return false
  return (← sendPlain key ⟨type, none, data⟩).any

/-- Send packets from the send window of a member. -/
def sendParts (key : PublicKey β .member) (parts : Array (Outgoing β σ)) : ChatH β σ ε Unit := do
  for part in parts do
    discard <| sendPlain key ⟨part.type, some part.number, part.data⟩ part.sealKey

/-- Send the oldest packets again that a member didn't acknowledge. -/
def sendUnacked (key : PublicKey β .member) : ChatH β σ ε Unit := do
  let some p := (← get).peer? key | return
  if !p.handshaked then return
  updatePeer key ({ · with sendBlocked := false })
  for part in p.delivery.oldestUnacked windowFlushLimit do
    let sent ← sendPlain key ⟨part.type, some part.number, part.data⟩ part.sealKey
    if sent.relayFull && !sent.direct then break

/-- Queue and transmit a reliable packet. Returns `true` iff the packet fit in
the member's send window. -/
def sendReliable (key : PublicKey β .member) (type : UInt8) (data : β)
    (sealKey : Option (SharedKey σ) := none) : ChatH β σ ε Bool := do
  let some p := (← get).peer? key | return false
  if !p.handshaked then return false
  let now ← Handler.now
  let some (delivery, parts) := p.delivery.send now type data sealKey p.sendCap | return false
  updatePeer key ({ · with delivery })
  sendParts key parts
  return true

/-- Send a packet to all confirmed members. Returns `(confirmedCount, skipped)`. -/
def sendAll (type : UInt8) (data : β) (reliable : Bool := true) :
    ChatH β σ ε (Nat × Array (PublicKey β .member)) := do
  let targets := (← get).confirmed.map (·.key)
  let mut skipped := #[]
  for key in targets do
    let ok ← if reliable then sendReliable key type data else sendUnreliable key type data
    if !ok then skipped := skipped.push key
  return (targets.size, skipped)

def broadcast (castType : UInt8) (data : β) :
    ChatH β σ ε (Nat × Array (PublicKey β .member)) :=
  sendAll dataBroadcast (broadcastPayload castType data) true

/-- Send a reliable update to all confirmed members, marking `pending` on any peer
that cannot queue it yet. When `fullState` is true, a successful send clears an
earlier pending mark for the same category. -/
def sendAllPending (type : UInt8) (data : β) (pending : PendingSendKind)
    (fullState : Bool := true) : ChatH β σ ε Unit := do
  let targets := (← get).confirmed.map (·.key)
  let now ← Handler.now
  for key in targets do
    let c ← get
    -- The settings contain the password.
    if pending matches .sharedState then
      if !(c.peer? key).any fun p => c.isInformed p || c.canSendSettings p now then continue
    let defer := ((← get).peer? key).any (·.pending.blockedBy pending)
    let ok ← if defer then pure false else sendReliable key type data
    if !ok || fullState then
      setPending key pending !ok

def sendAck (key : PublicKey β .member) (number : UInt64) (again : Bool)
    (overrideKey : Option (SharedKey σ) := none) : ChatH β σ ε Unit := do
  let some p := (← get).peer? key | return
  if !p.handshaked then return
  let body := (ackCodec (β := β)).encode (if again then 1 else 0, number)
  let _ ← sendPlain key ⟨unreliableAck, none, body⟩ overrideKey

/-- Ask a member for the packets that we miss. -/
def requestMissing (key : PublicKey β .member) (overrideKey : Option (SharedKey σ) := none) :
    ChatH β σ ε Unit := do
  let some p := (← get).peer? key | return
  if !p.handshaked then return
  let (delivery, missing) := p.delivery.requestMissing (← Handler.now)
  updatePeer key ({ · with delivery })
  for number in missing do
    sendAck key number true overrideKey

/-! ### Handshakes and sync requests -/

private def buildHandshakePacket (key : PublicKey β .member) (response : Bool)
    (sessionPub : PublicKey β .session) (request join : UInt8) : ChatH β σ ε (Option β) := do
  let c ← get
  let relay := c.endpointRelays[← Handler.randBelow c.endpointRelays.size]?.map AnyNode.ofTcp
  let hs : Handshake β :=
    { response, session := sessionPub, sig := c.selfKey.signing, request, join, relay }
  let some (nonce, box) ← Handler.keySeal c.selfBox key hs | return none
  return some (Wire.encode (Packet.handshake c.selfKey.encryption key nonce box.cipher))

/-- Send a handshake packet on one specific route without touching active peer
session or sequence state. -/
def sendHandshakeOn (key : PublicKey β .member) (route : Overlay.Route β .member)
    (response : Bool) (sessionPub : PublicKey β .session) (request join : UInt8) :
    ChatH β σ ε Unit := do
  let some endpoint := (← get).endpoint | return
  let some bytes ← buildHandshakePacket key response sessionPub request join | return
  let _ ← Handler.ask (Overlay.EndpointOp.sendOn endpoint route bytes)

/-- Send a handshake request or response. Always advances `nextHandshake` to
`now + handshakeInterval` so the handshake timer satisfies the `fire` law. -/
def sendHandshake (key : PublicKey β .member) (response : Bool) : ChatH β σ ε Unit := do
  let now ← Handler.now
  updatePeer key ({ · with nextHandshake := now + handshakeInterval })
  let c ← get
  let some p := c.peer? key | return
  let some endpoint := c.endpoint | return
  -- Members of a closed group ignore `joinPublic`. The group can close while we are away.
  let join := if response then joinPublic else if c.hasShared then joinPrivate else c.join
  let some bytes ← buildHandshakePacket key response p.session.publicKey p.request join | return
  let ok := (← Handler.ask (Overlay.EndpointOp.send endpoint key .setup bytes)).any
  -- Sequence number 1 is the handshake request and 2 is the response.
  updatePeer key fun p =>
    { p with
      handshakeSent := p.handshakeSent || ok
      goFirst := p.goFirst || c.goesFirst key (weContact := !response) now
      delivery := { p.delivery with sendSequence := if response then 3 else 2 } }

/-- Add a discovered member with its advertised contact details and send the
first handshake request. `Overlay` picks UDP, routed relay, or out-of-band relay
delivery. -/
def addDiscoveredPeer (key : PublicKey β .member) (addr : Option SocketAddr)
    (relay : Option (AnyNode β)) (request : UInt8) : ChatH β σ ε Bool := do
  let added ← addPeer key addr
  if !added then return false
  if let some r := relay then
    addRelay key r true
  updatePeer key ({ · with request, pendingResponse := false })
  sendHandshake key false
  return true

/-- Load saved peers and immediately attempt their first handshake. -/
def loadPeers (saved : Array (SavedPeer β)) : ChatH β σ ε Unit := do
  for s in saved do
    if !s.valid then continue
    let _ ← addDiscoveredPeer s.key s.addr s.relay requestInvite
  modify Chat.updateRoles

def passwordField (c : Chat β σ) : β :=
  let pw := c.password
  if WireBytes.isEmpty pw then WireBytes.empty else (paddedRaw (β := β) maxPassword).encode pw

/-- Prove to a peer that we have our settings. If it has the same ones, it knows our password too.
We also tell the version, so that the peer knows who has newer ones. -/
def sendProof (key : PublicKey β .member) : ChatH β σ ε Unit := do
  let c ← get
  if WireBytes.isEmpty c.password then return
  let some ss := c.shared | return
  let proof := settingsProof ss.signature c.selfKey.encryption key
  discard <| sendUnreliable key unreliableProof (proofCodec.encode (ss.state.version, proof))

/-- Send our password to a peer. If we can't go first, we only prove that we know it. -/
def sendInviteRequest (key : PublicKey β .member) : ChatH β σ ε Unit := do
  let c ← get
  let some p := c.peer? key | return
  if !p.handshaked then return
  let withheld := !c.canSendPassword p
  let ok ← if withheld then pure true else sendReliable key dataInviteRequest (passwordField c)
  updatePeer key fun q =>
    { q with inviteWithheld := withheld, pending := q.pending.set .inviteRequest !ok }
  if withheld then sendProof key

/-- The peer has shown that it knows our password. Send the invite request that we withheld. -/
def allowPassword (key : PublicKey β .member) : ChatH β σ ε Unit := do
  let some p := (← get).peer? key | return
  modify (·.setInformed key)
  if p.inviteWithheld then
    sendInviteRequest key

def selfInfo (c : Chat β σ) : β :=
  passwordField c ++ Wire.encode (β := β) (PeerInfo.mk c.nick c.status)

def introduce (key : PublicKey β .member) : ChatH β σ ε Unit := do
  let c ← get
  let some p := c.peer? key | return
  if !p.handshaked then return
  if !c.canSendPassword p then
    updatePeer key ({ · with inviteWithheld := !p.confirmed })
    sendProof key
    return
  if ← sendReliable key dataPeerInfoResponse (selfInfo c) then
    updatePeer key (·.sentInfo)
  else
    setPending key .peerInfo true

def sendPeerExchange (key : PublicKey β .member) : ChatH β σ ε Unit := do
  let some p := (← get).peer? key | return
  if !p.introduced then
    introduce key
  let some p := (← get).peer? key | return
  -- A member must introduce itself again after a new handshake. c-toxcore waits until we ask.
  if (!p.confirmed || p.awaitedSince.isSome) && !p.peerInfoRequested then
    let ok ← sendReliable key dataPeerInfoRequest WireBytes.empty
    if ok then
      updatePeer key ({ · with peerInfoRequested := true })

/-- Schedule a jittered, zero-slack `syncPeers` retry after
`base + syncRequestLimit` so peers do not coalesce back into lockstep. -/
def armSyncRetry (key : PublicKey β .member) (base : Time) (retries : Nat := 0) :
    ChatH β σ ε Unit := do
  let jitter ← Handler.randBelow syncRetryJitterMs
  let due := Interval.at (base + syncRequestLimit + Duration.millis jitter)
  modify fun c =>
    { c with syncRetryPeer := some key, nextSyncRetry := some due, syncRetries := retries }

/-- Send a sync request if the member can have our password. -/
private def requestSync (key : PublicKey β .member) (flags : UInt16) : ChatH β σ ε Bool := do
  let c ← get
  if !(c.peer? key).any c.canSendPassword then return false
  let payload := (Codec.u16 (β := β)).encode flags ++ passwordField c
  let ok ← sendReliable key dataSyncRequest payload
  if !ok then return false
  let wantPeers := flags &&& syncPeers != 0
  let wantData := flags &&& (syncState ||| syncTopic) != 0
  if wantPeers || wantData then
    updatePeer key fun p =>
      { p with
        syncRequested := if wantPeers then true else p.syncRequested
        syncResponses := if wantPeers then 0 else p.syncResponses
        awaitingSync := p.awaitingSync || wantData }
  return true

def sendSyncRequest (key : PublicKey β .member) (flags : UInt16) (retries : Nat := 0) :
    ChatH β σ ε Bool := do
  let now ← Handler.now
  if (← get).lastSyncRequest.any (now < · + syncRequestLimit) then return false
  if !(← requestSync key flags) then return false
  modify ({ · with lastSyncRequest := some now })
  if flags &&& syncPeers != 0 then
    if retries < maxSyncRetries then
      armSyncRetry key now retries
    else
      modify Chat.clearSyncRetry
  return true

/-- Keep the keys of the last minute. -/
private def lately (now : Time) (keys : BoundedArray n (PublicKey β .member × Time)) :
    BoundedArray n (PublicKey β .member × Time) :=
  keys.filter fun (_, time) => now < time + introducedTtl

/-- Stay on the relays that others know us by. Members without UDP can only reach us there. -/
def listenOnRelays : ChatH β σ ε Unit := do
  let c ← get
  let some endpoint := c.endpoint | return
  let relays ← if c.lastRelays.isEmpty then Handler.ask (Overlay.NetOp.sharedRelays (β := β))
    else pure c.lastRelays.items
  for relay in relays.extract 0 sharedRelays do
    Handler.ask (Overlay.EndpointOp.listenOn endpoint relay)

/-- Find out if a stranger is a new member. c-toxcore doesn't introduce those. If a stranger tries
to connect again, ask up to three members for a list. We don't answer before one of them introduces
the stranger. In a big group, only some of us have to ask, because we introduce new members to
everybody. -/
def askWho (key : PublicKey β .member) : ChatH β σ ε Unit := do
  let now ← Handler.now
  let c ← get
  let strangers := lately now c.strangers
  let questions := lately now c.questions
  let again := strangers.any (·.1 == key)
  if !c.hasShared || c.isKicked key || (!again && strangers.size == maxStrangers) then return
  let strangers := ((strangers.filter (·.1 != key)).pushEvictOldest (key, now)).1
  modify ({ · with strangers, questions })
  if !again || questions.size == maxQuestions
      || questions.any (fun (_, asked) => now < asked + syncPeerListLimit) then return
  let others := c.confirmed.filter c.canSendPassword
  if (← Handler.randBelow (max maxAsking others.size)) ≥ maxAsking then return
  modify ({ · with questions := (questions.pushEvictOldest (key, now)).1 })
  let start ← Handler.randBelow others.size
  for i in [0 : min 3 others.size] do
    if let some p := others[(start + i) % others.size]? then
      discard <| requestSync p.key syncPeers

def sendRandomSyncRequest (flags : UInt16) : ChatH β σ ε Unit := do
  let peers := (← get).confirmed
  if let some p := peers[← Handler.randBelow peers.size]? then
    discard <| sendSyncRequest p.key flags

def modListPacket (c : Chat β σ) : β :=
  (modListCodec (β := β)).encode c.moderation.moderators

def sanctionsPacket? (c : Chat β σ) : Option β :=
  c.moderation.credentials.map fun creds =>
    SanctionList.packetCodec.encode ⟨c.moderation.sanctions, creds⟩

/-! ### Relay sharing, key rotation, and pending-send flushing -/

/-- Send up to `sharedRelays` local endpoint relays to `key`. Returns `true` if the
packet was queued or there are no endpoint relays to share. -/
def sendRelayShare (key : PublicKey β .member) : ChatH β σ ε Bool := do
  let now ← Handler.now
  let c ← get
  let some p := c.peer? key | return true
  let count := c.endpointRelays.size
  if count == 0 then return true
  let picked := (List.range sharedRelays).filterMap (fun i =>
    c.endpointRelays[(p.relayShareIndex + i) % count]?) |>.eraseDups |>.toArray
  let nodes := BoundedArray.truncate (cap := sharedRelays) (picked.map AnyNode.ofTcp)
  let ok ← sendReliable key dataRelays ((relaysCodec (β := β)).encode nodes)
  if !ok then return false
  let nextIdx := (p.relayShareIndex + sharedRelays) % count
  updatePeer key fun q =>
    { q with nextRelayShare := now + relayShareInterval, relayShareIndex := nextIdx }
  for node in nodes.items do
    addRelay key node false
  return true

/-- Start a key rotation for an XOR-closer peer. When the send window is full,
marks `keyRotationWaitingWindow` so an incoming acknowledgement retries it
without polling. -/
def tryStartKeyRotation (key : PublicKey β .member) : ChatH β σ ε Unit := do
  let now ← Handler.now
  let c ← get
  let some p := c.peer? key | return
  if !p.closer || !p.confirmed || !p.handshaked || c.state != .connected then return
  let session ← Handler.randSecret .session
  let payload := (keyRotationCodec (β := β)).encode (0, session.publicKey)
  if ← sendReliable key dataKeyRotation payload then
    updatePeer key ({ · with
      rotating := some session
      keyRotationWaitingWindow := false
      lastKeyRotation := now
      lastKeyRotationAttempt := none })
  else
    updatePeer key ({ · with keyRotationWaitingWindow := true })

private def pendingPacket? (c : Chat β σ) (p : Peer β σ) (now : Time) :
    PendingSendKind → Option (UInt8 × β)
  | .inviteRequest =>
    if c.canSendPassword p then some (dataInviteRequest, passwordField c) else none
  | .inviteResponse =>
    if c.hasShared && c.hasRoomFor p then some (dataInviteResponse, WireBytes.empty) else none
  | .peerInfo =>
    if c.hasRoomFor p && c.canSendPassword p then some (dataPeerInfoResponse, selfInfo c)
    else none
  | .sharedState =>
    -- The password can have changed since the peer asked for the settings.
    if c.isInformed p || c.canSendSettings p now then
      c.shared.map fun ss => (dataSharedState, SignedShared.codec.encode ss)
    else none
  | .modList => some (dataModList, modListPacket c)
  | .sanctions => (sanctionsPacket? c).map fun pkt => (dataSanctions, pkt)
  | .topic => c.topic.map fun st => (dataTopic, SignedTopic.codec.encode st)
  | .nick => some (dataBroadcast, broadcastPayload castNick (WireBytes.ofBytes c.nick))
  | .status =>
    let body := WireBytes.push WireBytes.empty c.status.toUInt8
    some (dataBroadcast, broadcastPayload castStatus body)
  | .relayShare | .syncPeers => none

/-- Send a pending update. Returns `false` if it has to wait. -/
private def flushKind (key : PublicKey β .member) (kind : PendingSendKind) :
    ChatH β σ ε Bool := do
  let c ← get
  let some p := c.peer? key | return false
  if !p.pending.get kind then return true
  if let some (type, payload) := pendingPacket? c p (← Handler.now) kind then
    if !(← sendReliable key type payload) then return false
    if kind == .peerInfo then updatePeer key (·.sentInfo)
  setPending key kind false
  return true

/-- Make the announce for a member, including one of its relays. -/
private def announceOf (p : Peer β σ) : ChatH β σ ε (GroupAnnounce β) := do
  let relay := p.ownRelays.get? (← Handler.randBelow p.ownRelays.size)
  return { key := p.key, addr := p.addr, relay }

/-- Introduce a new member to all peers that don't know it yet. -/
def introduceToOthers (key : PublicKey β .member) : ChatH β σ ε Unit := do
  let now ← Handler.now
  let c ← get
  let some newcomer := c.peer? key | return
  let ann ← announceOf newcomer
  if !ann.valid || !c.isInformed newcomer then return
  let asked := (lately now c.questions).any (·.1 == key)
  let needsIt (p : Peer β σ) : Bool :=
    -- The newcomer contacts all members on our list. Closed groups reject unknown peers. We also
    -- tell them about a stranger that we asked about.
    if p.kicked then false
    else if p.confirmed && (newcomer.lastSyncResponse.isSome || asked) then !c.isOpen
    -- These peers got our list before. We don't answer them again yet.
    else p.lastSyncResponse.any (now < · + pingInterval)
  let others := c.peers.foldl (init := #[]) fun out other p =>
    if other != key && p.handshaked && needsIt p then out.push other else out
  for other in others do
    let _ ← sendReliable other dataSyncResponse (GroupAnnounce.codec.encode ann)

/-- Send the rest of our peer list. Returns `false` if it has to wait. -/
private def flushSyncPeers (key : PublicKey β .member) : ChatH β σ ε Bool := do
  let now ← Handler.now
  let c ← get
  let some p := c.peer? key | return false
  if !p.pending.get .syncPeers then return true
  let mut sent := p.pending.syncPeerCursor.isSome
  -- `c.confirmed` visits keys in ascending `TreeMap` order.
  for other in c.confirmed do
    if p.pending.syncPeerCursor.any (fun cur => compare other.key cur != .gt) then continue
    if other.key == key || other.key.fingerprint == key.fingerprint then continue
    -- The peer goes first with these members.
    if !c.isInformed other then continue
    let ann ← announceOf other
    if !ann.valid then continue
    if !(← sendReliable key dataSyncResponse (GroupAnnounce.codec.encode ann)) then return false
    sent := true
    modify ({ · with lastSyncPeerList := some now })
    updatePeer key fun q => { q with pending := { q.pending with syncPeerCursor := some other.key } }
  if !sent then
    if !(← sendReliable key dataSyncResponse WireBytes.empty) then return false
  updatePeer key fun q =>
    { q with pending := { q.pending.set .syncPeers false with syncPeerCursor := none } }
  return true

/-- Tell a member that somebody was kicked. -/
def sendKick (key target : PublicKey β .member) : ChatH β σ ε Bool :=
  sendReliable key dataBroadcast (kickPayload target)

/-- Check if this member invited the kicked one again if it introduces it. If somebody didn't hear of
the kick, the kicked one can also have come back without an invite. The founder can still have it for
a moment after we told that member. -/
def mayInvite (c : Chat β σ) (p : Peer β σ) (target : PublicKey β .member) (now : Time) : Bool :=
  p.role == .founder && p.confirmed && c.confirmed.all (knowsKick · target)
    && c.kickMissed.all (· + confirmedTimeout ≤ now) && !c.timedOut.any (·.missedKick)

/-- Send the kicks that the member hasn't heard of. Returns `false` if some have to wait. -/
def flushKicks (key : PublicKey β .member) : ChatH β σ ε Bool := do
  let c ← get
  let some p := c.peer? key | return false
  let targets := p.pending.kicks.items.filter fun target => !(c.peer? target).any (·.confirmed)
  let mut sent := 0
  for target in targets do
    if !(← sendKick key target) then break
    sent := sent + 1
  let kicks := BoundedArray.truncate (targets.extract sent targets.size)
  updatePeer key fun q => { q with pending := { q.pending with kicks } }
  return kicks.isEmpty

/-- Flush a deferred key rotation and any pending updates for `key` in dependency
order when send-window space is available. -/
def flushPending (key : PublicKey β .member) : ChatH β σ ε Unit := do
  let c ← get
  if !c.active then return
  let some p := c.peer? key | return
  if !p.handshaked || !p.delivery.hasRoomFor 1 p.sendCap then return
  if p.confirmed && p.keyRotationWaitingWindow then
    tryStartKeyRotation key
  for kind in [.inviteRequest, .inviteResponse, .peerInfo] do
    if !(← flushKind key kind) then return
  if p.confirmed || c.hasShared then
    for kind in [.sharedState, .modList, .sanctions, .topic] do
      if !(← flushKind key kind) then return
    if !(← flushSyncPeers key) then return
  if !p.confirmed || !(← flushKicks key) then return
  for kind in [.nick, .status] do
    if !(← flushKind key kind) then return
  if p.pending.get .relayShare then
    if ← sendRelayShare key then
      setPending key .relayShare false

/-- Send our settings to a peer after one of us missed a password change. The peer can't
ask for them, because the request must contain our password. -/
def sendSettings (key : PublicKey β .member) : ChatH β σ ε Unit := do
  let c ← get
  let some p := c.peer? key | return
  if !c.hasShared || !c.canSendSettings p (← Handler.now) then return
  setPending key .sharedState true
  flushPending key

end Send

end Chat

end Tox.Group
