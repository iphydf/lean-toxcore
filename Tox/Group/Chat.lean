import Tox.Group.Handlers

/-!
Single-group packet delivery, handshakes, contact packets, reactive lower-layer
events, and scheduled timers.
-/

namespace Tox.Group

open Crypto Framework Net Wire

namespace Chat

section Protocol

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-! ### In-order delivery and draining -/

/-- The address that a packet came from if it didn't use a relay. -/
private def sourceOf : Overlay.Route β .member → Option SocketAddr
  | .direct addr => some addr
  | _ => none

/-- Tell `Overlay` that a packet from a member is genuine. Returns the route to the member. -/
private def authenticate (p : Peer β σ) (route : Overlay.Route β .member) :
    ChatE β σ (Option Transport) := do
  let some endpoint := (← get).endpoint | return p.route
  Handler.ask (Overlay.EndpointOp.authenticated endpoint p.key route)

/-- Commit and deliver one in-order packet if `clientWindow` (and key-rotation
window room) allows. Returns `true` when draining may continue. -/
private def deliverOne (key : PublicKey β .member) (number : UInt64) (type : UInt8) (data : β)
    (nextDelivery : Delivery β σ) (refreshLiveness : Bool)
    (defaultAckKey : Option (SharedKey σ) := none) : ChatE β σ Bool := do
  let now ← Handler.now
  let c ← get
  let some p := c.peer? key | return false
  if mayEmitEvent c type && (← Handler.clientWindow) == 0 then
    if refreshLiveness then
      updatePeer key ({ · with lastReceived := now })
    return false
  if type == dataKeyRotation && keyRotationBlocked p nextDelivery data now then
    updatePeer key fun q =>
      { q with
        lastReceived := if refreshLiveness then now else q.lastReceived
        aheadBlockedByWindow := q.aheadBlockedByWindow || !refreshLiveness || q.delivery.hasReadyAhead }
    return false
  updatePeer key fun q =>
    { q with
      delivery := nextDelivery
      aheadBlockedByWindow := false
      lastReceived := if refreshLiveness then now else q.lastReceived }
  match ← handleData key number type data with
  | .ack ackKey =>
    sendAck key number false (ackKey <|> defaultAckKey)
    return true
  | .alreadyAcked => return true
  | .ackThenRemove exit msg resync =>
    -- Send the ACK before removing the peer from Overlay so relayed leaving
    -- peers receive it.
    sendAck key number false none
    removePeerEmit key exit msg
    if resync then stateError
    return false
  | .ackThenSelfKick =>
    sendAck key number false none
    disconnectSelfEmit (some key)
    return false
  | .dropNoAck => return true

/-- Get the number of bytes that a long packet of this member may have. -/
private def fragmentLimit (c : Chat β σ) (p : Peer β σ) : Nat :=
  if !p.handshaked then 0
  else if p.confirmed then maxFragmentBuffer
  else if c.state == .connecting || p.awaitingSync then unconfirmedFragmentLimit
  else 0

/-- Drain buffered out-of-order packets for `key` while in sequence and
`clientWindow` allows. -/
def deliverAhead (key : PublicKey β .member) : ChatE β σ Unit := do
  for _ in [0:deliveryWindow] do
    let c ← get
    if !c.active then break
    let some p := c.peer? key | break
    if !p.handshaked then break
    let some (number, type, data) := p.delivery.nextAhead | break
    let (delivery, arrival) :=
      p.delivery.receive type number data deliveryWindow (fragmentLimit c p)
    match arrival with
    | .deliver kind data =>
      if !(← deliverOne key number kind data delivery false) then break
    | _ => updatePeer key ({ · with delivery, aheadBlockedByWindow := false })

/-- Emit any held reject exits and `pendingReject` while `clientWindow` allows. -/
private def drainPendingReject : ChatE β σ Unit := do
  let c ← get
  if c.pendingExited.isEmpty && c.pendingReject.isNone then return
  let mut sent := 0
  for ex in c.pendingExited.items do
    if (← Handler.clientWindow) == 0 then break
    emitEvent (.peerExited c.chatId ex.key ex.exit ex.nick ex.message)
    sent := sent + 1
  let pendingExited := BoundedArray.truncate (c.pendingExited.items.extract sent c.pendingExited.size)
  modify ({ · with pendingExited })
  if let some reason := c.pendingReject then
    if pendingExited.isEmpty && (← Handler.clientWindow) > 0 then
      emitEvent (.rejected c.chatId reason)
      modify ({ · with pendingReject := none })

/-- Drain held reject events and buffered out-of-order packets while the client's window
allows. -/
def drainAhead : ChatE β σ Unit := do
  drainPendingReject
  let keys := (← get).readyAhead.toArray
  for key in keys do
    if !(← get).active then break
    deliverAhead key

/-! ### Unreliable packets -/

private def syncFlags (c : Chat β σ) (p : Peer β σ) (ping : Ping) (now : Time) : UInt16 :=
  let otherPeers := ping.peersChecksum != c.peersChecksum && !c.seesUnreached now ping
    && ping.peerCount.toNat ≥ c.confirmedCount
  -- We need a peer list to get connected.
  let peers : UInt16 := if otherPeers || c.state == .connecting then syncPeers else 0
  let credNewer := p.refusedCredentials != some ping.credentialsVersion
    && c.moderation.credentials.elim (ping.credentialsVersion > 0)
      (Moderation.versionNewer ·.version ping.credentialsVersion)
  let credEq := ping.credentialsVersion == c.moderation.credentialsVersion
    || !c.moderation.signedByModerators
  let state : UInt16 :=
    if ping.stateVersion > 0
        && (ping.stateVersion > c.effectiveStateVersion || credNewer || !c.moderatorsCurrent
          || (credEq && ping.rolesChecksum != c.pingRoles
            && p.rolesSynced != some ping.rolesChecksum)) then
      syncState
    else 0
  let newerTopic :=
    if c.topicLocked then
      ping.topicVersion > c.topicVersion
        || (ping.topicVersion == c.topicVersion && ping.topicChecksum > c.topicSum)
    else ping.topicChecksum > c.topicSum
  let otherTopic := ping.topicVersion != c.topicVersion || ping.topicChecksum != c.topicSum
  let topic : UInt16 := if newerTopic || (otherTopic && !c.topicAllowed) then syncTopic else 0
  peers ||| state ||| topic

private def handlePing (key : PublicKey β .member) (data : β) : ChatE β σ Bool := do
  let c ← get
  let some p := c.peer? key | return false
  let some ping := (Wire.codec (β := β) (α := Ping)).decode data | return false
  let now ← Handler.now
  let ours := c.effectiveStateVersion
  let newerSince :=
    if ping.stateVersion > ours then p.newerSince.filter (·.1 == ours) <|> some (ours, now)
    else none
  updatePeer key ({ · with newerSince, version := some ping.stateVersion })
  if !p.confirmed then return false
  if newerSince.any fun (_, since) => since + confirmedTimeout ≤ now then
    -- It doesn't answer our requests. We must have an old password.
    modify fun c => { c with rejectedBy := c.rejectedBy <|> some (key, now) }
    removePeerEmit key .disconnected
    return false
  -- After an outage, this member hasn't heard from us either. We don't wait until it gives up.
  if p.lastReceived + pingInterval + pingInterval < now then
    updatePeer key ({ · with nextPing := now })
  -- The peer can ask for them itself if there is no password. c-toxcore also does that while its
  -- lists contradict each other. It sends version 0 then.
  if 0 < ping.stateVersion && ping.stateVersion < c.effectiveStateVersion
      && !WireBytes.isEmpty c.sharedPassword then
    sendSettings key
  let flags := syncFlags c p ping now
  if ping.peersChecksum != c.peersChecksum && ping.peerCount.toNat ≥ c.confirmedCount then
    listenOnRelays
  if c.seesUnreached now ping then
    for ann in c.unreached now do
      if (ann.addr.isSome || ann.relay.isSome) && ((← get).peer? ann.key).isNone then
        discard <| addDiscoveredPeer ann.key ann.addr ann.relay requestPeerInfo
  if flags &&& syncPeers == 0 && c.syncRetryPeer == some key then
    modify Chat.clearSyncRetry
  if flags != 0 then
    let sent ← sendSyncRequest key flags
    if sent then
      if flags &&& syncState != 0 then
        updatePeer key fun q =>
          { q with
            rolesRequested := some ping.rolesChecksum
            rolesExpectSanctions := ping.credentialsVersion != 0 }
    else if flags &&& syncPeers != 0 then
      modify fun c => { c with syncRetryFlags := c.syncRetryFlags ||| flags }
      let now ← Handler.now
      let c ← get
      if c.nextSyncRetry.isNone then
        if let some last := c.lastSyncRequest then
          if now < last + syncRequestLimit then
            armSyncRetry key last 0
  if p.route != some .udp then
    if let some addr := ping.addr then
      let allowLan := c.cfg.lan || c.selfAddr.any (·.ip.isLan)
      if addr.isRoutable allowLan then
        setPeerAddr key addr true
        remember key
  return true

/-- Take a knock. Returns `false` if it's an old one. -/
private def takeKnock (key : PublicKey β .member) (number : UInt64) : ChatE β σ Bool := do
  let c ← get
  let some p := c.peer? key | return false
  if !p.confirmed || p.kicked || c.isKicked key || number ≤ p.knocked then return false
  updatePeer key ({ · with knocked := number })
  return true

/-- Handle one decoded unreliable packet. Returns `true` when the packet was accepted
and should refresh `lastReceived`. -/
private def handleUnreliable (key : PublicKey β .member) (type : UInt8) (data : β) :
    ChatE β σ Bool := do
  let c ← get
  let some p := c.peer? key | return false
  if type != unreliableAck && (p.kicked || c.isKicked key) then return false
  if type == unreliableAck then
    let some ((again, number), _) := (ackCodec (β := β)).getFrom data 0 | return false
    if again == 0 then
      if !p.delivery.unacked.contains number then return false
      let delivery := p.delivery.acknowledged (← Handler.now) number
      updatePeer key ({ · with delivery })
      if p.kicked then
        if (← flushKicks key) && ((← get).peer? key).any (·.delivery.allAcknowledged) then
          discard <| removePeerQuiet key .disconnected
        return true
      if c.state == .leaving && delivery.allAcknowledged then
        let _ ← removePeerQuiet key .selfDisconnected
        if (← get).peers.isEmpty then
          modify fun c => { c with deleted := true }
      else if c.active then
        flushPending key
        if ((← get).peer? key).any (·.delivery.hasReadyAhead) then
          deliverAhead key
      return true
    else if again == 1 then
      let now ← Handler.now
      if let some (delivery, parts) := p.delivery.answerRequest? now number then
        updatePeer key ({ · with delivery })
        sendParts key parts
        return p.confirmed
      return false
    else return false
  else if type == unreliablePing then
    handlePing key data
  else if type == unreliableProof then
    let some (version, proof) := proofCodec.decode data | return false
    updatePeer key ({ · with version := some version })
    -- Also check older signatures. The password is the same.
    let signatures := c.signatures.items ++ (c.shared.map (·.signature)).toArray
    let isRight := signatures.any fun signature =>
      settingsProof signature key c.selfKey.encryption == proof
    -- A password from our user isn't in the settings.
    if isRight && c.joinPassword.isNone && !c.isInformed p then
      allowPassword key
      -- The peer can still wait for our proof.
      if p.confirmed then sendProof key
    return true
  else if type == unreliableReject then
    let reason := RejectReason.ofUInt8 ((WireBytes.byteAt? data 0).getD 2)
    let byFounder := c.isFounderKey key
    -- Once we were in the group, strangers can't tell us to leave. We also ignore peers that can't
    -- have our password.
    if (c.hasShared && !byFounder && !c.isRemembered key) || !c.canSendPassword p then return false
    if reason == .password then
      -- One of us missed a password change.
      sendSettings key
      -- Only a member with newer settings can know better. Our user may have entered a new password.
      let ours := c.effectiveStateVersion
      if byFounder && c.joinPassword.isSome && p.version == some ours then
        -- The password in our settings is still right.
        let c := { c with joinPassword := none }
        set c
        let now ← Handler.now
        for p in c.peers.values do
          let goFirst := c.goesFirst p.key (weContact := true) now
          updatePeer p.key ({ · with informed := false, goFirst })
          if p.handshaked then sendInviteRequest p.key
        return false
      if c.hasShared && p.version.any (· ≤ ours) then return false
    let now ← Handler.now
    if c.rejectedBy.isNone then
      modify ({ · with rejectedBy := some (key, now) })
    -- A single member can be wrong. We ask all members again before we give up, and then only
    -- believe the founder, a second member, or the only member that we know. If others accept
    -- us, we only believe a founder with newer settings. c-toxcore doesn't tell us if they are.
    let accepted := c.state == .connected && c.confirmed.any (·.key != key)
    let again := c.rejectedBy.any fun (_, since) => since + unconfirmedTimeout ≤ now
    let outdated := reason == .password && byFounder && (p.version.isSome || again)
    -- The founder can still tell a member a new password. It can take a while to find it.
    let patience :=
      if c.hasShared && c.joinPassword.isNone then confirmedTimeout else unconfirmedTimeout
    -- Newcomers can't ask anybody else.
    let isLast := !c.hasShared && (p.contact.isSome || c.peers.size == 1)
    let sure := outdated || isLast || c.rejectedBy.any fun (first, since) =>
      since + patience ≤ now
        && (byFounder || first != key || c.saved.all (·.key == key)
          || (c.joinPassword.isSome && p.version.isSome))
    if (accepted && !outdated) || c.isFounder || !sure then
      if accepted && reason == .password then
        -- The founder knows which password is right.
        loadPeers (c.saved.items.filter fun s => c.isFounderKey s.key && !c.peers.contains s.key)
      return false
    let exited ← teardownDisconnected .disconnected
    modify fun c =>
      { c with pendingExited := BoundedArray.truncate exited, pendingReject := some reason }
    drainPendingReject
    return true
  else if type == dataCustom || type == dataCustomPrivate then
    let len := WireBytes.size data
    if !p.confirmed || len == 0 || len > maxCustom then return false
    if (← Handler.clientWindow) == 0 then return true
    handleCustom key (type == dataCustomPrivate) false data
    return true
  else return false

/-! ### Handshakes and outer data packets -/

private def openWithPeer (nonceKey : AuthKey σ) (p : Peer β σ) (now : Time) (nonce : Nonce β)
    (cipher : β) : Option (β × Option (SharedKey σ)) :=
  (p.shared.bind (·.openUntaggedRaw nonceKey nonce cipher)).map (·, none) <|> do
    let (prev, expiry) ← p.previousShared
    guard (now < expiry)
    some (← prev.openUntaggedRaw nonceKey nonce cipher, some prev)

/-- Stage a replacement handshake for an active peer and reply on `route`. We do
not touch the active session, relays, or overlay auth until `dataHandshakeAck`
proves the peer holds the new session secret. -/
private def stageRehandshake (sender : PublicKey β .member) (p : Peer β σ)
    (h : Handshake β) (route : Overlay.Route β .member) (now : Time) : ChatE β σ Unit := do
  if p.peerSession == some h.session then return
  let c ← get
  if (sourceOf route).isNone && h.relay.isNone && p.addr.isNone && p.relays.isEmpty then return
  if h.join == joinPublic && !c.isOpen then return
  -- Somebody else can send old handshakes again.
  if p.pendingRehandshake.any fun r =>
      r.peerSession != h.session && now < r.createdAt + handshakeInterval then
    return
  let reusable := p.pendingRehandshake.filter fun existing =>
    existing.peerSession == h.session && now < existing.createdAt + unconfirmedTimeout
  let pr ← match reusable with
    | some existing => pure existing
    | none => do
      let session ← Handler.randSecret .session
      let some shared := session.shared h.session | return
      pure { session, shared, peerSession := h.session, sig := h.sig
             request := h.request, join := h.join, relay := h.relay
             route, createdAt := now }
  updatePeer sender ({ · with pendingRehandshake := some pr })
  sendHandshakeOn sender route true pr.session.publicKey h.request joinPublic

/-- Try to open a reliable packet under a staged re-handshake key. Returns `true`
when the packet authenticated against the staged key. -/
private def tryPromoteRehandshake (sender : PublicKey β .member) (p : Peer β σ)
    (now : Time) (nonce : Nonce β) (cipher : β) (route : Overlay.Route β .member) :
    ChatE β σ Bool := do
  let some pr := p.pendingRehandshake | return false
  if pr.createdAt + unconfirmedTimeout ≤ now then return false
  let c ← get
  let some raw := pr.shared.openUntaggedRaw c.nonceKey nonce cipher | return false
  let some plain := Plain.decode? raw true | return true
  let some number := plain.number | return true
  if plain.type != dataHandshakeAck || (number != 2 && number != 3)
      || WireBytes.size plain.data > maxCustom then
    return true
  if pr.join == joinPublic && !c.isOpen then
    updatePeer sender ({ · with pendingRehandshake := none })
    return true
  let transport ← authenticate p route
  -- If the peer has another password now, it doesn't get further than this handshake.
  updatePeer sender fun q =>
    { q with awaitedSince := q.awaitedSince <|> some now }.resetSession
      now pr.session pr.shared pr.peerSession pr.sig (sourceOf route) transport
      (handshaked := false) (pendingResponse := true) (handshakeSent := true)
      (delivery := { received := number - 1, sendSequence := 3 })
      (request := pr.request)
  if let some relay := pr.relay then
    addRelay sender relay true
  let some p' := (← get).peer? sender | return true
  let (delivery', arrival) := p'.delivery.receive plain.type number plain.data unhandshakedAhead 0
  if let .deliver kind data := arrival then
    let cont ← deliverOne sender number kind data delivery' true none
    if cont then deliverAhead sender
  return true

/-- Handle an incoming `0x5a` handshake packet. -/
def handleHandshake (sender target : PublicKey β .member) (nonce : Nonce β) (cipher : β)
    (route : Overlay.Route β .member) : ChatE β σ Unit := do
  let now ← Handler.now
  let c ← get
  if !c.active || target != c.selfKey.encryption || sender == c.selfKey.encryption then return
  let bucket? := c.handshakeBucket.take maxNewHandshakes (.micros (1_000_000 / maxNewHandshakes)) now
  -- Reject unknown senders before calling `keyOpen` while rate-limited.
  if (c.peer? sender).isNone && bucket?.isNone then return
  let some h ← Handler.keyOpen c.selfBox sender nonce (⟨cipher⟩ : Sealed β (Handshake β)) | return
  if !(KeyPairPub.mk sender h.sig).valid then return
  let sourceAddr := sourceOf route
  if h.response then
    let c ← get
    let some p := c.peer? sender | return
    -- Ignore duplicate and unsolicited responses once handshaked so they cannot
    -- reset the session or rebind the address.
    if p.handshaked then return
    let some shared := p.session.shared h.session | return
    let transport ← authenticate p route
    let newSession := p.peerSession != some h.session
    updatePeer sender fun q =>
      q.resetSession now q.session shared h.session h.sig sourceAddr transport
        (handshaked := true) (pendingResponse := false) (handshakeSent := q.handshakeSent)
        (delivery := { sendSequence := max 2 q.delivery.sendSequence, received := 2 })
        (clearSync := true) (clearLastSync := newSession)
    if let some relay := h.relay then
      addRelay sender relay true
    let _ ← sendReliable sender dataHandshakeAck WireBytes.empty
    -- It only gets an answer. It doesn't have to know who we are.
    if c.isKicked sender then return
    if h.request == requestPeerInfo then sendPeerExchange sender
    else sendInviteRequest sender
  else
    let c ← get
    let mut fresh := false
    match c.peer? sender with
    | some p =>
      if p.handshaked then
        stageRehandshake sender p h route now
        return
      if p.peerSession.isSome && p.peerSession != some h.session && c.isKicked sender then return
    | none =>
      if sourceAddr.isNone && h.relay.isNone then return
      -- A kicked member can have missed the kick. We tell it at most once a minute.
      let missedKick := c.isKicked sender
        && c.kicked.any fun (key, told) => key == sender && told + confirmedTimeout ≤ now
      if !c.isOpen && h.join == joinPublic then return
      -- The founder can have invited it again. We wait until it had time to tell us.
      if missedKick && c.peers.values.any (mayInvite c · sender now) then
        -- It tries again every 22 seconds.
        let recent := c.returning.filter fun (_, since) => now < since + confirmedTimeout
        match recent.find? (·.1 == sender) with
        | none =>
          set { c with returning := (recent.pushEvictOldest (sender, now)).1 }
          return
        | some (_, since) => if now < since + returnDelay then return
      if !(c.isOpen || missedKick || c.isKnownPeer sender now) then
        askWho sender
        return
      let c := if missedKick then c.setKicked sender now else c
      let some handshakeBucket := bucket? | return
      set { c with handshakeBucket }
      if !(← addPeer sender sourceAddr) then return
      fresh := true
    let c ← get
    let some p := c.peer? sender | return
    if sourceAddr.isNone && h.relay.isNone && p.addr.isNone && p.relays.isEmpty then
      if fresh then removePeerEmit sender .disconnected
      return
    if h.join == joinPublic && !c.isOpen then
      if !p.confirmed then removePeerEmit sender .disconnected
      return
    let some shared := p.session.shared h.session | do
      if fresh then removePeerEmit sender .disconnected
      return
    if let some relay := h.relay then
      addRelay sender relay true
    let transport ← authenticate p route
    updatePeer sender fun q =>
      let newSession := q.peerSession != some h.session
      let reset := q.resetSession now q.session shared h.session h.sig sourceAddr transport
        (handshaked := false) (pendingResponse := true) (handshakeSent := false)
        (delivery := { received := 1, sendSequence := q.delivery.sendSequence })
        (request := h.request) (clearSync := newSession) (clearLastSync := newSession)
      -- Repeated handshakes don't count.
      let lastReceived := if newSession then now else q.lastReceived
      { reset with nextHandshake := now, lastReceived }
    sendHandshake sender true

/-- Record an accepted authenticated data packet. When `allowRebind` is false (held-back or
unreliable packets without replay protection, so all but knocks), a direct UDP packet only
refreshes `Overlay` when its source matches the stored address, matching
`c-toxcore`. -/
private def recordAuth (sender : PublicKey β .member) (route : Overlay.Route β .member)
    (usedPrev : Option (SharedKey σ)) (now : Time) (allowRebind : Bool) : ChatE β σ Unit := do
  let c ← get
  let some p := c.peer? sender | return
  let sourceAddr := sourceOf route
  let canAuth := allowRebind || sourceAddr.all (some · == p.addr)
  let route ← if canAuth then authenticate p route else pure p.route
  updatePeer sender fun q =>
    let grace := if usedPrev.isNone then some (now + previousKeyGraceAfterNew) else none
    let previousShared := (q.previousShared.filter (now < ·.2)).map fun (key, expiry) =>
      (key, grace.elim expiry (Time.min expiry))
    let addr := if allowRebind then sourceAddr <|> q.addr else q.addr
    { q with addr, route, previousShared }

private def takeDataPacket (reliable : Bool) (sender : PublicKey β .member) (nonce : Nonce β)
    (cipher : β) (route : Overlay.Route β .member) : ChatE β σ Bool := do
  let now ← Handler.now
  let c ← get
  if sender == c.selfKey.encryption then return false
  if !(c.active || (c.state == .leaving && !c.deleted && !reliable)) then return false
  let some p := c.peer? sender | return false
  -- The peer has our answer to its key rotation. We use the new key from now on.
  let p ← match p.nextShared with
    | some next =>
      if (next.openUntaggedRaw c.nonceKey nonce cipher).isNone then pure p
      else
        let previousShared := p.shared.map fun k => (k, now + deliveryTimeout)
        -- c-toxcore can't read the old key any more. If its acknowledgement of our answer got lost,
        -- the answer needs the new key as well.
        let delivery := p.delivery.forgetSealKeys
        let q := { p with shared := some next, nextShared := none, previousShared, delivery }
        updatePeer sender fun _ => q
        pure q
    | none => pure p
  let some (raw, usedPrev) := openWithPeer c.nonceKey p now nonce cipher | do
    if reliable && c.active then
      return ← tryPromoteRehandshake sender p now nonce cipher route
    return false
  let some plain := Plain.decode? raw reliable | return true
  match plain.number with
  | none =>
    if !p.handshaked || (c.state == .leaving && plain.type != unreliableAck) then return true
    let knock := if plain.type == unreliablePing then knockCodec.decode plain.data else none
    let accepted ← knock.elim (handleUnreliable sender plain.type plain.data) (takeKnock sender)
    if accepted then
      recordAuth sender route usedPrev now knock.isSome
      -- Our last packets went to the old address if the member moved.
      let moved := knock.isSome && (sourceOf route).any (some · != p.addr)
      updatePeer sender fun q =>
        { q with lastReceived := now, nextPing := if moved then now else q.nextPing }
      -- It may not know our address either.
      if moved then knockAt sender (sourceOf route).toArray
    return true
  | some number =>
    if !p.handshaked && plain.type != dataHandshakeAck then
      -- Buffer post-handshake packets (such as `dataInviteRequest`) that arrive
      -- ahead of `dataHandshakeAck` instead of waiting for a 2 s retransmit.
      if plain.type != dataFragment && number.toNat > p.delivery.received.toNat + 1 then
        let (delivery', arrival) :=
          p.delivery.receive plain.type number plain.data unhandshakedAhead 0
        if let .early true := arrival then
          recordAuth sender route usedPrev now true
          updatePeer sender ({ · with delivery := delivery', lastReceived := now })
      return true
    -- Handle simultaneous open. If our requests crossed and response 2 from the
    -- peer was lost, we accept `dataHandshakeAck` 3 to finish the handshake.
    let lostResponse :=
      !p.handshaked && p.pendingResponse && p.delivery.received == 1 && number == 3
    let baseDelivery := if lostResponse then p.delivery.advanceReceived 2 else p.delivery
    let isFar := number.toNat > p.delivery.received.toNat + unconfirmedAhead
    let aheadLimit :=
      if !p.handshaked then unhandshakedAhead
      else if !p.confirmed then unconfirmedAhead
      else if isFar then max unconfirmedAhead (groupAhead - c.aheadCount)
      else deliveryWindow
    let (delivery', arrival) :=
      baseDelivery.receive plain.type number plain.data aheadLimit (fragmentLimit c p)
    match arrival with
    | .invalid =>
      updatePeer sender fun q =>
        { q with
          delivery := delivery'
          aheadBlockedByWindow := if delivery'.received > q.delivery.received then false else q.aheadBlockedByWindow }
    | .duplicate =>
      sendAck sender number false usedPrev
    | .fragmentAck =>
      recordAuth sender route usedPrev now true
      updatePeer sender fun q =>
        { q with delivery := delivery', aheadBlockedByWindow := false, lastReceived := now }
      sendAck sender number false usedPrev
      deliverAhead sender
    | .early isKept =>
      if isKept then
        recordAuth sender route usedPrev now true
        updatePeer sender ({ · with delivery := delivery', lastReceived := now })
        if plain.type == dataKeyRotation then takeRotationAnswer sender plain.data
        -- Then the member only sends the missing ones again.
        sendAck sender number false usedPrev
    | .deliver kind data =>
      let held := (mayEmitEvent c kind && (← Handler.clientWindow) == 0)
        || (kind == dataKeyRotation && keyRotationBlocked p delivery' data now)
      recordAuth sender route usedPrev now (!held)
      let cont ← deliverOne sender number kind data delivery' true usedPrev
      if cont then deliverAhead sender
    requestMissing sender usedPrev
    return true

/-- Handle an incoming `0x5b` or `0x5c` data packet. Returns `true` when the
packet authenticated against this group's session key for `sender`. -/
def handleDataPacket (reliable : Bool) (sender : PublicKey β .member) (nonce : Nonce β)
    (cipher : β) (route : Overlay.Route β .member) : ChatE β σ Bool := do
  let now ← Handler.now
  let wasSilent := ((← get).peer? sender).any (·.lastReceived + silentTime < now)
  let isValid ← takeDataPacket reliable sender nonce cipher route
  -- The way to this member works again. Our last packets or its answers can have got lost.
  if wasSilent && ((← get).peer? sender).any (·.lastReceived == now) then
    sendUnacked sender
  return isValid

/-! ### Contact packets, announces, and reactive events -/

/-- Bind an unhandshaked unclaimed member to `contact` and copy the current
contact address if available. -/
private def attachContact (key : PublicKey β .member) (contact : PublicKey β .identity) :
    ChatH β σ ε Bool := do
  let some p0 := (← get).peer? key | return false
  if p0.handshaked || p0.confirmed || p0.contact.any (· != contact) then return false
  let fAddr ← Handler.ask (Messaging.InternalOp.contactAddr contact)
  -- We are a newcomer if we don't have any settings.
  let isInviter := !(← get).hasShared
  updatePeer key fun p => { p with contact := some contact, goFirst := p.goFirst || isInviter }
  -- Prefer the current contact address over any stale cached address.
  if let some addr := fAddr then
    setPeerAddr key addr true
  return true

private def connectThrough (key : PublicKey β .member) (contact : PublicKey β .identity)
    (relays : BoundedArray sharedRelays (AnyNode β)) : ChatH β σ ε Bool := do
  if !(← attachContact key contact) then return false
  for relay in relays.items do
    addRelay key relay true
  let some p := (← get).peer? key | return false
  if p.addr.isNone && p.relays.isEmpty then return false
  -- Try the inviter again later if it doesn't answer now. Other contacts can have been kicked.
  if !(← get).hasShared then remember key
  let now ← Handler.now
  updatePeer key fun q =>
    { q with
      request := requestInvite
      nextHandshake := if !q.handshaked && !q.handshakeSent then now else q.nextHandshake }
  return true

/-- Tell a contact again that we accept its invite, because the first answer can get lost. -/
private def acceptAgain (contact : PublicKey β .identity) : ChatH β σ ε Unit := do
  let c ← get
  if !c.isJoining then return
  let pkt := ContactPacket.accepted c.chatId c.selfKey.encryption
  let _ ← Handler.ask (Messaging.InternalOp.sendContactPacket contact .group (Wire.encode pkt))

/-- A contact invites us to a group that we already joined. We only need the invite if we
haven't connected yet. Returns `false` if another contact invited us before, or if we were kicked.
Our user decides about this one. -/
def handleInvite (contact : PublicKey β .identity) (inviter : PublicKey β .member) :
    ChatE β σ Bool := do
  let c ← get
  if !c.active then return false
  if !c.isJoining then return true
  if c.invitedBy.any (· != contact) then return false
  modify ({ · with invitedBy := some contact })
  let _ ← addPeer inviter none
  if ← attachContact inviter contact then
    acceptAgain contact
  return true

/-- Remember the key of a contact that accepted our invite. -/
private def acceptedBy (contact : PublicKey β .identity) (key : PublicKey β .member) :
    ChatE β σ Unit := do
  let now ← Handler.now
  modify fun c =>
    { c with
      invited := c.invited.filter (· != contact)
      kicked := c.kicked.filter (·.1 != key) }.recordIntroduced { key } now none

def handleContactAccepted (contact : PublicKey β .identity) (key : PublicKey β .member) :
    ChatE β σ Unit := do
  let c ← get
  if !c.active || key == c.selfKey.encryption then return
  if !c.invited.contains contact then return
  acceptedBy contact key
  let _ ← addPeer key none
  if !(← attachContact key contact) then return
  let now ← Handler.now
  let mainRelays ← Handler.ask (Overlay.NetOp.sharedRelays (β := β))
  let some p := (← get).peer? key | return
  if mainRelays.isEmpty && p.addr.isNone then return
  let chosen := BoundedArray.truncate (cap := sharedRelays) (mainRelays.map AnyNode.ofTcp)
  for relay in chosen.items do
    addRelay key relay false
  -- We must still accept the contact after a restart.
  remember key
  let c ← get
  let pkt := ContactPacket.confirmed c.chatId c.selfKey.encryption chosen
  let _ ← Handler.ask (Messaging.InternalOp.sendContactPacket contact .group (Wire.encode pkt))
  -- Let the invited contact initiate the handshake first.
  updatePeer key ({ · with nextHandshake := now + handshakeInterval })

def handleContactConfirmed (contact : PublicKey β .identity) (key : PublicKey β .member)
    (relays : BoundedArray sharedRelays (AnyNode β)) : ChatE β σ Unit := do
  let c ← get
  if !c.active || key == c.selfKey.encryption then return
  let some p := c.peer? key | return
  if p.confirmed || p.contact != some contact then return
  if !p.handshaked then
    discard <| connectThrough key contact relays
    return
  -- The inviter contacted us before this packet came. We can still lose it, so we remember it here.
  for relay in relays.items do
    addRelay key relay true
  if c.isJoining then remember key

def handleContactProbeResponse (contact : PublicKey β .identity) (key : PublicKey β .member)
    (relays : BoundedArray sharedRelays (AnyNode β)) : ChatE β σ Unit := do
  let now ← Handler.now
  let c ← get
  if !c.active || key == c.selfKey.encryption then return
  if !c.lastProbeAt.any (now < · + loadPeersInterval) then return
  -- In a closed group, a contact that we don't remember can be somebody who was kicked.
  let mayContact :=
    if c.hasShared then c.isOpen || c.isRemembered key || c.isFounderKey key
    else c.invitedBy.all (· == contact)
  if !mayContact then return
  let added ← addPeer key none
  let some p := (← get).peer? key | return
  if p.handshaked || p.confirmed || p.contact.any (· != contact) then return
  acceptAgain contact
  let ok ← connectThrough key contact relays
  if !ok && added then
    removePeerEmit key .disconnected

def handleProbe (contact : PublicKey β .identity) (salt : Fixed β 32) (digest : Hash32 β)
    (proof : Fixed β probeProofSize) : ChatE β σ Unit := do
  let c ← get
  if !c.active || !c.hasShared then return
  let self ← Handler.ask (Messaging.InternalOp.selfId (β := β))
  let some asker := openProbe c.chatId self salt digest proof | return
  -- We may not have heard that it accepted our invite.
  if c.invited.contains contact then acceptedBy contact asker.encryption
  else if !c.mayAsk asker (← Handler.now) then return
  let mainRelays ← Handler.ask (Overlay.NetOp.sharedRelays (β := β))
  let source := (if mainRelays.isEmpty then c.endpointRelays else mainRelays).extract 0 sharedRelays
  -- The contact comes to us on these relays. While we have a direct route to all other
  -- members, our endpoint isn't connected to any.
  if let some endpoint := c.endpoint then
    for relay in source do
      Handler.ask (Overlay.EndpointOp.listenOn endpoint relay)
  let chosen := BoundedArray.truncate (cap := sharedRelays) (source.map AnyNode.ofTcp)
  let pkt := ContactPacket.probeResponse c.chatId c.selfKey.encryption chosen
  let _ ← Handler.ask (Messaging.InternalOp.sendContactPacket contact .group (Wire.encode pkt))

def handleAnnounces (announces : BoundedArray maxSentAnnounces (GroupAnnounce β)) : ChatE β σ Unit := do
  if !(← get).searching || !(← get).active then return
  for ann in announces.items do
    if !ann.valid then continue
    let _ ← addDiscoveredPeer ann.key ann.addr ann.relay requestInvite

def onSelfAddr (addr : Option SocketAddr) : ChatE β σ Unit := do
  modify fun c => { c with selfAddr := addr }
  let c ← get
  if c.active && c.searching then
    let want := if c.cfg.udp then addr else none
    if want != c.announcedAddr then
      refreshAnnounce

def onEndpointRelays (relays : Array (NodeInfo β)) : ChatE β σ Unit := do
  modify fun c => c.setEndpointRelays relays
  let c ← get
  if c.active && c.searching then
    let relayChanged := match c.announcedRelay with
      | some rk => !relays.any (·.key == rk)
      | none => !relays.isEmpty
    if relayChanged then
      refreshAnnounce

def onPeerRoute (key : PublicKey β .member) (route : Option Transport) : ChatE β σ Unit := do
  updatePeer key ({ · with route })
  let c ← get
  if !c.active then return
  let some p := c.peer? key | return
  if route.isSome && !p.handshaked && !p.handshakeSent then
    sendHandshake key p.pendingResponse

def onPeerWritable (key : PublicKey β .member) : ChatE β σ Unit := do
  let c ← get
  if !(c.active || (c.state == .leaving && !c.deleted)) then return
  sendUnacked key

def onContactAddr (contact : PublicKey β .identity) (addr : Option SocketAddr) :
    ChatE β σ Unit := do
  let some addr := addr | return
  let c ← get
  if !c.active then return
  let matches_ := c.peers.foldl (init := #[]) fun acc _ p =>
    if !p.handshaked && p.contact == some contact && p.addr.isNone then
      acc.push (p.key, p.pendingResponse, p.handshakeSent)
    else acc
  for (key, resp, sent) in matches_ do
    setPeerAddr key addr false
    if !sent then sendHandshake key resp

def onOnlineContactsChanged (hasOnline : Bool) : ChatE β σ Unit := do
  let now ← Handler.now
  modify fun c =>
    let wakeNow := !c.hasOnlineContact && hasOnline && c.active && c.peers.isEmpty
    { c with
      hasOnlineContact := hasOnline
      nextLoadPeers := if wakeNow then Interval.at now else c.nextLoadPeers }

/-! ### Timers -/

/-- Tie a member to the relays that we stored for it. Some of them can work again. -/
private def tieStoredRelays (key : PublicKey β .member) : ChatE β σ Unit := do
  let some p := (← get).peer? key | return
  for relay in p.relays.items do
    addRelay key relay (own := false)

/-- If we don't know any address of a member, use the one of the contact. -/
private def followContact (p : Peer β σ) : ChatE β σ Unit := do
  let some contact := p.contact | return
  if let some addr ← Handler.ask (Messaging.InternalOp.contactAddr contact) then
    setPeerAddr p.key addr false

private def firePing (key : PublicKey β .member) : ChatE β σ Unit := do
  let now ← Handler.now
  let c ← get
  let some p := c.peer? key | return
  if !c.isInformed p then
    let canTell := c.isFounder && !c.restored
    if !canTell && c.passwordAt.any fun t => t < p.lastReceived && t + confirmedTimeout ≤ now then
      -- Nobody told it the new password. It may have been kicked.
      rejectPassword key
      removePeerEmit key .disconnected
      return
    -- In c-toxcore, the info contains the password.
    sendProof key
    discard <| sendReliable key dataPeerInfoRequest WireBytes.empty
  let direct := p.route == some .udp
  let tell := c.cfg.udp && c.isWan && !direct
  let ping : Ping :=
    { peersChecksum := c.peersChecksum
      peerCount := c.confirmedCount.toUInt16
      stateVersion := c.effectiveStateVersion
      credentialsVersion := c.moderation.credentialsVersion
      rolesChecksum := c.pingRoles
      topicVersion := c.topicVersion
      topicChecksum := c.topicSum
      addr := if tell then c.selfAddr else none }
  updatePeer key fun q =>
    let prev := q.previousShared.filter fun (_, exp) => now < exp
    let pending := q.pendingRehandshake.filter fun pr => now < pr.createdAt + unconfirmedTimeout
    -- Before we give up a silent member, we ping it more often.
    let left := (q.lastReceived + confirmedTimeout).since now
    { q with
      nextPing := now + min pingInterval (max (.seconds 4) (left / 3))
      previousShared := prev
      pendingRehandshake := pending }
  if p.route.isNone then
    tieStoredRelays key
  followContact p
  let _ ← sendUnreliable key unreliablePing (Wire.encode ping)

private def fireRelayShare (key : PublicKey β .member) : ChatE β σ Unit := do
  let now ← Handler.now
  updatePeer key ({ · with nextRelayShare := now + relayShareInterval })
  if !(← sendRelayShare key) then
    setPending key .relayShare true

private def fireResend (key : PublicKey β .member) : ChatE β σ Unit := do
  let now ← Handler.now
  let some p := (← get).peer? key | return
  if p.delivery.isLate now then
    if let some endpoint := (← get).endpoint then
      if !(← Handler.ask (Overlay.EndpointOp.peerSilent endpoint key)) then
        tieStoredRelays key
  let (delivery', again) := p.delivery.resend now
  updatePeer key ({ · with delivery := delivery' })
  sendParts key again
  requestMissing key

def peerTimed :
    Timed β σ (Below β) (Event β) (Chat β σ) (PublicKey β .member) (Peer β σ) PeerTimer where
  deadlines := peerDeadlines β σ
  fire key kind :=
    match kind with
    | .timeout | .deliveryTimeout => removePeerEmit key .timeout
    | .resend => fireResend key
    | .handshake => do
      let now ← Handler.now
      if let some p := (← get).peer? key then
        if p.handshaked then
          updatePeer key ({ · with nextHandshake := now + handshakeInterval })
          sendProof key
        else
          sendHandshake key p.pendingResponse
    | .ping => firePing key
    | .keyRotation => tryStartKeyRotation key
    | .relayShare => fireRelayShare key

/-- Make a probe that only `contact` can use. -/
def probeFor (contact : PublicKey β .identity) (salt : Fixed β 32) :
    ChatE β σ (Option (ContactPacket β)) := do
  let c ← get
  let some sig ← Handler.keySign c.selfSign (probeContents c.chatId salt contact) | return none
  let proof := maskProbe c.chatId salt (c.selfKey.signing.bytes.data ++ sig.bytes.data)
  return (Fixed.of? proof).map (.probe salt (probeDigest c.chatId salt))

/-- Ask contacts if they are in the group. -/
private def probe (contacts : Array (PublicKey β .identity)) : ChatE β σ Unit := do
  let now ← Handler.now
  modify ({ · with lastProbeAt := some now })
  for contact in contacts do
    let some pkt ← probeFor contact (Fixed.ofLit (← Handler.randBytes 32)) | return
    let _ ← Handler.ask (Messaging.InternalOp.sendContactPacket contact .group (Wire.encode pkt))

private def probeContacts : ChatE β σ Unit := do
  let contacts ← Handler.ask (Messaging.InternalOp.onlineContacts (β := β))
  if contacts.isEmpty then
    modify fun c => { c with hasOnlineContact := false }
    return
  probe contacts

/-- A contact came online. If we miss a member, it can be this one with a new address. -/
def onContactOnline (contact : PublicKey β .identity) : ChatE β σ Unit := do
  let c ← get
  if c.state == .connected && !c.isOpen && c.missesMember then
    probe #[contact]

private def fireReconnect : ChatE β σ Unit := do
  let now ← Handler.now
  let c ← get
  let away := c.timedOut.filter fun t =>
    now < t.lastSeen + reconnectStale && !(c.peer? t.peer.key).any (·.confirmed)
  let nextTry := Interval.periodic now reconnectInterval reconnectSlack
  let timedOut := away.map fun t => if t.nextTry.eligible now then { t with nextTry } else t
  modify ({ · with timedOut })
  let due := (away.items.filter (·.nextTry.eligible now)).map (·.peer)
  let first ← Handler.randBelow due.size
  loadPeers ((due.extract first due.size ++ due.extract 0 first).extract 0 maxReconnects)

private def fireLoadPeers : ChatE β σ Unit := do
  let now ← Handler.now
  let c ← get
  modify fun c =>
    { c with
      nextLoadPeers := Interval.periodic now loadPeersInterval loadPeersSlack }
  if c.hasValidSaved then
    loadPeers c.saved.items
  -- Skip a group that we just join by its ID, because nobody in it knows us yet.
  if c.hasOnlineContact && (c.hasShared || c.join == joinPrivate) then
    probeContacts

/-- Try a remembered member that isn't here. An outage can split a closed group into parts in
which nobody is alone. -/
private def fireMissingPeer : ChatE β σ Unit := do
  let now ← Handler.now
  let c ← get
  modify ({ · with missingPeerAt := some now })
  let missing := c.saved.items.filter fun s =>
    s.valid && c.isRemembered s.key && !c.peers.contains s.key
  if let some s := missing[← Handler.randBelow missing.size]? then
    loadPeers #[s]
  -- The missing members can have new addresses. Our contacts may know them.
  if c.hasOnlineContact && c.missesMember then
    probeContacts

private def fireSyncRetry : ChatE β σ Unit := do
  let now ← Handler.now
  let c ← get
  let some key := c.syncRetryPeer | return
  if !(c.peer? key).any (·.handshaked) || c.syncRetries ≥ maxSyncRetries then
    modify Chat.clearSyncRetry
    return
  if let some last := c.lastSyncRequest then
    if now < last + syncRequestLimit then
      armSyncRetry key last c.syncRetries
      return
  let retries := c.syncRetries + 1
  let sent ← sendSyncRequest key (syncPeers ||| c.syncRetryFlags) retries
  if !sent then
    if retries < maxSyncRetries then
      armSyncRetry key now retries
    else
      modify Chat.clearSyncRetry

private def fireUnsettledReport : ChatE β σ Unit := do
  let now ← Handler.now
  let c ← get
  for line in (c.statusLines now).splitOn "\n" do
    if !line.isEmpty then
      Handler.log .warn s!"group not settled: {line}"
  let since := c.unsettledSince.getD now
  let next :=
    if now < since + unsettledSettling then
      some (Interval.periodic now unsettledEarlyInterval unsettledEarlySlack)
    else none
  modify fun c => { c with unsettledSince := some since, nextUnsettledReport := next }

def chatTimed : SoloTimed β σ (Below β) (Event β) (Chat β σ) ChatTimer where
  deadlines := chatDeadlines β σ
  fire
    | .leaving => modify fun c => { c with deleted := true }
    | .reconnect => fireReconnect
    | .loadPeers => fireLoadPeers
    | .missingPeer => fireMissingPeer
    | .syncRetry => fireSyncRetry
    | .unsettledReport => fireUnsettledReport

/-- Fire all due timers for this chat. -/
def handleTimer : ChatE β σ Unit := do
  let firePeers : ChatE β σ Unit := peerTimed.handleTimer (·.peers.queue)
  if (← get).state == .leaving then
    chatTimed.handleTimer
    if !(← get).deleted then firePeers
  else
    firePeers
    if !(← get).deleted then chatTimed.handleTimer
  let now ← Handler.now
  modify (·.syncUnsettled now)

end Protocol

end Chat

end Tox.Group
