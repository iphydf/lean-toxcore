import Tox.Group.Send

/-!
Inbound reliable data, sync, topic, key-rotation, and moderation handlers for a
single group chat.
-/

namespace Tox.Group

open Crypto Framework Net Wire

/-- Outcome of handling one committed in-order reliable packet. -/
inductive DataOutcome (σ : Type) where
  | ack (key : Option (SharedKey σ) := none)
  | alreadyAcked
  | ackThenRemove (exit : Exit) (message : ByteArray := .empty) (resync : Bool := false)
  | ackThenSelfKick
  | dropNoAck

namespace Chat

section Handlers

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Check the password at the start of a packet and return the rest. Without a password, we
accept any. The rest then starts with it. -/
private def checkPassword (c : Chat β σ) (data : β) : Option β :=
  if WireBytes.isEmpty c.password then some data
  else do
    let (pw, pos) ← (paddedRaw (β := β) maxPassword true).getFrom data 0
    guard (pw == c.password)
    some (WireBytes.slice data pos (WireBytes.size data))

def stateError : ChatH β σ ε Unit := do
  let c ← get
  if !c.hasShared then
    modify fun c => c.setState .connecting
  else
    sendRandomSyncRequest syncState

private def sendReject (key : PublicKey β .member) (reason : RejectReason) : ChatE β σ Unit := do
  discard <| sendUnreliable key unreliableReject (WireBytes.push WireBytes.empty reason.toUInt8)

/-- Reject the password of a peer. We send the version of our settings first. The peer then knows
which password is older. -/
def rejectPassword (key : PublicKey β .member) : ChatE β σ Unit := do
  sendProof key
  sendReject key .password

/-- Let a peer into the group that sent the right password. -/
private def admit (key : PublicKey β .member) : ChatE β σ Unit := do
  updatePeer key ({ · with wantsIn := false })
  let ok ← sendReliable key dataInviteResponse WireBytes.empty
  setPending key .inviteResponse !ok

private def handleInviteRequest (key : PublicKey β .member) (data : β) :
    ChatE β σ (DataOutcome σ) := do
  let c ← get
  let some p := c.peer? key | return .ack
  let checked := checkPassword c data
  let hasPassword := checked.isSome && !WireBytes.isEmpty c.password
  if !c.hasShared then
    -- We answer when we are in. A founder that restarted alone needs this on c-toxcore. It
    -- never sends a ping otherwise, and we don't hear of others.
    updatePeer key ({ · with wantsIn := checked.isSome })
    if hasPassword then allowPassword key
    return .ack
  if !c.hasRoomFor p then
    sendReject key .full
    return .ackThenRemove .disconnected
  if checked.isNone then
    let now ← Handler.now
    -- One of us missed a password change. The peer answers with newer settings.
    if c.canSendSettings p now then
      sendSettings key
      return .ack
    rejectPassword key
    -- Members can still send us settings.
    if c.isRemembered key || c.isExpected key now then return .ack
    modify fun c => { c with saved := c.saved.filter (·.key != key) }
    return .ackThenRemove .disconnected
  admit key
  if hasPassword then allowPassword key
  return .ack

private def handleSyncRequest (key : PublicKey β .member) (data : β) : ChatE β σ Unit := do
  let now ← Handler.now
  let c ← get
  let some p := c.peer? key | return
  let some (flags, pos) := (Codec.u16 (β := β)).getFrom data 0 | return
  if !c.hasShared || p.lastSyncResponse.any (now < · + pingInterval) then return
  if (checkPassword c (WireBytes.slice data pos (WireBytes.size data))).isNone then
    -- We accepted the peer before. The password has changed since then.
    if c.canSendSettings p now then sendSettings key else rejectPassword key
    return
  if !WireBytes.isEmpty c.password then allowPassword key
  let mut kinds : List PendingSendKind := []
  if flags &&& syncState != 0 then
    kinds := [.sharedState, .modList]
    if c.moderation.hasCredentials then
      kinds := .sanctions :: kinds
  if flags &&& syncTopic != 0 && c.connectedAt.isSome && c.topic.any (·.info.version != 0) then
    kinds := .topic :: kinds
  if flags &&& syncPeers != 0 then
    if p.lastSyncResponse.isNone || c.lastSyncPeerList.all (· + syncPeerListLimit ≤ now) then
      updatePeer key fun q => { q with pending := { q.pending with syncPeerCursor := none } }
      kinds := .syncPeers :: kinds
  if kinds.isEmpty then return
  for kind in kinds do
    setPending key kind true
  updatePeer key ({ · with lastSyncResponse := some now })
  flushPending key

private def handleSyncResponse (key : PublicKey β .member) (data : β) : ChatE β σ Unit := do
  let c ← get
  let some p := c.peer? key | return
  -- In closed groups, members introduce invited peers without a sync request.
  let unasked := !p.syncRequested && p.confirmed && !c.isOpen
  if !(p.syncRequested || unasked) || p.syncResponses ≥ c.peerLimit then return
  updatePeer key ({ · with syncResponses := p.syncResponses + 1 })
  let ann? := GroupAnnounce.codec.decode data
  if ann?.isNone && !WireBytes.isEmpty data then return
  modify fun c => if c.syncRetryPeer == some key then c.clearSyncRetry else c
  let mut existing : Option (PublicKey β .member) := none
  if let some ann := ann?.filter (·.valid) then
    -- The founder knows of the kick and brings the member back, so it must have a new invite.
    let now ← Handler.now
    if mayInvite (← get) p ann.key now then
      modify fun c => { c with kicked := c.kicked.filter (·.1 != ann.key) }
    if (← get).isKicked ann.key then
      -- Repeat the kick. Somebody missed it.
      modify ({ · with kickMissed := some now })
      discard <| broadcast castKick (Wire.encode ann.key)
      if !p.confirmed then discard <| sendKick key ann.key
    else
      let trustIntro := p.confirmed || (if c.hasShared then !c.isOpen else c.join == joinPrivate)
      if trustIntro then
        let now ← Handler.now
        modify fun c => c.recordIntroduced ann now
      if !(← addDiscoveredPeer ann.key ann.addr ann.relay requestPeerInfo) then
        existing := some ann.key
  let c ← get
  let some p := c.peer? key | return
  if !c.hasRoomFor p then return
  if !unasked then
    modify fun c => c.setState .connected
    sendPeerExchange key
    for p in (← get).peers.values do
      if p.wantsIn then admit p.key
  if let some other := existing then
    if ((← get).peer? other).any fun q => q.handshaked && !q.confirmed then
      sendPeerExchange other
  let c ← get
  if c.connectedAt.isNone then
    let now ← Handler.now
    modify fun c => { c with connectedAt := some now, invitedBy := none }
    emitEvent (.joined c.chatId)

private def handlePeerInfo (key : PublicKey β .member) (data : β) : ChatE β σ Unit := do
  let c ← get
  let some p := c.peer? key | return
  if !c.hasRoomFor p then return
  let checked := checkPassword c data
  -- Confirmed peers can send a new nick before they get a new password.
  let some rest := checked <|> (if p.confirmed then some data else none) | do
    if c.canSendSettings p (← Handler.now) then sendSettings key else rejectPassword key
    return
  let hasPassword := WireBytes.size rest == passwordFieldSize + peerInfoSize
  if hasPassword && !p.confirmed then
    -- We don't know of any password, but the peer sent one.
    sendSettings key
    return
  let start := if hasPassword then passwordFieldSize else 0
  let some (info, _) := (Wire.codec (β := β) (α := PeerInfo)).getFrom rest start | return
  if info.nick.isEmpty then return
  let known := p.confirmed
  let oldNick := p.nick
  let oldStatus := p.status
  if checked.isSome && !WireBytes.isEmpty c.password then
    allowPassword key
  -- Send local peer info before reporting the join so a message sent from the
  -- join callback is not dropped by the peer.
  if !p.introduced then
    introduce key
  let now ← Handler.now
  let wasAlone := c.unconfirmedCount == c.peers.size
  modify fun c =>
    let c := c.modifyPeer key fun q =>
      { q with
        nick := info.nick, status := info.status, confirmed := true
        awaitedSince := if checked.isSome then none else q.awaitedSince }
    let timedOut := c.timedOut.filter (·.peer.key != key)
    let rejectedBy := if checked.isSome then none else c.rejectedBy
    { c.eraseIntroduced key with
      timedOut, rejectedBy
      aloneUntil := if wasAlone then now else c.aloneUntil
      kicked := c.kicked.filter (·.1 != key) }.updateRoles
  -- Confirming lifts the send cap from `unconfirmedUnacked` to `deliveryWindow`.
  if !known then
    let c ← get
    -- This member can have missed our kicks.
    for (target, _) in c.kicked.items do
      if c.isKicked target then
        modify ({ · with kickMissed := some now })
        updatePeer key fun q => { q with pending := q.pending.addKick target }
    flushPending key
    introduceToOthers key
  let id := (← get).chatId
  if known && info.nick != oldNick then
    emitEvent (.peerNick id key info.nick)
  if known && info.status != oldStatus then
    emitEvent (.peerStatus id key info.status)
  remember key
  if !known then
    emitEvent (.peerJoined id key)

private def handleSharedState (key : PublicKey β .member) (data : β) :
    ChatE β σ (DataOutcome σ) := do
  let c ← get
  let fail : DataOutcome σ := .ackThenRemove .syncError .empty true
  let some (sig, pos) := (Wire.codec (β := β) (α := Signature β)).getFrom data 0 | return fail
  let some raw := Fixed.slice? data pos sharedStateSize | return fail
  if !c.chatId.verify raw.data sig then return fail
  -- This is an answer, even if we can't use the settings.
  updatePeer key ({ · with newerSince := none })
  -- The founder can use a field value that we don't support.
  let some (ss, _) := SignedShared.codec.getFrom data 0 | return .ack
  let next := ss.state
  if next.version < c.effectiveStateVersion then
    sendSettings key
    return .ack
  if next.version == 0 || !next.valid || !next.founder.valid then
    return .ack
  let oldMax := c.sharedMaxPeers
  let oldPrivacy := c.privacy
  let oldPassword := c.password
  let oldLocked := c.topicLocked
  let oldVoice := c.voice
  let id := c.chatId
  -- A member can still have the settings that we had when the user entered a new password.
  let isOld := next.version == c.effectiveStateVersion && !c.isFounderKey key
  let joinPassword := c.joinPassword.filter fun password => isOld && password != next.password
  let now ← Handler.now
  modify fun c =>
    { c.setShared ss key now joinPassword with
      restored := c.restored || (c.isFounder && next.password != c.sharedPassword)
      moderation := { c.moderation with founder := some next.founder.signing } }
  if next.maxPeers != oldMax then
    emitEvent (.peerLimit id next.maxPeers)
  if next.privacy != oldPrivacy then
    emitEvent (.privacy id next.privacy)
    applyPrivacy
    -- While the group was open, everybody could come back after a kick. If it closed without us, we
    -- don't know who did.
    if next.privacy == .closed && c.wasAlone now then
      modify ({ · with kicked := .empty })
  let password := (← get).password
  if password != oldPassword then
    emitEvent (.password id password)
  if (next.topicLock == 0) != oldLocked then
    emitEvent (.topicLock id (next.topicLock == 0))
  if next.voice != oldVoice then
    emitEvent (.voice id next.voice)
  modify Chat.updateRoles
  if password != oldPassword then
    modify fun c => { c with lastSyncRequest := none, rejectedBy := none }
    for p in (← get).peers.values do
      if !p.handshaked then continue
      if p.confirmed then sendProof p.key
      else
        -- We didn't accept each other with different passwords. Start over.
        updatePeer p.key ({ · with introduced := false, peerInfoRequested := false })
        sendInviteRequest p.key
  return .ack

private def clearRolesRequested (key : PublicKey β .member) (onlyWithoutSanctions : Bool) :
    ChatE β σ Unit :=
  updatePeer key fun p =>
    if p.rolesRequested.isSome && (!onlyWithoutSanctions || !p.rolesExpectSanctions) then
      { p with rolesSynced := p.rolesRequested, rolesRequested := none
               rolesExpectSanctions := false }
    else p

private def handleModList (key : PublicKey β .member) (data : β) : ChatE β σ Unit := do
  clearRolesRequested key true
  let c ← get
  if c.isFounder then return
  let some (count, _) := (Codec.u16 (β := β)).getFrom data 0 | return
  if count.toNat > maxModerators then
    stateError
    return
  let some ss := c.shared | return
  let some moderators := (modListCodec (β := β)).decode data | do
    stateError
    return
  if Moderation.hasDuplicateKeys moderators then return
  if Moderation.hashOf moderators != ss.state.modListHash then return
  let changed := c.moderation.moderatorsHash != ss.state.modListHash
  modify fun c => ({ c with moderation := c.moderation.setModerators moderators }).updateRoles
  let c ← get
  if changed && c.state == .connected then
    emitEvent (.rolesChanged c.chatId)

private def handleSanctions (key : PublicKey β .member) (data : β) : ChatE β σ Bool := do
  let c ← get
  let fail : ChatE β σ Bool := do
    if c.moderation.hasCredentials then return true
    stateError
    return false
  let some (count, pos) := (Codec.u16 (β := β)).getFrom data 0 | return false
  if count.toNat > maxSanctions then return ← fail
  let some (list, _) := (SanctionList.exactCodec count.toNat).toEnd.getFrom data pos
    | return ← fail
  if !c.moderation.listValid list c.hasShared then return ← fail
  if !c.moderation.shouldReplace list.credentials then return true
  -- The signature of an empty list doesn't cover the version. Anyone could free all
  -- observers with an old one, or send us a version so high that we ignore all others. Only
  -- accept it from moderators.
  let byModerator := ((c.peer? key).bind (·.sig)).any c.moderation.canModerate
  if list.sanctions.isEmpty && !byModerator then
    updatePeer key
      ({ · with refusedCredentials := some list.credentials.version })
    return true
  modify fun c => ({ c with moderation := c.moderation.setSanctions list }).updateRoles
  let c ← get
  if c.state == .connected then
    emitEvent (.rolesChanged c.chatId)
  return true

private def topicValid (c : Chat β σ) (p : Peer β σ) (info : TopicInfo β) (now : Time) : Bool :=
  info.checksum == topicChecksum (β := β) info.topic && c.maySetTopic info.setter &&
    if c.topicLocked then info.version ≥ c.topicVersion || !c.topicAllowed
    else
      c.rankOf p.key p.sig != .observer
        && if info.version == c.topicLockValue then
            -- If several members change the topic at once, the founder decides.
            p.role == .founder || !c.topicAllowed
              || !(c.topicPrevious == info.checksum && c.topicSetAt.any (now < · + confirmedTimeout))
          else
            p.role == .founder
              && c.moderation.founder == some info.setter
              && c.topicLockValue < 0xffffffff
              && info.version == c.topicLockValue + 1

private def handleTopic (key : PublicKey β .member) (data : β) : ChatE β σ Unit := do
  let c ← get
  let some p := c.peer? key | return
  if !(p.confirmed || p.awaitingSync || c.state == .connecting) then return
  let some st := SignedTopic.codec.decode data | return
  -- If we took it again, we would refuse it once somebody signs it anew.
  if c.topic.any (·.signature == st.signature) then return
  if !st.info.setter.verify st.raw st.signature then return
  let now ← Handler.now
  if !topicValid c p st.info now then return
  let same := st.info.topic == c.topicBytes
  modify (·.takeTopic st now)
  let c ← get
  if !same && c.state == .connected then
    if c.isFounder then
      sendAllPending dataTopic (SignedTopic.codec.encode st) .topic
    let setterKey :=
      if st.info.setter == c.selfKey.signing then some c.selfKey.encryption
      else (c.peerBySig? st.info.setter).map (·.key)
    emitEvent (.topic c.chatId setterKey st.info.topic)

/-- Take the answer to our key rotation. We do this as soon as it arrives, even if a packet before it
is still missing. Older versions of c-toxcore use their new key at once, also for packets that they
send again. -/
def takeRotationAnswer (key : PublicKey β .member) (data : β) : ChatE β σ Unit := do
  let some ((flag, peerSession), _) := (keyRotationCodec (β := β)).getFrom data 0 | return
  if flag != 1 then return
  let now ← Handler.now
  let some p := (← get).peer? key | return
  let some session := p.rotating | return
  if p.keyRotationAttemptCooling now then return
  let some newShared := session.shared peerSession | do
    updatePeer key ({ · with lastKeyRotationAttempt := some now })
  let previousShared := p.shared.map fun k => (k, now + deliveryTimeout)
  updatePeer key ({ · with
    session, peerSession := some peerSession, shared := some newShared, previousShared
    rotating := none, lastKeyRotationAttempt := none })

private def handleKeyRotation (key : PublicKey β .member) (number : UInt64) (data : β) :
    ChatE β σ (DataOutcome σ) := do
  let some ((flag, peerSession), _) := (keyRotationCodec (β := β)).getFrom data 0 | return .ack
  if flag > 1 then return .ack
  let now ← Handler.now
  let some p := (← get).peer? key | return .ack
  if flag == 1 then
    takeRotationAnswer key data
    return .ack
  -- Only the XOR-closer peer initiates key rotation.
  if !p.canAcceptKeyRotation now then return .ack
  let some oldShared := p.shared | return .ack
  let session ← Handler.randSecret .session
  let some newShared := session.shared peerSession | do
    updatePeer key ({ · with lastKeyRotationAttempt := some now })
    return .ack
  let payload := (keyRotationCodec (β := β)).encode (1, session.publicKey)
  let some (delivery', parts) := p.delivery.send now dataKeyRotation payload (some oldShared) p.sendCap
    | return .ack
  -- Acknowledge the request under the old key before sending the response so
  -- peers without a previous-key grace window accept both in order.
  sendAck key number false (some oldShared)
  updatePeer key ({ · with delivery := delivery' })
  sendParts key parts
  updatePeer key ({ · with
    session, peerSession := some peerSession, nextShared := some newShared
    lastKeyRotation := now, lastKeyRotationAttempt := none })
  return .alreadyAcked

private def handleRelays (key : PublicKey β .member) (data : β) : ChatE β σ Unit := do
  let some p := (← get).peer? key | return
  if !p.confirmed then return
  let some relays := (relaysCodec (β := β)).decode data | return
  for relay in relays.items do
    if relay.transport == .tcp then
      addRelay key relay true

private def handleSetModerator (sender : PublicKey β .member) (data : β) : ChatE β σ Unit := do
  let c ← get
  let some p := c.peer? sender | return
  if p.role != .founder then return
  let some (add, pos) := (Codec.u8 (β := β)).getFrom data 0 | return
  let some (sig, _) := (Wire.codec (β := β) (α := SignPublicKey β .member)).getFrom data pos
    | return
  let target? :=
    if sig == c.selfKey.signing then some (c.selfKey.encryption, c.role)
    else (c.peerBySig? sig).map fun q => (q.key, q.role)
  let some (target, role) := target? | return
  let mod? :=
    if add != 0 then (if role == .user then c.moderation.addModerator sig else none)
    else if role == .moderator then c.moderation.removeModerator sig else none
  let some moderation := mod? | return
  modify fun c => ({ c with moderation }).updateRoles
  emitEvent (.moderation c.chatId sender target (if add != 0 then .moderator else .user))

private def handleSetObserver (sender : PublicKey β .member) (data : β) : ChatE β σ Unit := do
  let c ← get
  let some p := c.peer? sender | return
  if !p.role.atLeast .moderator then return
  let some (add, pos) := (Codec.u8 (β := β)).getFrom data 0 | return
  let some (key, pos) := (Wire.codec (β := β) (α := MemberKey β)).getFrom data pos | return
  if key.encryption == sender then return
  let target? :=
    if key.encryption == c.selfKey.encryption then some (c.selfKey.encryption, c.role)
    else (c.peer? key.encryption).map fun q => (q.key, q.role)
  if target?.any (fun (_, role) => role != (if add != 0 then Role.user else .observer)) then return
  let synced := c.hasShared
  let mod? :=
    if add != 0 then do
      let ((sanction, creds), _) ←
        (Wire.codec (β := β) (α := Sanction β × Credentials β)).getFrom data pos
      guard (sanction.target == key.encryption && c.moderation.shouldReplace creds)
      c.moderation.addSanction sanction creds synced
    else do
      let (creds, _) ← (Wire.codec (β := β) (α := Credentials β)).getFrom data pos
      guard (c.moderation.shouldReplace creds)
      c.moderation.removeObserver key.encryption creds synced
  let some moderation := mod? | return
  modify fun c => ({ c with moderation }).updateRoles
  if let some (target, _) := target? then
    emitEvent (.moderation c.chatId sender target (if add != 0 then .observer else .user))

private def handleKick (sender : PublicKey β .member) (data : β) :
    ChatE β σ (DataOutcome σ) := do
  let c ← get
  let some p := c.peer? sender | return .ack
  let rank := c.rankOf sender p.sig
  if !rank.atLeast .moderator then return .ack
  let some (targetKey, _) := (Wire.codec (β := β) (α := PublicKey β .member)).getFrom data 0
    | return .ack
  if targetKey == c.selfKey.encryption then
    -- We can have missed that somebody took our role before the kick.
    if c.role.atLeast rank then return .ack
    return .ackThenSelfKick
  let some target := c.peer? targetKey | do
    let isNonUser :=
      c.shared.any (·.state.founder.encryption == targetKey)
        || c.moderation.moderators.any (·.boxKey == some targetKey)
        || c.moderation.isObserver targetKey
    if !isNonUser then
      modify (·.forgetKicked targetKey)
    return .ack
  -- We only set the role of a peer when it's confirmed.
  if c.rankOf targetKey target.sig != .user then return .ack
  emitEvent (.moderation c.chatId sender target.key .kick)
  modify (·.forgetKicked targetKey)
  removePeerEmit targetKey .kicked
  return .ack

/-- Acknowledge a packet after handling it. -/
private def acked (action : ChatE β σ Unit) : ChatE β σ (DataOutcome σ) := do
  action
  return .ack

private def handleBroadcast (sender : PublicKey β .member) (data : β) :
    ChatE β σ (DataOutcome σ) := do
  let c ← get
  let some p := c.peer? sender | return .ack
  let some (castType, _) := (Codec.u8 (β := β)).getFrom data 0 | return .ack
  -- Nobody sends us a kick again. We accept it even if the sender isn't confirmed yet.
  if !p.confirmed && castType != castKick then return .ack
  let body := WireBytes.slice data 1 (WireBytes.size data)
  let bodyLen := WireBytes.size body
  let muted := p.ignored || p.role == .observer
  let id := c.chatId
  if castType == castStatus then
    let some status := (WireBytes.byteAt? body 0).bind Status.ofUInt8? | return .ack
    updatePeer sender ({ · with status })
    acked (emitEvent (.peerStatus id sender status))
  else if castType == castNick then
    let some nick := (WireBytes.toBytes? body).filter fun nick => !nick.isEmpty && nick.size ≤ maxNick
      | return .ackThenRemove .syncError
    updatePeer sender ({ · with nick })
    acked (emitEvent (.peerNick id sender nick))
  else if castType == castMessage || castType == castAction then
    let some (msgId, pos) := (Codec.u32 (β := β)).getFrom body 0 | return .ack
    if bodyLen ≤ pos || bodyLen > maxMessage + 4 || muted || !c.voice.allows p.role then
      return .ack
    let text := WireBytes.slice body pos bodyLen
    acked (emitEvent (.message id sender (castType == castAction) text msgId))
  else if castType == castPrivate then
    let some ((kind, msgId), pos) := (Codec.u8 (β := β) ×ᶜ Codec.u32).getFrom body 0 | return .ack
    if bodyLen ≤ pos || bodyLen > maxMessage + 5 || muted || kind > 1 then return .ack
    let text := WireBytes.slice body pos bodyLen
    acked (emitEvent (.privateMessage id sender (kind == 1) text msgId))
  else if castType == castExit then
    let message := WireBytes.toBytes? (WireBytes.slice body 0 (min bodyLen maxPartMessage))
    return .ackThenRemove .quit (message.getD .empty)
  else if castType == castKick then handleKick sender body
  else if castType == castSetModerator then acked (handleSetModerator sender body)
  else if castType == castSetObserver then acked (handleSetObserver sender body)
  else return .ack

def handleCustom (sender : PublicKey β .member) (isPrivate reliable : Bool) (data : β) :
    ChatE β σ Unit := do
  let c ← get
  let some p := c.peer? sender | return
  let len := WireBytes.size data
  if !p.confirmed || p.ignored || len == 0 || len > maxCustom then return
  if isPrivate then
    emitEvent (.customPrivate c.chatId sender reliable data)
  else
    emitEvent (.custom c.chatId sender reliable data)

/-- True when delivering `kind` may emit a client event and must wait when
`clientWindow == 0`. Control packets stay unblocked. -/
def mayEmitEvent (c : Chat β σ) (type : UInt8) : Bool :=
  if type == dataHandshakeAck || type == dataKeyRotation || type == dataPeerInfoRequest
      || type == dataInviteRequest || type == dataInviteResponse || type == dataSyncRequest
      || type == dataRelays then false
  else if type == dataSyncResponse then c.connectedAt.isNone
  else if type == dataTopic || type == dataModList || type == dataSanctions then
    c.state == .connected
  else true

/-- True when a key-rotation request must be held because the send window cannot
fit the 33-byte response. -/
def keyRotationBlocked (p : Peer β σ) (nextDelivery : Delivery β σ) (data : β) (now : Time) : Bool :=
  match (keyRotationCodec (β := β)).getFrom data 0 with
  | some ((0, _), _) =>
    p.canAcceptKeyRotation now && !nextDelivery.hasRoomFor 1 p.sendCap
  | _ => false

private def handleInviteResponse (key : PublicKey β .member) : ChatE β σ Unit := do
  let sent ← sendSyncRequest key (syncPeers ||| syncTopic ||| syncState)
  if !sent && (← get).state == .connected then
    sendPeerExchange key

def handleData (key : PublicKey β .member) (number : UInt64) (type : UInt8) (data : β) :
    ChatE β σ (DataOutcome σ) := do
  let c ← get
  let some p := c.peer? key | return .dropNoAck
  if type == dataHandshakeAck then
    updatePeer key ({ · with handshaked := true, pendingResponse := false, kicked := false })
    acked (unless c.isKicked key do sendInviteRequest key)
  else if !p.handshaked then return .dropNoAck
  else if p.kicked then return .ack
  else if c.isKicked key then
    -- It missed the kick. c-toxcore only listens to members that introduced themselves.
    let hasInfo := type == dataInviteRequest || type == dataPeerInfoResponse
    if hasInfo && (checkPassword c data).isSome then
      updatePeer key ({ · with informed := true })
      introduce key
    discard <| sendKick key key
    sendReject key .failed
    return .ackThenRemove .disconnected
  else if type == dataBroadcast then handleBroadcast key data
  else if type == dataPeerInfoRequest then
    if c.hasRoomFor p then acked (introduce key) else return .ack
  else if type == dataPeerInfoResponse then acked (handlePeerInfo key data)
  else if type == dataSyncRequest then acked (handleSyncRequest key data)
  else if type == dataSyncResponse then acked (handleSyncResponse key data)
  else if type == dataInviteRequest then handleInviteRequest key data
  else if type == dataInviteResponse then acked (handleInviteResponse key)
  else if type == dataTopic then acked (handleTopic key data)
  else if type == dataSharedState then handleSharedState key data
  else if type == dataModList then acked (handleModList key data)
  else if type == dataSanctions then
    if ← handleSanctions key data then clearRolesRequested key false
    return .ack
  else if type == dataRelays then acked (handleRelays key data)
  else if type == dataKeyRotation then handleKeyRotation key number data
  else if type == dataCustom then acked (handleCustom key false true data)
  else if type == dataCustomPrivate then acked (handleCustom key true true data)
  else return .dropNoAck

end Handlers

end Chat

end Tox.Group
