import Tox.Group.Send

/-!
Construction, restoration, and quiet user-initiated operations on a single
`Chat`. Multi-step state and moderation updates validate and sign every record
before mutating state or sending packets, preventing partial-send rollback.
-/

namespace Tox.Group

open Crypto Framework Net Wire

/-- Convert a `Messaging.SendError` to the matching `GroupError`. -/
def mapContactSendError : Messaging.SendError → GroupError
  | .unknownContact | .offline => .contactNotOnline
  | .full => .full
  | _ => .sendFailed

namespace Chat

section Actions

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Build a `Chat` from a saved record without opening its overlay endpoint yet. -/
def fromSaved (cfg : Config) (g : SavedGroup β) (nonceKey : AuthKey σ) (now : Time)
    (selfAddr : Option SocketAddr) (hasOnlineContact : Bool) : Chat β σ :=
  let isOpen := g.shared.privacy == .open_
  let password := g.shared.password
  let shared :=
    if g.shared.version == 0 then none
    else some (SignedShared.ofCanonical g.shared g.sharedSignature)
  let topic :=
    if g.topic.version > 0 || !g.topic.topic.isEmpty then
      some (SignedTopic.ofCanonical g.topic g.topicSignature)
    else none
  let kicked := g.memory.kicked
  -- hs-toxcore can have changed the group since we wrote `memory.members`. It keeps the old list.
  let members := g.memory.members.items.filter (!kicked.contains ·)
  let members := g.savedPeers.foldl (init := members) fun members s =>
    if g.memory.accepted.contains s.key || members.contains s.key then members
    else members.push s.key
  let observers := SanctionList.packetCodec.decode g.memory.observers
  let moderation : Moderation β :=
    { founder := shared.map (·.state.founder.signing)
      sanctions := observers.elim .empty (·.sanctions)
      credentials := observers.map (·.credentials) }
  let moderation := moderation.setModerators g.moderators
  let chat : Chat β σ :=
    { cfg
      chatKey := g.chatKey
      chatSign := g.chatSign
      selfKey := g.selfKey
      selfSign := g.selfSign
      selfBox := g.selfBox
      nonceKey
      selfAddr, hasOnlineContact
      nick := g.nick.extract 0 maxNick
      status := g.status
      role := g.role
      state := if g.disconnected then .disconnected else .connecting
      join := if isOpen then joinPublic else joinPrivate
      joinPassword :=
        let password := if shared.isSome then g.memory.password else password
        if WireBytes.isEmpty password then none else some password
      shared, moderation, topic
      saved := g.savedPeers.map fun s => { s with informed := !g.memory.uninformed.contains s.key }
      invited := g.memory.invited
      introduced := g.memory.accepted.map fun key => ({ key }, none)
      members := if isOpen then .empty else .truncate members
      kicked := kicked.map (·, .ofMicros 0)
      nextLoadPeers := Interval.at now
      invitedBy := g.memory.invitedBy
      signatures := g.memory.signatures
      aloneUntil := now
      searching := !g.disconnected && isOpen }
  chat.syncUnsettled now

/-- Create a new group as founder, generating and signing initial state. Drops
freshly generated keys if signing fails. -/
def found (cfg : Config) (privacy : Privacy) (name nick : ByteArray)
    (selfAddr : Option SocketAddr) (hasOnlineContact : Bool) :
    Handler β σ (Below β) Empty st (Except GroupError (Chat β σ)) := do
  if name.isEmpty then return .error .empty
  if name.size > maxName then return .error .tooLong
  if nick.isEmpty || nick.size > maxNick then return .error .badNick
  let now ← Handler.now
  let (chatSign, chatSig, chatEnc) ← Handler.keyNewGroup
  let (selfSign, selfBox, selfSig, selfEnc) ← Handler.keyNewMember
  let abort : Handler β σ (Below β) Empty st (Except GroupError (Chat β σ)) := do
    Handler.keyDropGroup chatSign
    Handler.keyDropMember selfSign selfBox
    return .error .keyError
  let selfKey : MemberKey β := ⟨selfEnc, selfSig⟩
  let chatKey : ChatKey β := ⟨chatEnc, chatSig⟩
  let sharedState : SharedState β :=
    { version := 1, founder := selfKey, maxPeers := defaultMaxPeers, name, privacy
      password := WireBytes.empty, modListHash := Hash32.zero, topicLock := 0, voice := .all }
  let sharedRaw := Wire.encode sharedState
  let some sharedSig ← Handler.keySign chatSign sharedRaw | return ← abort
  let initMod : Moderation β := { founder := some selfSig }
  let some moderation ← initMod.sign selfSig (Handler.keySign selfSign) | return ← abort
  let topicInfo : TopicInfo β := { version := 1, checksum := 0, topic := .empty, setter := selfSig }
  let topicRaw := Wire.encode topicInfo
  let some topicSig ← Handler.keySign selfSign topicRaw | return ← abort
  let nonceKey ← Handler.randAuth
  let chat : Chat β σ :=
    { cfg, chatKey, chatSign := some chatSign, selfKey, selfSign, selfBox, nonceKey
      selfAddr, hasOnlineContact, nick
      role := .founder, state := .connected
      shared := some ⟨sharedState, sharedSig, sharedRaw⟩
      moderation
      topic := some ⟨topicInfo, topicSig, topicRaw⟩
      topicSetAt := some now
      connectedAt := some now
      nextLoadPeers := Interval.periodic now loadPeersInterval loadPeersSlack
      aloneUntil := now
      searching := privacy == .open_ }
  return .ok chat

/-- Build a connecting `Chat` from an existing member key handle and chat key. -/
def makeJoining (cfg : Config) (chatKey : ChatKey β) (selfKey : MemberKey β)
    (selfSign : SignHandle .member) (selfBox : BoxHandle .member) (nonceKey : AuthKey σ)
    (nick : ByteArray) (password : β) (invitedBy : Option (PublicKey β .identity)) (now : Time)
    (selfAddr : Option SocketAddr) (hasOnlineContact : Bool) : Chat β σ :=
  let chat : Chat β σ :=
    { cfg, chatKey, selfKey, selfSign, selfBox, nonceKey, selfAddr, hasOnlineContact, nick
      state := .connecting
      join := if invitedBy.isSome then joinPrivate else joinPublic
      invitedBy
      joinPassword := if WireBytes.isEmpty password then none else some password
      nextLoadPeers := Interval.at now
      aloneUntil := now
      searching := invitedBy.isNone }
  chat.syncUnsettled now

/-- Invite an online contact to this group. -/
def invite (contact : PublicKey β .identity) : ChatQ β σ (Except GroupError Unit) := do
  let c ← get
  if c.state == .disconnected then return .error .disconnected
  let some ss := c.shared | return .error .notConnected
  let pkt := ContactPacket.invite ⟨c.chatId, c.selfKey.encryption⟩ ss.state.name
  if let .error err ←
      Handler.ask (Messaging.InternalOp.sendContactPacket contact .group (Wire.encode pkt)) then
    return .error (mapContactSendError err)
  modify fun c =>
    let others := c.invited.filter (· != contact)
    { c with invited := (others.pushEvictOldest contact).1 }
  return .ok ()

private def checkSend (c : Chat β σ) (data : β) (maxLen : Nat) : Option GroupError :=
  let len := WireBytes.size data
  if len == 0 then some .empty
  else if len > maxLen then some .tooLong
  else if c.state == .disconnected then some .disconnected
  -- Members can be confirmed before the first sync response arrives.
  else if c.state != .connected && (c.state != .connecting || c.confirmed.isEmpty) then
    some .notConnected
  else none

private def confirmedPeer? (c : Chat β σ) (member : PublicKey β .member) : Option (Peer β σ) :=
  (c.peer? member).filter (·.confirmed)

/-- Send a message to all confirmed members, reporting any peers skipped because
their send window was full. -/
def sendMessage (action : Bool) (text : β) : ChatQ β σ (Except GroupError (SendResult β)) := do
  let c ← get
  if let some err := checkSend c text maxMessage then return .error err
  if !c.canSpeak then return .error .muted
  let id := (← Handler.randU64).toUInt32
  let body := (Codec.u32 (β := β)).encode id ++ text
  let (total, skipped) ← broadcast (if action then castAction else castMessage) body
  if total > 0 && skipped.size == total then return .error .full
  return .ok { id, skipped }

/-- Send a private message to one confirmed member. -/
def sendPrivate (member : PublicKey β .member) (action : Bool) (text : β) :
    ChatQ β σ (Except GroupError UInt32) := do
  let c ← get
  if let some err := checkSend c text maxPrivateMessage then return .error err
  if c.role == .observer then return .error .muted
  if (confirmedPeer? c member).isNone then return .error .unknownMember
  let id := (← Handler.randU64).toUInt32
  let head := WireBytes.push WireBytes.empty (if action then 1 else 0)
  let body := (Codec.u32 (β := β)).put id head ++ text
  let ok ← sendReliable member dataBroadcast (broadcastPayload castPrivate body)
  if ok then return .ok id else return .error .full

/-- Send a custom packet to all confirmed members. -/
def sendCustom (reliable : Bool) (data : β) :
    ChatQ β σ (Except GroupError (Array (PublicKey β .member))) := do
  let c ← get
  if let some err := checkSend c data maxCustom then return .error err
  let (total, skipped) ← sendAll dataCustom data reliable
  if total > 0 && skipped.size == total then return .error .full
  return .ok skipped

/-- Send a private custom packet to one confirmed member. -/
def sendCustomPrivate (member : PublicKey β .member) (reliable : Bool) (data : β) :
    ChatQ β σ (Except GroupError Unit) := do
  let c ← get
  if let some err := checkSend c data maxCustom then return .error err
  if (confirmedPeer? c member).isNone then return .error .unknownMember
  let ok ←
    if reliable then sendReliable member dataCustomPrivate data
    else sendUnreliable member dataCustomPrivate data
  if ok then return .ok () else return .error .full

/-- Send our new nick or status to all members. Unconfirmed members with our old info get
it later. Pings don't tell us about a missed change. -/
private def broadcastInfo (castType : UInt8) (data : β) (kind : PendingSendKind) :
    ChatQ β σ Unit := do
  let c ← get
  let waiting := c.peers.foldl (init := #[]) fun out key p =>
    if p.introduced && !p.confirmed then out.push key else out
  for key in waiting do
    setPending key kind true
  sendAllPending dataBroadcast (broadcastPayload castType data) kind

def setNick (nick : ByteArray) : ChatQ β σ (Except GroupError Unit) := do
  if nick.isEmpty || nick.size > maxNick then return .error .badNick
  modify fun c => { c with nick }
  broadcastInfo castNick (WireBytes.ofBytes nick) .nick
  return .ok ()

def setStatus (status : Status) : ChatQ β σ (Except GroupError Unit) := do
  modify fun c => { c with status }
  broadcastInfo castStatus (WireBytes.push WireBytes.empty status.toUInt8) .status
  return .ok ()

def setIgnored (member : PublicKey β .member) (ignored : Bool) :
    ChatQ β σ (Except GroupError Unit) := do
  if (confirmedPeer? (← get) member).isNone then return .error .unknownMember
  updatePeer member ({ · with ignored })
  return .ok ()

/-! ### Staged signing helpers (no state mutation or sends until complete) -/

/-- One signed update queued for broadcast after validation succeeds. -/
private structure Staged (β : Type) where
  type : UInt8
  payload : β
  pending : PendingSendKind
  fullState : Bool := true

/-- A change that can fail. It returns the new chat and the packets for the others. -/
private abbrev Change (β σ : Type) [WireBytes β] :=
  ExceptT GroupError (ChatQ β σ) (Chat β σ × Array (Staged β))

/-- Store the new chat and send the packets if the whole change worked. -/
private def apply (change : Change β σ) : ChatQ β σ (Except GroupError Unit) := do
  match ← change.run with
  | .error err => return .error err
  | .ok (c, pkts) =>
    set c.updateRoles
    for pkt in pkts do
      sendAllPending pkt.type pkt.payload pkt.pending pkt.fullState
    return .ok ()

private def sign {r : SignRole} (key : SignHandle r) (raw : β) :
    ExceptT GroupError (ChatQ β σ) (Signature β) := do
  let some signature ← (Handler.keySign key raw : ChatQ β σ _) | throw .keyError
  return signature

/-- Take ourselves off the list of observers. The founder is never one. -/
private def freeFounder (c : Chat β σ) : Change β σ := do
  if !c.isFounder || !c.moderation.isObserver c.selfKey.encryption then return (c, #[])
  let some moderation ← (c.moderation.freeObserver c.selfKey.signing (Handler.keySign c.selfSign)
      c.selfKey.encryption : ChatQ β σ _)
    | throw .keyError
  let c := { c with moderation }
  return (c, (sanctionsPacket? c).toArray.map fun pkt => ⟨dataSanctions, pkt, .sanctions, true⟩)

private def changeTopic (c : Chat β σ) (topic : ByteArray) (now : Time)
    (increment : Bool := c.topicLocked) : Change β σ := do
  if c.topicVersion == 0xffffffff then throw .full
  let (c, freed) ← freeFounder c
  let info : TopicInfo β :=
    -- Other members only accept the lock version while the lock is off.
    { version := if increment then c.topicVersion + 1 else c.topicLockValue
      checksum := topicChecksum (β := β) topic
      topic, setter := c.selfKey.signing }
  let raw := Wire.encode info
  let signed : SignedTopic β := ⟨info, ← sign c.selfSign raw, raw⟩
  return (c.takeTopic signed now,
    freed.push ⟨dataTopic, SignedTopic.codec.encode signed, .topic, true⟩)

/-- Sign the topic ourselves if its setter is about to lose the right to set it. -/
private def adoptTopic (c : Chat β σ) (setter : SignPublicKey β .member) (now : Time) :
    Change β σ :=
  if c.topic.any (·.info.setter == setter) then changeTopic c c.topicBytes now
  else return (c, #[])

private def changeSettings (c : Chat β σ) (now : Time) (f : SharedState β → SharedState β) :
    Change β σ := do
  if !c.isFounder then throw .permissions
  if c.state == .disconnected then throw .disconnected
  let some cur := c.shared | throw .notConnected
  let some chatSign := c.chatSign | throw .keyError
  let next := f cur.state
  if !next.valid || !next.founder.valid then throw .invalidArg
  if next == cur.state then return (c, #[])
  -- We only tell a new password to members that we see. The others may not have found us yet.
  if next.password != cur.state.password && c.missesMember then
    let reach ← (Handler.ask (Overlay.NetOp.dhtReach (β := β)) : ChatQ β σ _)
    let isOnline := reach.connected || !c.endpointRelays.isEmpty
    -- If we lost all members, we can be the one that is cut off. The ones that we can't tell would
    -- all need the new password.
    let isCutOff := c.unconfirmedCount == c.peers.size && c.timedOut.any fun t =>
      now < t.lastSeen + reconnectStale && !c.canTellLost t.peer.key now
    if !isOnline || isCutOff || now < c.aloneUntil + confirmedTimeout then throw .notConnected
  if cur.state.version == 0xffffffff then throw .full
  -- Re-sign the topic with a new version before re-enabling the lock.
  let relocks := next.topicLock == 0 && cur.state.topicLock != 0
  let unlocks := next.topicLock != 0 && cur.state.topicLock == 0
  let (c, pkts) ←
    if relocks then changeTopic c c.topicBytes now true
    else if unlocks then freeFounder c
    else pure (c, #[])
  let state := { next with version := cur.state.version + 1 }
  let raw := Wire.encode state
  let signed : SignedShared β := ⟨state, ← sign chatSign raw, raw⟩
  return ({ c.setShared signed none now none with
      restored := c.restored && next.password == cur.state.password },
    pkts.push ⟨dataSharedState, SignedShared.codec.encode signed, .sharedState, true⟩)

def setTopic (topic : ByteArray) : ChatQ β σ (Except GroupError Unit) := do
  let c ← get
  if topic.size > maxTopic then return .error .tooLong
  if c.state == .disconnected then return .error .disconnected
  if c.role == .observer || (c.topicLocked && !c.role.atLeast .moderator) then
    return .error .permissions
  apply (changeTopic c topic (← Handler.now))

/-- Sign settings with our current moderators, and tell the others that one was added or
removed. If more than that changed, they need the list. -/
private def announceModerator (c : Chat β σ) (sig : SignPublicKey β .member) (add sendList : Bool)
    (now : Time) : Change β σ := do
  let (c, pkts) ← changeSettings c now ({ · with modListHash := c.moderation.moderatorsHash })
  let list := if sendList then #[⟨dataModList, modListPacket c, .modList, true⟩] else #[]
  let body := Wire.codec.put sig (WireBytes.push WireBytes.empty (if add then 1 else 0))
  let update := ⟨dataBroadcast, broadcastPayload castSetModerator body, .modList, false⟩
  return (c, (pkts ++ list).push update)

private def addModerator (c : Chat β σ) (sig : SignPublicKey β .member) (now : Time) :
    Change β σ := do
  -- Make room by dropping a moderator who isn't here.
  let gone? := c.moderation.moderators.find? fun k => (c.peerBySig? k).isNone
  let full := c.moderation.moderators.isFull && !c.moderation.moderators.contains sig
  let some moderation :=
      if full then gone?.bind c.moderation.removeModerator else some c.moderation | throw .full
  let some moderation := moderation.addModerator sig | throw .full
  announceModerator { c with moderation } sig true full now

private def removeModerator (c : Chat β σ) (sig : SignPublicKey β .member) (now : Time) :
    Change β σ := do
  let some moderation := c.moderation.removeModerator sig | throw .invalidArg
  let c := { c with moderatedAt := some now }
  let some (moderation, changed) ←
      (moderation.adopt c.selfKey.signing (Handler.keySign c.selfSign) sig : ChatQ β σ _)
    | throw .keyError
  let c := { c with moderation }
  let sanctions := (if changed then sanctionsPacket? c else none).toArray.map fun pkt =>
    ⟨dataSanctions, pkt, .sanctions, true⟩
  let (c, topic) ← adoptTopic c sig now
  let (c, pkts) ← announceModerator c sig false false now
  return (c, sanctions ++ topic ++ pkts)

private def observerPacket (add : Bool) (key : MemberKey β) (tail : β) : Staged β :=
  let head := Wire.codec.put key (WireBytes.push WireBytes.empty (if add then 1 else 0))
  ⟨dataBroadcast, broadcastPayload castSetObserver (head ++ tail), .sanctions, false⟩

private def removeObserver (c : Chat β σ) (key : MemberKey β) : Change β σ := do
  let some moderation ← (c.moderation.freeObserver c.selfKey.signing (Handler.keySign c.selfSign)
      key.encryption : ChatQ β σ _)
    | throw .keyError
  let some creds := moderation.credentials | throw .keyError
  return ({ c with moderation }, #[observerPacket false key (Wire.encode creds)])

private def addObserver (c : Chat β σ) (key : MemberKey β) (now : Time) : Change β σ := do
  -- Make room by freeing an observer who isn't here.
  let full := c.moderation.sanctions.isFull && !c.moderation.isObserver key.encryption
  let (c, freed) ←
    if !full then pure (c, #[])
    else do
      let some gone := c.moderation.sanctions.find? fun s =>
          s.target != c.selfKey.encryption && !(c.peer? s.target).any (·.confirmed)
        | throw .full
      removeObserver c ⟨gone.target, gone.setter⟩
  let (c, topic) ← adoptTopic c key.signing now
  let some (moderation, sanction) ← (c.moderation.makeObserver c.selfKey.signing
      (Handler.keySign c.selfSign) key.encryption : ChatQ β σ _)
    | throw .keyError
  let some creds := moderation.credentials | throw .keyError
  let pkt := observerPacket true key (Wire.encode (sanction, creds))
  return ({ c with moderation }, (freed ++ topic).push pkt)

private def changeRole (c : Chat β σ) (p : Peer β σ) (role : Role) (now : Time) :
    Change β σ := do
  -- After a restart, we only know the observers once we are connected. If we sign a new
  -- list before that, the others keep their old one.
  if c.state == .disconnected then throw .disconnected
  if c.state != .connected then throw .notConnected
  let some sig := p.sig | throw .unknownMember
  if !p.confirmed then throw .unknownMember
  if !c.role.atLeast .moderator then throw .permissions
  if role == .founder || p.role == .founder then throw .permissions
  if !c.isFounder && (role == .moderator || p.role == .moderator) then throw .permissions
  if p.role == role then throw .noChange
  let (c, taken) ← match p.role with
    | .moderator => removeModerator c sig now
    | .observer => removeObserver c ⟨p.key, sig⟩
    | _ => pure (c, #[])
  let (c, given) ← match role with
    | .moderator => addModerator c sig now
    | .observer => addObserver c ⟨p.key, sig⟩ now
    | _ => pure (c, #[])
  return (c, taken ++ given)

def setRole (member : PublicKey β .member) (role : Role) : ChatQ β σ (Except GroupError Unit) := do
  let c ← get
  let some p := c.peer? member | return .error .unknownMember
  apply (changeRole c p role (← Handler.now))

def kick (member : PublicKey β .member) :
    ChatQ β σ (Except GroupError (Option (ExitedPeer β))) := do
  let c ← get
  let some p := confirmedPeer? c member | return .error .unknownMember
  if !c.role.atLeast .moderator || p.role == .founder
      || (!c.isFounder && p.role == .moderator) then
    return .error .permissions
  if c.state == .disconnected then return .error .disconnected
  if p.role != .user then
    if let .error err ← apply (changeRole c p .user (← Handler.now)) then return .error err
  let targets := (← get).confirmed.map (·.key)
  for key in targets do
    -- Defer behind pending role updates because peers ignore kicks of non-users.
    let defer := key != member && ((← get).peer? key).any fun q =>
      q.pending.get .modList || q.pending.get .sanctions
    let ok ← if defer then pure false else sendKick key member
    if !ok then
      updatePeer key fun q => { q with pending := q.pending.addKick member }
  -- The member can be cut off right now. We keep the connection until it has heard of this.
  let now ← Handler.now
  -- If it comes back into an open group, it has to send the password first.
  modify fun c => ((c.forgetKicked member).setKicked member now).modifyPeer member fun q =>
    { q with
      confirmed := false, kicked := true, informed := false, goFirst := false
      lastReceived := now
      pending := { kicks := q.pending.kicks } }
  return .ok (some ⟨member, .kicked, p.nick, .empty⟩)

private def updateShared (f : SharedState β → SharedState β) :
    ChatQ β σ (Except GroupError Unit) := do
  let old ← get
  let res ← apply (changeSettings old (← Handler.now) f)
  if (← get).privacy != old.privacy then applyPrivacy
  return res

def setPeerLimit (limit : UInt16) : ChatQ β σ (Except GroupError Unit) :=
  if limit == 0 then return .error .invalidArg else updateShared ({ · with maxPeers := limit })

def setPrivacy (privacy : Privacy) : ChatQ β σ (Except GroupError Bool) := do
  let changed := (← get).privacy != privacy
  return (← updateShared ({ · with privacy })).map fun _ => changed

def setPassword (password : β) : ChatQ β σ (Except GroupError Unit) :=
  if WireBytes.size password > maxPassword then return .error .badPassword
  else updateShared ({ · with password })

def setVoice (voice : Voice) : ChatQ β σ (Except GroupError Unit) :=
  updateShared ({ · with voice })

def setTopicLock (locked : Bool) : ChatQ β σ (Except GroupError Unit) := do
  let version := (← get).topicVersion
  let topicLock := if locked then 0 else max 1 version
  updateShared ({ · with topicLock })

/-- Disconnect temporarily while keeping keys and saved state. -/
def disconnect : ChatQ β σ (Array (ExitedPeer β)) := do
  let pending := (← get).pendingExited.items
  if (← get).active then
    let _ ← broadcast castExit WireBytes.empty
  let exited ← teardownDisconnected .selfDisconnected
  return pending ++ exited

/-- Reconnect to an existing group (opening an endpoint if disconnected). Does not
mutate the signed `shared.password`. Passing `none` for `password` clears any
earlier `joinPassword`. -/
def rejoin (nick : Option ByteArray) (password : Option β) :
    ChatQ β σ (Array (ExitedPeer β)) := do
  let now ← Handler.now
  let pending := (← get).pendingExited.items
  if (← get).active then
    let _ ← broadcast castExit WireBytes.empty
  let exited ← removeAllQuiet .selfDisconnected
  openEndpoint
  modify fun c =>
    let next : Chat β σ :=
      { (c.setState .connecting).resetConnection with
        nick := (nick.map (·.extract 0 maxNick)).getD c.nick
        -- The founder has set the password in our settings.
        joinPassword := (password.map (WireBytes.slice · 0 maxPassword)).filter
          fun p => !c.hasShared || (!c.isFounder && p != c.sharedPassword)
        connectedAt := none
        aloneUntil := now
        rejectedBy := none
        lastSyncRequest := none
        unsettledSince := none
        nextUnsettledReport := none
        nextLoadPeers := Interval.at now }
    next.syncUnsettled now
  -- An invite doesn't tell us if the group is open. We must not announce a closed group.
  let c ← get
  setSearching (if c.hasShared then c.isOpen else c.join == joinPublic)
  return pending ++ exited

/-- Leave permanently. Marks `deleted := true` immediately when no peer needs
to acknowledge the exit message; otherwise enters `.leaving`. -/
def leave (partMessage : ByteArray) : ChatQ β σ (LeaveResult β) := do
  stopSearch
  let now ← Handler.now
  let c ← get
  if c.active then
    let _ ← broadcast castExit (WireBytes.ofBytes (partMessage.extract 0 maxPartMessage))
  let mut exited := c.pendingExited.items
  for p in (← get).peers.values do
    if !c.active || !p.confirmed || p.delivery.allAcknowledged then
      if let some ex ← removePeerQuiet p.key .selfDisconnected then
        exited := exited.push ex
  let removed := (← get).peers.isEmpty
  modify fun c =>
    let c := c.resetConnection
    if removed then { c with deleted := true }
    else { c.setState .leaving with exitAt := some now }
  return { removed, exited }

/-- Best-effort shutdown notice. We send an empty exit packet to confirmed
members and to peers we already introduced ourselves to. This leaves `state`,
the chat, and all keys intact. -/
def notifyStop : ChatQ β σ Unit := do
  let c ← get
  if !c.active then return
  let payload := broadcastPayload castExit WireBytes.empty
  let targets := c.peers.foldl (init := #[]) fun acc _ p =>
    if p.handshaked && (p.confirmed || p.introduced) then acc.push p.key else acc
  for key in targets do
    let _ ← sendReliable key dataBroadcast payload

end Actions

end Chat

end Tox.Group
