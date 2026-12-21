import Std.Data.TreeSet
import Tox.Base.BoundedArray
import Tox.Base.Codec
import Tox.Base.Time
import Tox.Base.WireBytes
import Tox.Conference.Chat
import Tox.Conference.Interface
import Tox.Conference.Wire
import Tox.Crypto.Key
import Tox.Crypto.Primitives
import Tox.Framework.Metrics
import Tox.Framework.Program
import Tox.Framework.Timed
import Tox.Messaging.Interface
import Tox.Session.Interface

/-!
Implementation of the `Conference` layer (legacy ring-flooded group chats).

Peers form a ring ordered by the first 8 bytes of their identity key and session to
the two closest neighbours on each side. Invites (packet 96) travel strictly
through `Messaging` so only online contacts can exchange them. Conference traffic
(packets 97, 98, 99, 100, and 199) travels directly through `Session`.
-/

namespace Tox.Conference

open Crypto Framework

section Handlers

variable {β σ : Type} [WireBytes β] [Primitives β σ]

private def runChat (chat : UInt16)
    (f : Chat β → Handler β σ (Below β) (Event β) (State β) (Chat β)) :
    Handler β σ (Below β) (Event β) (State β) Unit := do
  let s ← get
  let some g := s.chats.get? chat | return
  if g.stopped then return
  let g' ← f g
  modify fun s => s.putChat chat g'

private def pickPeerNumber (g : Chat β) :
    Handler β σ (Below β) (Event β) (State β) (Option UInt16) := do
  for _ in [0:32] do
    let n := (← Handler.randU64).toUInt16
    if (g.anyPeer? n).isNone && !g.left.any (·.1 == n) then return some n
  return none

private def handleInvite (sender : PublicKey β .identity) (data : β) :
    Handler β σ (Below β) (Event β) (State β) Unit := do
  let some inv := Wire.decode (α := Invite) data | return
  let s ← get
  match inv with
  | .new cookie =>
    match s.find? cookie.id with
    | none =>
      let rawCookie : ByteArray := Wire.encode cookie
      Handler.tell (.invite sender cookie.id.type rawCookie)
    | some chat =>
      runChat chat fun g => do
        -- Until we are connected, we also take invites from others. The first contact can be gone.
        let now ← Handler.now
        if g.isAnswered sender && g.answered.any (now < ·.time + answerTimeout) then return g
        match ← g.answerInvite chat sender cookie s.selfName with
        | .ok g' => return g'
        | .error _ => return g
  | .accept remoteChat cookie =>
    acceptInvite sender remoteChat cookie none
  | .member remoteChat cookie peerNumber =>
    acceptInvite sender remoteChat cookie (some peerNumber)
where
  acceptInvite (sender : PublicKey β .identity) (remoteChat : UInt16) (cookie : Cookie)
      (memberNumber : Option UInt16) :
      Handler β σ (Below β) (Event β) (State β) Unit := do
    let s ← get
    if sender == s.selfId then return
    let localChat := cookie.chat
    let some g := s.chats.get? localChat | return
    if !g.isActive || cookie.id != g.id then return
    let some nodeId ← Handler.ask (Session.Op.nodeId sender) | return
    let number? ← match memberNumber with
      | some n => pure (some n)
      | none => pickPeerNumber g
    let some number := number? | return
    let g ← if memberNumber.isSome then g.remindTitle sender else pure g
    -- The member tells us its number itself, so it's back. Its save file can be from before it left.
    let g := { g with left := g.left.filter (·.1 != number) }
    let (g, true) ← g.addPeer s.selfNode sender nodeId number true | return
    let g := g.modifyPeer number ({ · with queueAnnounce := true })
    let g ← g.openInviteSession localChat sender (some nodeId) remoteChat
      (introducer := memberNumber.isSome) (introducing := true) (sendPeers := true) s.selfName
    modify fun s => s.putChat localChat g

private def handleOnline (sender : PublicKey β .identity) (epoch : Session.Epoch) (payload : β) :
    Handler β σ (Below β) (Event β) (State β) Unit := do
  let some online := Wire.decode (α := Online) payload | return
  let s ← get
  let some chat := s.find? online.id | return
  runChat chat fun g => do
    let some session := g.session? sender | return g
    if session.state != .sessionUp epoch then return g
    let needQuery := g.onlineSessions == 0 || session.introducer
    let mut g := g.modifySession sender ({ · with state := .online epoch online.chat })
    -- Send the online packet first. The peer needs the local chat number to answer a peer query.
    g ← g.sendOnline sender chat
    if needQuery then
      g ← g.sendPeerQuery sender
    g ← g.remindTitle sender
    if session.pending.peersFrom.isSome then
      g ← g.answerPeerQuery sender
    if session.introducing then
      if let some peer := g.peers.find? (·.key == sender) then
        let nodeId := (← Handler.ask (Session.Op.nodeId sender)).getD peer.nodeId
        g := g.modifyPeer peer.number ({ · with nodeId, queueAnnounce := true })
      g := { g with needSendName := true }
    g.finish chat s.selfName (retryWaiting := true)

private def handleRejoin (sender : PublicKey β .identity) (epoch : Session.Epoch) (payload : β) :
    Handler β σ (Below β) (Event β) (State β) Unit := do
  let some id := (rejoinCodec (β := β)).decode payload | return
  let s ← get
  if sender == s.selfId then return
  let some chat := s.find? id
    | let rejoining := (s.rejoining.erase (sender, id)).pushEvictOldest (sender, id)
      set { s with rejoining := rejoining.1 }
  runChat chat fun g => do
    if (g.session? sender).any (!·.hasEpoch epoch) then return g
    let some known := if g.connected then g.known? sender else none
      | return ← g.inviteStranger chat sender
    if known.number == g.ownNumber then return g
    let isActive := g.peers.any (·.key == sender)
    if !isActive && (g.peers.isFull || (g.peer? known.number).isSome) then return g
    let nodeId := (← Handler.ask (Session.Op.nodeId sender)).getD known.nodeId
    let hadSession := (g.session? sender).isSome
    let (g, true) ← g.addSession sender (some nodeId) ({ · with introducing := true }) (some epoch)
      | return g
    let (g, true) ← g.addPeer s.selfNode sender nodeId known.number true
      | if hadSession then return g else return (← g.removeSession sender).1
    let g ← g.sendOnline sender chat
    g.finish chat s.selfName (some sender)

private def handleDirect (sender : PublicKey β .identity) (epoch : Session.Epoch) (payload : β) :
    Handler β σ (Below β) (Event β) (State β) Unit := do
  let some frame := Wire.decode (α := ChatFrame β) payload | return
  let some msg := Wire.decode (α := Direct β) frame.body | return
  let s ← get
  runChat frame.chat fun g => do
    let some session := (g.session? sender).filter (·.hasEpoch epoch) | return g
    if !session.online then
      -- c-toxcore sends the query before `dataOnline`.
      if msg matches .peerQuery then
        return g.modifyPending sender ({ · with peersFrom := some 0 })
      return g
    match msg with
    | .introduced =>
      Chat.dropIfUnused (g.modifySession sender ({ · with introducing := false })) sender
    | .peerQuery =>
      let now ← Handler.now
      if session.answeredAt.any (now < · + peerQueryInterval) then return g
      (g.modifySession sender ({ · with answeredAt := some now })).answerPeerQuery sender
    | .peerResponse entries =>
      let wasConnected := g.connected
      let mut g ← g.handlePeers s.selfNode s.selfName entries
      g ← g.expectTitle
      if !wasConnected && g.connected then
        for contact in g.strangers.items do
          g ← g.inviteStranger frame.chat contact
      g.finish frame.chat s.selfName (retryWaiting := !wasConnected && g.connected)
    | .title title =>
      if g.titleFresh then return g
      if g.missedTitle title then return { g with titleFresh := true }
      g.setChatTitle none title (isNews := false)

private def maybeDropIntroducer (g : Chat β) (origin sender : PublicKey β .identity) :
    Handler β σ (Below β) (Event β) (State β) (Chat β) :=
  if g.sessions.any (·.introducer) && g.onlineSessions > 2 * closestPerSide && origin != sender then
    g.dropIntroducer origin
  else pure g

private def handleMessage (sender : PublicKey β .identity) (epoch : Session.Epoch) (payload : β) :
    Handler β σ (Below β) (Event β) (State β) Unit := do
  let some frame := Wire.decode (α := ChatFrame β) payload | return
  -- Decode and validate the message body before touching peer activity.
  let some msg := Wire.decode (α := Message β) frame.body | return
  let s ← get
  runChat frame.chat fun g => do
    if !(g.session? sender).any (·.isOnlineAt epoch) then return g
    let number := msg.peerNumber
    let type := msg.body.type
    match msg.body with
    | .peerOffline target =>
      if target != number || (g.connected && number == g.ownNumber) then return g
      let some peer := g.peer? number | return g
      if peer.key == g.selfId then return g
      let g ← maybeDropIntroducer g peer.key sender
      let some seen := peer.isNew msg.messageSequence type | return g
      let g ← g.setOffline frame.chat { peer with toPeerCore := seen }
      g.relay frame.body (if peer.key == sender then none else some sender)
      g.finish frame.chat s.selfName
    | .peerLeave target =>
      if target != number || (g.connected && number == g.ownNumber) then return g
      let known? := g.anyPeer? number
      -- This message can come again after we forgot the member.
      let key? := known?.map (·.key) <|> (g.left.find? (·.1 == number)).bind (·.2.1)
      let left := g.left.filter (·.1 != number)
      let g := { g with left := (left.pushEvictOldest (number, key?, msg.messageSequence)).1 }
      let some known := known? | return g
      if known.key == g.selfId then return g
      if (known.isNew msg.messageSequence type).isNone then return g
      let active? := g.peer? number
      let g ← match active? with
        | some peer => (·.1) <$> g.deletePeer peer
        | none => do
          let (g, _) ← g.removeSession known.key
          pure { g with offline := g.offline.filter (·.number != number) }
      g.relay frame.body (if known.key == sender then none else some sender)
      if active?.isSome then g.finish frame.chat s.selfName else return g
    | body =>
      let some known := g.anyPeer? number
        | -- A greater number means that the member is back with an old save file.
          if g.left.any fun (n, _, last) => n == number && msg.messageSequence ≤ last then return g
          let g := { g with left := g.left.filter (·.1 != number) }
          let unknown := (g.unknown.filter (· != number)).pushEvictOldest number
          let g ← { g with unknown := unknown.1 }.sendPeerQuery sender
          -- The title is the same for all, so we don't have to know who has set it.
          if let .title title := body then g.setChatTitle none title else return g
      -- Our own message came back. It can be older than the newest name or title.
      if known.key == g.selfId && !(body matches .text _ | .action _) then return g
      let wasActive := (g.peer? number).isSome
      -- For an active peer, we drop the introducer even on a duplicate message.
      -- For an offline peer, we wait until the message is accepted and thaws it.
      let g ← if wasActive then maybeDropIntroducer g known.key sender else pure g
      let some seen := known.isNew msg.messageSequence type | return g
      let (g, true) ← g.noteActive number | return g
      let g := g.modifyPeer number ({ · with recent := seen.recent })
      let mut g ← if wasActive then pure g else maybeDropIntroducer g known.key sender
      let originKey := known.key
      match body with
      | .ping => pure ()
      | .newPeer entry =>
        g := (← g.addPeer s.selfNode entry.key entry.nodeId entry.number true).1
      | .name name =>
        g ← g.setPeerName known name
      | .title title =>
        g ← g.setChatTitle (some originKey) title
      | .text text =>
        Handler.tell (.message g.id originKey false text)
      | .action text =>
        Handler.tell (.message g.id originKey true text)
      | .peerLeave _ | .peerOffline _ => pure ()
      -- Echo back to the original sender so a sender in a two-peer conference
      -- receives its own message (c-toxcore interop).
      g.relay frame.body (if originKey == sender then none else some sender)
      g.finish frame.chat s.selfName

private def handleUnreliable (sender : PublicKey β .identity) (epoch : Session.Epoch) (payload : β) :
    Handler β σ (Below β) (Event β) (State β) Unit := do
  let some frame := Wire.decode (α := ChatFrame β) payload | return
  let some body := Wire.decode (α := UnreliableBody β) frame.body | return
  runChat frame.chat fun g => do
    if !g.isActive || g.id.type != .av || body.peerNumber == g.ownNumber then return g
    if !(g.session? sender).any (·.isOnlineAt epoch) then return g
    let some peer := g.peer? body.peerNumber | return g
    if peer.key == g.selfId then return g
    let some (seen, moved) := peer.isNewUnreliable body.messageSequence | return g
    let some unreliableBudget :=
        peer.unreliableBudget.take unreliableAhead unreliableInterval (← Handler.now) moved
      | return g
    let g := g.modifyPeer peer.number ({ · with toPeerCore := seen, unreliableBudget })
    discard <| g.relayUnreliable frame.body (some sender)
    Handler.tell (.unreliable g.id peer.key body.data)
    return g

private def handlePeerUp (key : PublicKey β .identity) (info : Session.SessionInfo β) :
    Handler β σ (Below β) (Event β) (State β) Unit := do
  let s ← get
  for (chat, g) in s.chats.toArray do
    if g.stopped then continue
    let session? := g.session? key
    let isOffline := g.offline.any (·.key == key)
    if session?.isNone && !isOffline then continue
    let mut g := g
    -- Send this first. Then our neighbour knows that we are back.
    if isOffline then
      g ← g.tryRejoin key
    if let some session := session? then
      let reopened := session.epoch.any (· != info.epoch)
      g := g.modifySession key fun l =>
        { l with
          nodeId := some info.node
          state := if l.isOnlineAt info.epoch then l.state else .sessionUp info.epoch
          pending := if reopened then {} else l.pending }
      if reopened then
        g ← g.dropIfUnused key
      if (g.session? key).isSome then
        g := g.modifyPending key ({ · with online := true })
        g ← g.flushSession key chat s.selfName
    modify fun s => s.putChat chat g

private def handlePeerDown (key : PublicKey β .identity) (epoch : Session.Epoch) :
    Handler β σ (Below β) (Event β) (State β) Unit := do
  modify fun s => { s with rejoining := s.rejoining.filter (·.1 != key) }
  let s ← get
  for (chat, g) in s.chats.toArray do
    if g.stopped then continue
    let session? := g.session? key
    let owesRejoin := g.offline.any fun p => p.key == key && p.queueRejoin
    if session?.isNone && !owesRejoin && !g.strangers.contains key then continue
    if session?.any (!·.hasEpoch epoch) then continue
    let mut g := { g.modifyOffline key ({ · with queueRejoin := false }) with
      strangers := g.strangers.erase key }
    if session?.isSome then
      -- Clear introducer flags so dead non-neighbour sessions do not stay pinned.
      -- Offline peers will trigger `tryRejoin` again when their session returns.
      g := g.modifySession key
        ({ · with state := .connecting, introducing := false, introducer := false, pending := {} })
      g ← g.checkDisconnected chat
      g ← g.dropIfUnused key
      g ← g.finish chat s.selfName
    let next := g
    modify fun s => s.putChat chat next

private def handlePeerWindow (key : PublicKey β .identity) (epoch : Session.Epoch) :
    Handler β σ (Below β) (Event β) (State β) Unit := do
  let s ← get
  for (chat, g) in s.chats.toArray do
    if g.stopped then continue
    let session? := g.session? key
    if session?.any (!·.hasEpoch epoch) then continue
    let owesRejoin := g.offline.any fun p => p.key == key && p.queueRejoin
    let sessionNeeds := session?.any fun l =>
      l.sessionUp && (l.pending.any || (l.online && g.isActive &&
        (g.needSendName || g.pingWaitingWindow || g.peers.any (·.queueAnnounce))))
    if !owesRejoin && !sessionNeeds then continue
    let mut g := g
    if owesRejoin then
      g ← g.tryRejoin key
    if (g.session? key).any (·.hasEpoch epoch) then
      g ← g.flushSession key chat s.selfName
    modify fun s => s.putChat chat g

private def handleContactOnline (key : PublicKey β .identity) :
    Handler β σ (Below β) (Event β) (State β) Unit := do
  let s ← get
  for (chat, g) in s.chats.toArray do
    if g.stopped then continue
    let session? := g.session? key
    -- Answer again if the last session ended before we got the peer list.
    let answered := g.answered.filter (·.contact == key && !g.isAnswered key)
    let isOffline := g.offline.any (·.key == key) && !session?.any (·.sessionUp)
    if answered.isNone && !isOffline && !g.strangers.contains key then continue
    let mut g := g
    if let some invite := answered then
      if let .ok next ← g.answerInvite chat key invite.cookie s.selfName then
        g := next
    if g.strangers.contains key then
      g ← g.inviteStranger chat key
    if isOffline then
      g ← g.tryRejoin key
    let next := g
    modify fun s => s.putChat chat next

@[nospecialize] private def handleEvent :
    (Below β).Event → Handler β σ (Below β) (Event β) (State β) Unit
  | .inl (.up key info) => handlePeerUp key info
  | .inl (.down key epoch) => handlePeerDown key epoch
  | .inl (.window key epoch) => handlePeerWindow key epoch
  | .inl (.reliable key epoch kind payload) =>
    -- Packet 96 (invites) is deliberately ignored here; it must arrive via Messaging.
    if kind == dataOnline then handleOnline key epoch payload
    else if kind == dataDirect then handleDirect key epoch payload
    else if kind == dataMessage then handleMessage key epoch payload
    else if kind == dataRejoin then handleRejoin key epoch payload
    else pure ()
  | .inl (.unreliable key epoch kind payload) =>
    if kind == dataUnreliable then handleUnreliable key epoch payload else pure ()
  | .inl _ => pure ()
  | .inr (.internal (.contactPacket key .conferenceInvite data)) => handleInvite key data
  | .inr (.client (.contactConnection key (some _))) => handleContactOnline key
  | .inr _ => pure ()

private def withChat (id : Id)
    (f : State β → UInt16 → Chat β →
      Handler β σ (Below β) Empty (State β) (Except ConferenceError α)) :
    Handler β σ (Below β) Empty (State β) (Except ConferenceError α) := do
  let s ← get
  let some chat := s.find? id | return .error .unknown
  let some g := s.chats.get? chat | return .error .unknown
  f s chat g

private def withConnectedChat (id : Id)
    (f : State β → UInt16 → Chat β →
      Handler β σ (Below β) Empty (State β) (Except ConferenceError α)) :
    Handler β σ (Below β) Empty (State β) (Except ConferenceError α) :=
  withChat id fun s chat g => do
    if !g.isActive then return .error .notConnected
    f s chat g

private def handleClientCall :
    {α : Type} → ClientOp β α → Handler β σ (Below β) Empty (State β) α
  | _, .create type => do
    let s ← get
    let id : Id := ⟨type, ← Handler.randBytes 32⟩
    if (s.find? id).isSome then return .error .alreadyJoined
    let some chat := s.freeNumber id | return .error .full
    let self := mkSelfMember 0 s.selfId s.selfNode s.selfName (← Handler.clock)
    let g : Chat β :=
      { id
        selfId := s.selfId
        connected := true
        ownNumber := 0
        peers := BoundedArray.truncate #[self] }
    set (s.putChat chat g)
    return .ok id
  | _, .invite id contact =>
    withConnectedChat id fun _ chat g =>
      Except.mapError mapContactSendError <$> g.sendInvite chat contact
  | _, .join contact rawCookie => do
    match Cookie.decode rawCookie with
    | .error err => return .error err
    | .ok cookie =>
      let s ← get
      if (s.find? cookie.id).isSome then return .error .alreadyJoined
      let some chat := s.freeNumber cookie.id | return .error .full
      let strangers := (s.rejoining.items.filter (·.2 == cookie.id)).map (·.1)
      let empty : Chat β :=
        { id := cookie.id, selfId := s.selfId, connected := false
          strangers := BoundedArray.truncate strangers }
      match ← empty.answerInvite chat contact cookie s.selfName with
      | .error err => return .error err
      | .ok g =>
        let s := { s with rejoining := s.rejoining.filter (·.2 != cookie.id) }
        set (s.putChat chat g)
        return .ok cookie.id
  | _, .leave id permanent =>
    withChat id fun s chat g => do
      discard <| g.exitAndRelease permanent
      set (s.eraseChat chat id)
      return .ok ()
  | _, .sendMessage id action text =>
    withConnectedChat id fun s chat g => do
      let sz := WireBytes.size text
      if sz == 0 then return .error .empty
      if sz > maxMessageLength then return .error .tooLong
      if g.onlineSessions == 0 then return .error .noOnlineSessions
      let body := if action then MessageBody.action text else .text text
      let (g, sent) ← g.sendMessage body
      if !sent then return .error .sendFailed
      set (s.putChat chat g)
      return .ok ()
  | _, .sendUnreliable id data =>
    withConnectedChat id fun s chat g => do
      if g.id.type != .av then return .error .wrongType
      let sz := WireBytes.size data
      if sz == 0 then return .error .empty
      if sz > maxUnreliableLength then return .error .tooLong
      if g.onlineSessions == 0 then return .error .noOnlineSessions
      let raw : β := Wire.encode (UnreliableBody.mk g.ownNumber g.unreliableSequence data)
      let sent ← g.relayUnreliable raw none
      if !sent then return .error .sendFailed
      set (s.putChat chat { g with unreliableSequence := g.unreliableSequence + 1 })
      return .ok ()
  | _, .setTitle id title =>
    withConnectedChat id fun s chat g => do
      if title.isEmpty then return .error .empty
      if title.size > maxTitleLength then return .error .tooLong
      if g.title == title then return .ok ()
      let alone := g.onlineSessions == 0
      if alone && g.peers.size > 1 then return .error .noOnlineSessions
      let titleAt ← Handler.unix
      let g := { g with
        title, titleBefore := g.title, titleFresh := true, titleAt := some titleAt, titleDue := none }
      let (g, sent) ← if alone then pure (g, true) else g.sendTitle
      if !sent then return .error .sendFailed
      set (s.putChat chat g)
      return .ok ()
  | _, .peers id => do
    let s ← get
    let some g := s.getChat? id | return #[]
    return g.peers.items.map fun p =>
      { key := p.key, name := p.name, isSelf := p.key == s.selfId }
  | _, .offlinePeers id => do
    let some g := (← get).getChat? id | return #[]
    return g.offline.items.map fun p =>
      { key := p.key, name := p.name, lastActive := p.lastActiveUnix }
  | _, .setMaxOffline id limit =>
    withChat id fun s chat g => do
      set (s.putChat chat (g.setMaxOffline limit))
      return .ok ()
  | _, .isConnected id => do
    return ((← get).getChat? id).any (·.isActive)
  | _, .title id => do
    return ((← get).getChat? id).map (·.title)
  | _, .list => do
    return (← get).chats.foldl (fun acc _ g => acc.push g.id) #[]
  | _, .saveOne id => do
    return ((← get).getChat? id).bind fun g =>
      if g.connected then some g.toSaved else none

private def handleInternalCall :
    {α : Type} → InternalOp β α → Handler β σ (Below β) Empty (State β) α
  | _, .setName rawName => do
    let name := rawName.extract 0 maxNameLength
    let mut s := { (← get) with selfName := name }
    for (chat, g) in s.chats.toArray do
      let peers := g.peers.map fun p =>
        if p.key == s.selfId then { p with name, nameFresh := true } else p
      let g := { g with peers, needSendName := true }
      let g ← g.flushName name
      s := s.putChat chat g
    set s

@[nospecialize]
private def handleCall : {α : Type} → Op β α → Handler β σ (Below β) Empty (State β) α
  | _, .inl op => handleClientCall op
  | _, .inr op => handleInternalCall op

/-- Release all `Session` references. This marks each chat stopped to clear timers. Chats and peers
stay in `State` for `save`. We don't tell the members. They expect us for another minute, so we can
come back without a contact. -/
@[nospecialize] private def handleStop : Handler β σ (Below β) Empty (State β) Unit := do
  let mut s ← get
  for (chat, g) in s.chats.toArray do
    let g ← g.releaseSessions
    s := s.putChat chat { g with stopped := true, changed := false }
  set s

private def chatTimed (β σ : Type) [WireBytes β] [Primitives β σ] :
    Timed β σ (Below β) (Event β) (State β) UInt16 (Chat β) TimerKind where
  deadlines := chatDeadlines β
  fire chat
    | .offlineExpiry => do
      let now ← Handler.now
      let selfName := (← get).selfName
      runChat chat fun g => do
        if !g.isActive then return g
        let g ← g.offlineExpired chat now
        g.finish chat selfName (checkPing := false)
    | .ping =>
      runChat chat Chat.pingNow
    | .title =>
      runChat chat Chat.titleNow
    | .recall => do
      let selfName := (← get).selfName
      runChat chat fun g => { g with recalled := none, changed := true }.finish chat selfName

end Handlers

/-- Initialise the `Conference` layer from optional saved state. Saved peers go
into `offline` (deduplicated, excluding `selfId`, keeping up to `maxOfflineCap`
newest entries by `lastActive`). If a save holds more than `maxOffline` peers, we
raise `offlineLimit` to match c-toxcore. We also call `tryRejoin` for any offline
peer that is already an online contact. -/
@[nospecialize] def init {β σ : Type} [WireBytes β] [Primitives β σ]
    (selfId : PublicKey β .identity) (selfNode : PublicKey β .node)
    (selfName : ByteArray) (saved : Saved β := {}) :
    Handler β σ (Below β) Empty Unit (State β) := do
  let clock ← Handler.clock
  let name := selfName.extract 0 maxNameLength
  let onlineSet : Std.TreeSet (PublicKey β .identity) ←
    if saved.chats.any (!·.peers.isEmpty) then do
      let online ← Handler.ask (Messaging.InternalOp.onlineContacts (β := β))
      pure (online.foldl (·.insert ·) {})
    else pure {}
  let mut s : State β := { selfId, selfNode, selfName := name, unread := saved.unread }
  for sc in saved.chats do
    if (s.find? sc.id).isSome then continue
    let some chat := s.freeNumber sc.id | break
    let self := mkSelfMember sc.ownNumber selfId selfNode name clock
    let offline := restoreOffline selfId sc.ownNumber sc.peers
    -- These members were there when we saved. We don't compare with the current time, because a
    -- client may only save after a change. The newest member is the first.
    let present := offline.items.filter fun p =>
      offline.items[0]?.any fun (newest : OfflinePeer β) =>
        newest.lastActiveUnix ≤ p.lastActiveUnix + offlineTimeout.toSeconds
    let mut g : Chat β :=
      { id := sc.id
        selfId
        connected := true
        ownNumber := sc.ownNumber
        peers := BoundedArray.truncate #[self]
        offline
        offlineLimit := max maxOffline offline.size
        title := sc.title.extract 0 maxTitleLength
        messageSequence := sc.messageSequence
        unreliableSequence := sc.unreliableSequence
        recalled := if present.isEmpty then none
          else some (clock.now + offlineTimeout,
            Chat.closestTo (σ := σ) selfId (present.map (·.key)).toList)
        changed := true }
    for fp in offline.items do
      if onlineSet.contains fp.key then
        g ← g.tryRejoin fp.key
    g ← g.finish chat name
    s := s.putChat chat g
  return s

@[nospecialize] private def saveState [WireBytes β] (s : State β) (_unix : UnixTime) : Saved β :=
  let chats := s.chats.foldl (init := #[]) fun acc _ g =>
    if g.connected then acc.push g.toSaved else acc
  { chats, unread := s.unread }

private def peerCoreBytes [WireBytes β] (p : PeerCore β) : Nat :=
  32 + 32 + 2 + 8 + 4 + unreliableWindow + p.recent.size * 5 + p.name.size

private def sessionBytes [WireBytes β] (l : PeerSession β) : Nat :=
  32 + (if l.nodeId.isSome then 32 else 0) + l.pending.announces.size * 2

@[nospecialize] private def stateSizes [WireBytes β] (s : State β) : List Size :=
  let chats := s.chats.values
  let total (count : Chat β → Nat) : Nat := chats.foldl (fun n g => n + count g) 0
  let coreBytes (n : Nat) (p : PeerCore β) := n + peerCoreBytes p
  [ { name := "conference.chats", count := chats.size, limit := some 65536
      bytes := some (total fun g => 33 + 32 + g.title.size) }
  , { name := "conference.unread", count := if s.unread.isSome then 1 else 0, limit := some 1
      bytes := some (s.unread.elim 0 (·.size)) }
  , { name := "conference.peers", count := total (·.peers.size)
      limit := some (chats.size * maxPeers)
      bytes := some (total (·.peers.foldl (coreBytes · ·.toPeerCore) 0)) }
  , { name := "conference.offline", count := total (·.offline.size)
      limit := some (total (·.offlineLimit))
      bytes := some (total (·.offline.foldl (coreBytes · ·.toPeerCore) 0)) }
  , { name := "conference.strangers", count := total (·.strangers.size)
      limit := some (chats.size * maxSessions), bytes := some (32 * total (·.strangers.size)) }
  , { name := "conference.left", count := total (·.left.size)
      limit := some (chats.size * maxLeft), bytes := some (38 * total (·.left.size)) }
  , { name := "conference.unknown", count := total (·.unknown.size)
      limit := some (chats.size * maxLeft), bytes := some (2 * total (·.unknown.size)) }
  , { name := "conference.rejoining", count := s.rejoining.size, limit := some maxRejoining
      bytes := some ((32 + 33) * s.rejoining.size) }
  , { name := "conference.sessions", count := total (·.sessions.size)
      limit := some (chats.size * maxSessions)
      bytes := some (total (·.sessions.foldl (fun n l => n + sessionBytes l) 0)) } ]

@[nospecialize] private def stateStatus [WireBytes β] (s : State β) (_now : Time) : String :=
  let (connected, online) := s.chats.foldl (init := (0, 0)) fun (c, o) _ g =>
    (if g.isActive then c + 1 else c, o + g.onlineSessions)
  s!"conferences={s.chats.size} connected={connected} online_links={online}"

def wantsEvent [WireBytes β] : (Below β).Event → Bool
  | .inl (.up ..) | .inl (.down ..) | .inl (.window ..) => true
  | .inl (.reliable _ _ kind _) =>
    kind == dataOnline || kind == dataDirect || kind == dataMessage || kind == dataRejoin
  | .inl (.unreliable _ _ kind _) => kind == dataUnreliable
  | .inr (.client (.contactConnection _ (some _)))
  | .inr (.internal (.contactPacket _ .conferenceInvite _)) => true
  | _ => false

def latest [WireBytes β] (s : State β) : Option Time := s.chats.latest
def earliest [WireBytes β] (s : State β) : Option Time := s.chats.earliest

@[nospecialize] private def handleTimer (β σ : Type) [WireBytes β] [Primitives β σ] :
    Handler β σ (Below β) (Event β) (State β) Unit :=
  (chatTimed β σ).handleTimer (·.chats)

/-- Construct the `Conference` layer. -/
@[inline] def layer (β σ : Type) [WireBytes β] [Primitives β σ] :
    Layer β σ (interface β) (Below β) (State β) (Saved β) where
  call := handleCall
  filter := wantsEvent
  handleEvent := handleEvent
  handleTimer := handleTimer β σ
  stop := handleStop
  latest := latest
  earliest := earliest
  save := saveState
  sizes := stateSizes
  status := stateStatus

end Tox.Conference
