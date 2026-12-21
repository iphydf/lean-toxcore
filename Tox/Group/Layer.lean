import Std.Data.TreeMap
import Std.Data.TreeSet
import Tox.Group.Actions
import Tox.Group.Chat

/-!
The `Group` layer: manages all local NGC chats, routes incoming `0x5a` to
`0x5c` datagrams and relayed packets, maintains endpoint and sender indices, and
wires `Overlay`, `OnionRouter`, `Rendezvous`, and `Messaging` to `Tox.Group.interface`.
-/

namespace Tox.Group

open Crypto Framework Net Wire

/-- State of the `Group` layer. -/
structure State (β σ : Type) [WireBytes β] where
  cfg : Config
  chats : TimerQueue (GroupId β) (Chat β σ) (outerChatDeadlines β σ) := .empty
  byEndpoint : Std.TreeMap (Overlay.EndpointId .member) (GroupId β) := {}
  bySelfEncryption : Std.TreeMap (PublicKey β .member) (GroupId β) := {}
  bySender : Std.TreeMap (PublicKey β .member) (Array (GroupId β)) := {}
  waitingChats : Std.TreeSet (GroupId β) := {}
  onlineContacts : Std.TreeSet (PublicKey β .identity) := {}
  selfAddr : Option SocketAddr := none
  unread : Array ByteArray := #[]

namespace State

section Index

variable {β σ : Type} [WireBytes β]

private def addSender (m : Std.TreeMap (PublicKey β .member) (Array (GroupId β)))
    (sender : PublicKey β .member) (id : GroupId β) :
    Std.TreeMap (PublicKey β .member) (Array (GroupId β)) :=
  let cur := m[sender]?.getD #[]
  if cur.contains id then m else m.insert sender (cur.push id)

private def eraseSender (m : Std.TreeMap (PublicKey β .member) (Array (GroupId β)))
    (sender : PublicKey β .member) (id : GroupId β) :
    Std.TreeMap (PublicKey β .member) (Array (GroupId β)) :=
  match m[sender]? with
  | none => m
  | some cur =>
    let next := cur.filter (· != id)
    if next.isEmpty then m.erase sender else m.insert sender next

/-- Store a chat and update all indices. Chats record which peers to add and remove.
`old?` is the previous version of an existing chat. -/
def put (s : State β σ) (old? : Option (Chat β σ)) (c : Chat β σ) : State β σ :=
  let id := c.chatId
  let endpoint? := old?.bind (·.endpoint)
  let byEndpoint :=
    if endpoint? == c.endpoint then s.byEndpoint
    else
      let others := endpoint?.elim s.byEndpoint s.byEndpoint.erase
      c.endpoint.elim others (others.insert · id)
  let bySender := c.indexRemoved.foldl (init := s.bySender) fun m k =>
    if c.peers.contains k then m else eraseSender m k id
  let bySender := c.indexAdded.foldl (init := bySender) fun m k =>
    if c.peers.contains k then addSender m k id else m
  { s with
    chats := s.chats.insert id { c with indexAdded := #[], indexRemoved := #[] }
    byEndpoint, bySender
    bySelfEncryption := s.bySelfEncryption.insert c.selfKey.encryption id
    waitingChats := if c.hasWaiting then s.waitingChats.insert id else s.waitingChats.erase id }

/-- Erase a chat and all of its index entries. -/
def erase (s : State β σ) (c : Chat β σ) : State β σ :=
  let id := c.chatId
  { s with
    chats := s.chats.erase id
    byEndpoint := c.endpoint.elim s.byEndpoint s.byEndpoint.erase
    bySelfEncryption := s.bySelfEncryption.erase c.selfKey.encryption
    bySender := c.peers.foldl (init := s.bySender) fun m k _ => eraseSender m k id
    waitingChats := s.waitingChats.erase id }

/-- Look up an active or disconnected chat, ignoring chats that are leaving. -/
def activeChat? (s : State β σ) (id : GroupId β) : Option (Chat β σ) :=
  match s.chats.get? id with
  | some c => if c.state == .leaving || c.deleted then none else some c
  | none => none

/-- Check that `TimerQueue` schedules and lookup indices are consistent (for tests). -/
def indicesValid (s : State β σ) : Bool :=
  let famOk := s.chats.indexValid
    && s.chats.foldl (init := true) fun ok _ c => ok && c.peers.queue.indexValid
  let (endpoints, selfs, ok) := s.chats.foldl (init := (0, 0, famOk)) fun (pn, sn, ok) id c =>
    let pOk := match c.endpoint with
      | some p => s.byEndpoint[p]? == some id
      | none => true
    let sOk := s.bySelfEncryption.get? c.selfKey.encryption == some id
    let (peerOk, actualUnconfirmed) := c.peers.foldl (init := (true, 0)) fun (acc, un) k p =>
      (acc && (s.bySender[k]?.any (·.contains id)), if p.confirmed then un else un + 1)
    let uOk := c.unconfirmedCount == actualUnconfirmed
    let wOk := s.waitingChats.contains id == c.hasWaiting
    (pn + (if c.endpoint.isSome then 1 else 0), sn + 1, ok && pOk && sOk && peerOk && uOk && wOk)
  let senderOk := s.bySender.foldl (init := true) fun acc k ids =>
    acc && !ids.isEmpty && ids.all fun id => (s.chats.get? id).any (·.peers.contains k)
  ok && senderOk && s.byEndpoint.size == endpoints && s.bySelfEncryption.size == selfs

end Index

end State

section LayerImpl

variable {β σ : Type} [WireBytes β] [Primitives β σ]

private abbrev LayerH (β σ : Type) [WireBytes β] (ε : Type) :=
  Handler β σ (Below β) ε (State β σ)

/-- Permanently release a chat's search, overlay endpoint, and long-term keys. -/
private def releaseResources (c : Chat β σ) : Handler β σ (Below β) ε st Unit := do
  if c.searching then
    Handler.ask (Rendezvous.Op.stopGroup c.chatId)
    Handler.ask (OnionRouter.Op.setOwnGroup c.chatId none)
  if let some endpoint := c.endpoint then
    Handler.ask (Overlay.EndpointOp.closeEndpoint (β := β) endpoint)
  Handler.keyDropMember c.selfSign c.selfBox
  if let some chatSign := c.chatSign then
    Handler.keyDropGroup chatSign

/-- Run an action on a chat and store the result. Tears the chat down if it marks itself
deleted. -/
private def runChat (old : Chat β σ) (action : ChatH β σ ε α) :
    LayerH β σ ε (α × Chat β σ) := do
  let (res, next) ← Handler.runOn old action
  let next := next.syncUnsettled (← Handler.now)
  modify (·.put (some old) next)
  if next.deleted then
    releaseResources next
    modify (·.erase next)
  return (res, next)

/-- Run an event-emitting handler on chat `id`. Emits `Event.removed` if it marks itself
deleted. -/
private def withChatE (id : GroupId β) (action : ChatE β σ α) :
    LayerH β σ (Event β) (Option α) := do
  let some old := (← get).chats.get? id | return none
  let (res, next) ← runChat old action
  if next.deleted then
    Handler.spendWindow 1
    Handler.tell (.removed id)
  return some res

/-- Run a quiet handler on a non-leaving chat `id`. -/
private def withActiveQ (id : GroupId β) (action : ChatQ β σ (Except GroupError α)) :
    LayerH β σ Empty (Except GroupError α) := do
  let some old := (← get).activeChat? id | return .error .unknownGroup
  return (← runChat old action).1

/-- Open the endpoint of a new chat and start its search before `action`. -/
private def openChat (chat : Chat β σ) (action : ChatQ β σ Unit := pure ()) :
    LayerH β σ Empty Unit := do
  let (_, opened) ← Handler.runOn chat do
    Chat.openEndpoint
    Chat.refreshAnnounce
    action
  let now ← Handler.now
  modify (·.put none (opened.syncUnsettled now))

/-- Tear down any `.leaving` entry for `id` so a fresh join opens a new endpoint
and never reuses the old member key. -/
private def dropLeaving (id : GroupId β) : LayerH β σ Empty Unit := do
  if let some old := (← get).chats.get? id then
    if old.state == .leaving || old.deleted then
      releaseResources old
      modify fun s => s.erase old

/-- Initialise the `Group` layer, opening overlay endpoints for all active saved
groups and starting `Rendezvous` searches for active open groups. -/
@[nospecialize]
def init {β σ : Type} [WireBytes β] [Primitives β σ] (cfg : Config) (saved : Saved β := {}) :
    Handler β σ (Below β) Empty Unit (State β σ) := do
  let now ← Handler.now
  let selfAddr ← Handler.ask (Overlay.NetOp.selfAddr (β := β))
  let contacts ← Handler.ask (Messaging.InternalOp.onlineContacts (β := β))
  let onlineContacts := contacts.foldl (init := {}) fun set k => set.insert k
  let cfg := { cfg with maxPeers := min cfg.maxPeers maxPeersCap }
  let start : State β σ := { cfg, onlineContacts, selfAddr, unread := saved.unread }
  let (_, state) ← Handler.runOn start do
    for g in saved.chats do
      if (← get).chats.contains g.chatKey.signing then continue
      let chat := Chat.fromSaved cfg g (← Handler.randAuth) now selfAddr !onlineContacts.isEmpty
      if g.disconnected then modify (·.put none chat) else openChat chat
  return state

/-- Check if we can join a group. Returns the group key. -/
private def checkJoin (id : GroupId β) (nick : ByteArray) (password : β) :
    LayerH β σ Empty (Except GroupError (ChatKey β)) := do
  if ((← get).activeChat? id).isSome then return .error .alreadyJoined
  if nick.isEmpty || nick.size > maxNick then return .error .badNick
  if WireBytes.size password > maxPassword then return .error .badPassword
  let some encryption := id.boxKey | return .error .badInvite
  return .ok ⟨encryption, id⟩

@[nospecialize] private def handleCall : {α : Type} → Op β α → LayerH β σ Empty α
  | _, .create privacy name nick => do
    let s ← get
    match ← Chat.found s.cfg privacy name nick s.selfAddr (!s.onlineContacts.isEmpty) with
    | .error err => return .error err
    | .ok chat =>
      openChat chat
      return .ok chat.chatId
  | _, .join id nick password => do
    match ← checkJoin id nick password with
    | .error err => return .error err
    | .ok chatKey =>
      dropLeaving id
      let (selfSign, selfBox, selfSig, selfEnc) ← Handler.keyNewMember
      let s ← get
      openChat <| Chat.makeJoining s.cfg chatKey ⟨selfEnc, selfSig⟩ selfSign selfBox (← Handler.randAuth) nick password
        none (← Handler.now) s.selfAddr (!s.onlineContacts.isEmpty)
      return .ok ()
  | _, .rejoin id nick password => do
    if nick.size > maxNick then return .error .badNick
    if WireBytes.size password > maxPassword then return .error .badPassword
    let newNick := if nick.isEmpty then none else some nick
    let pw := if WireBytes.isEmpty password then none else some password
    withActiveQ id do return .ok (← Chat.rejoin newNick pw)
  | _, .accept contact inv nick password => do
    let old? := ((← get).activeChat? inv.chatId).filter (·.state == .disconnected)
    if let some old := old? then
      -- We were kicked. The others still know our key.
      if nick.isEmpty || nick.size > maxNick then return .error .badNick
      if WireBytes.size password > maxPassword then return .error .badPassword
      let pkt := ContactPacket.accepted inv.chatId old.selfKey.encryption
      if let .error err ←
          Handler.ask (Messaging.InternalOp.sendContactPacket contact .group (Wire.encode pkt)) then
        return .error (mapContactSendError err)
      return ← withActiveQ inv.chatId do
        discard <| Chat.rejoin (some nick) (if WireBytes.isEmpty password then none else some password)
        modify ({ · with invitedBy := some contact })
        discard <| Chat.addPeer inv.inviter none
        Chat.updatePeer inv.inviter ({ · with contact := some contact })
        return .ok inv.chatId
    match ← checkJoin inv.chatId nick password with
    | .error err => return .error err
    | .ok chatKey =>
      let (selfSign, selfBox, selfSig, selfEnc) ← Handler.keyNewMember
      let pkt := ContactPacket.accepted inv.chatId selfEnc
      if let .error err ←
          Handler.ask (Messaging.InternalOp.sendContactPacket contact .group (Wire.encode pkt)) then
        Handler.keyDropMember selfSign selfBox
        return .error (mapContactSendError err)
      dropLeaving inv.chatId
      let s ← get
      let chat := Chat.makeJoining s.cfg chatKey ⟨selfEnc, selfSig⟩ selfSign selfBox (← Handler.randAuth) nick password
        (some contact) (← Handler.now) s.selfAddr (!s.onlineContacts.isEmpty)
      openChat chat do
        discard <| Chat.addPeer inv.inviter none
        Chat.updatePeer inv.inviter ({ · with contact := some contact })
      return .ok inv.chatId
  | _, .invite id contact => withActiveQ id (Chat.invite contact)
  | _, .disconnect id => withActiveQ id do return .ok (← Chat.disconnect)
  | _, .leave id partMessage => withActiveQ id do return .ok (← Chat.leave partMessage)
  | _, .sendMessage id action text => withActiveQ id (Chat.sendMessage action text)
  | _, .sendPrivate id member action text =>
    withActiveQ id (Chat.sendPrivate member action text)
  | _, .sendCustom id reliable data => withActiveQ id (Chat.sendCustom reliable data)
  | _, .sendCustomPrivate id member reliable data =>
    withActiveQ id (Chat.sendCustomPrivate member reliable data)
  | _, .setNick id nick => withActiveQ id (Chat.setNick nick)
  | _, .setStatus id status => withActiveQ id (Chat.setStatus status)
  | _, .setIgnored id member ignored => withActiveQ id (Chat.setIgnored member ignored)
  | _, .setTopic id topic => withActiveQ id (Chat.setTopic topic)
  | _, .setRole id member role => withActiveQ id (Chat.setRole member role)
  | _, .kick id member => withActiveQ id (Chat.kick member)
  | _, .setPeerLimit id limit => withActiveQ id (Chat.setPeerLimit limit)
  | _, .setPrivacy id privacy => withActiveQ id (Chat.setPrivacy privacy)
  | _, .setPassword id password => withActiveQ id (Chat.setPassword password)
  | _, .setVoice id voice => withActiveQ id (Chat.setVoice voice)
  | _, .setTopicLock id locked => withActiveQ id (Chat.setTopicLock locked)
  | _, .list => do
    return (← get).chats.foldl (init := #[]) fun out id c =>
      if c.state == .leaving || c.deleted then out else out.push id
  | _, .info id => do return ((← get).activeChat? id).map Chat.toInfo
  | _, .members id => do return (((← get).activeChat? id).map Chat.toMembers).getD #[]
  | _, .saveOne id => do return ((← get).chats.get? id).bind Chat.toSaved

private def handleOverlay : Overlay.Event β → LayerH β σ (Event β) Unit
  | .datagram owner _ source _ data => do
    if owner != .group then return
    let some pkt := (Wire.codec (β := β) (α := Packet β)).decode data | return
    let s ← get
    match pkt with
    | .handshake sender target nonce cipher =>
      if let some id := s.bySelfEncryption[target]? then
        let _ ← withChatE id (Chat.handleHandshake sender target nonce cipher (.direct source))
    | .data reliable sender nonce cipher =>
      -- Try every group that tracks `sender` so a reused member key in one
      -- group cannot shadow another group.
      let ids := s.bySender[sender]?.getD #[]
      for id in ids do
        let matched ← withChatE id
          (Chat.handleDataPacket reliable sender nonce cipher (.direct source))
        if matched == some true then break
  | .groupRelayed endpoint route data => do
    let some id := (← get).byEndpoint[endpoint]? | return
    let some pkt := (Wire.codec (β := β) (α := Packet β)).decode data | return
    match route, pkt with
    | .oob _ _ false, .data .. => return
    | _, .handshake sender target nonce cipher =>
      let _ ← withChatE id (Chat.handleHandshake sender target nonce cipher route)
    | _, .data reliable sender nonce cipher =>
      let _ ← withChatE id (Chat.handleDataPacket reliable sender nonce cipher route)
  | .groupPeerRoute endpoint peer route => do
    if let some id := (← get).byEndpoint[endpoint]? then
      let _ ← withChatE id (Chat.onPeerRoute peer route)
  | .groupPeerWritable endpoint peer => do
    if let some id := (← get).byEndpoint[endpoint]? then
      let _ ← withChatE id (Chat.onPeerWritable peer)
  | .groupRelays endpoint connected => do
    if let some id := (← get).byEndpoint[endpoint]? then
      let _ ← withChatE id (Chat.onEndpointRelays connected)
  | .selfAddr addr => do
    modify fun s => { s with selfAddr := addr }
    for id in (← get).chats.keys do
      let _ ← withChatE id (Chat.onSelfAddr addr)
  | _ => pure ()

private def handleRendezvous : Rendezvous.Event β → LayerH β σ (Event β) Unit
  | .groupAnnounces chatId announces => do
    let _ ← withChatE chatId (Chat.handleAnnounces announces)
  | _ => pure ()

private def setContactOnline (key : PublicKey β .identity) (online : Bool) :
    LayerH β σ (Event β) Unit := do
  let s ← get
  let wasEmpty := s.onlineContacts.isEmpty
  let next := if online then s.onlineContacts.insert key else s.onlineContacts.erase key
  set { s with onlineContacts := next }
  if wasEmpty != next.isEmpty then
    let hasOnline := !next.isEmpty
    for id in s.chats.keys do
      let _ ← withChatE id (Chat.onOnlineContactsChanged hasOnline)
  if online && !s.onlineContacts.contains key then
    for id in s.chats.keys do
      let _ ← withChatE id (Chat.onContactOnline key)

private def handleMessaging : Messaging.Event β → LayerH β σ (Event β) Unit
  | .client (.contactConnection key route) => setContactOnline key route.isSome
  | .internal (.contactRemoved key) => do
    setContactOnline key false
    for id in (← get).chats.keys do
      discard <| withChatE id (modify fun c => { c with invited := c.invited.filter (· != key) })
  | .internal (.contactAddr key addr) => do
    for id in (← get).chats.keys do
      let _ ← withChatE id (Chat.onContactAddr key addr)
  | .internal (.contactPacket contact .group data) => do
    let some pkt := (Wire.codec (β := β) (α := ContactPacket β)).decode data | return
    match pkt with
    | .invite inv name =>
      let taken ← if ((← get).activeChat? inv.chatId).isSome then
          (·.getD false) <$> withChatE inv.chatId (Chat.handleInvite contact inv.inviter)
        else pure false
      -- `Session` already reserved one unit of window for this reliable packet.
      if !taken then Handler.tell (.invite contact inv name)
    | .accepted chatId peer =>
      let _ ← withChatE chatId (Chat.handleContactAccepted contact peer)
    | .confirmed chatId peer relays =>
      let _ ← withChatE chatId (Chat.handleContactConfirmed contact peer relays)
    | .probe salt digest proof =>
      for id in (← get).chats.keys do
        let _ ← withChatE id (Chat.handleProbe contact salt digest proof)
    | .probeResponse chatId peer relays =>
      let _ ← withChatE chatId (Chat.handleContactProbeResponse contact peer relays)
  | _ => pure ()

@[nospecialize] private def handleEvent : (Below β).Event → LayerH β σ (Event β) Unit
  | .inl ev => handleOverlay ev
  | .inr (.inl ev) => nomatch ev
  | .inr (.inr (.inl ev)) => handleRendezvous ev
  | .inr (.inr (.inr ev)) => handleMessaging ev

def wantsEvent : (Below β).Event → Bool
  | .inl (.datagram .group ..)
  | .inl (.groupRelayed ..)
  | .inl (.groupPeerRoute ..)
  | .inl (.groupPeerWritable ..)
  | .inl (.selfAddr ..)
  | .inl (.groupRelays ..) => true
  | .inr (.inl ev) => nomatch ev
  | .inr (.inr (.inl (.groupAnnounces ..))) => true
  | .inr (.inr (.inr (.client (.contactConnection ..))))
  | .inr (.inr (.inr (.internal (.contactRemoved ..))))
  | .inr (.inr (.inr (.internal (.contactAddr ..))))
  | .inr (.inr (.inr (.internal (.contactPacket _ .group _)))) => true
  | _ => false

@[nospecialize] private def handleTimer : LayerH β σ (Event β) Unit := do
  let now ← Handler.now
  for id in (← get).chats.eligible now do
    if ((← get).chats.get? id).any ((outerChatDeadlines β σ).isEligible now .step) then
      discard <| withChatE id Chat.handleTimer

@[nospecialize] private def handleDrain : LayerH β σ (Event β) Unit := do
  let ids := (← get).waitingChats.toArray
  for id in ids do
    if (← Handler.clientWindow) == 0 then break
    let _ ← withChatE id Chat.drainAhead

@[nospecialize] private def handleStop : LayerH β σ Empty Unit := do
  for (_, chat) in (← get).chats.toArray do
    discard <| runChat chat Chat.notifyStop

@[nospecialize] private def collectSizes (s : State β σ) : List Size :=
  let chats := s.chats.values
  let peers := chats.flatMap (·.peers.values)
  let perChat (count : Chat β σ → Nat) : Nat := chats.foldl (fun n c => max n (count c)) 0
  let perPeer (count : Peer β σ → Nat) : Nat := peers.foldl (fun n p => max n (count p)) 0
  let totalBytes := peers.foldl (init := 0) fun n p =>
    n + p.delivery.unackedBytes + p.delivery.aheadBytes + p.delivery.fragmentBytes
  let bounded (name : String) (count limit : Nat) (bytes : Option Nat := none) : Size :=
    { name, count, limit := some limit, bytes }
  let peerCap := min s.cfg.maxPeers maxPeersCap
  [ { name := "group.chats", count := chats.size, limit := none }
  , { name := "group.unread", count := s.unread.size, limit := none
      bytes := some (s.unread.foldl (fun n b => n + b.size) 0) }
  , bounded "group.peers" (perChat (·.peers.size)) peerCap
  , bounded "group.saved" (perChat (·.saved.size)) maxSavedPeers
  , bounded "group.members" (perChat (·.members.size)) maxMembers
  , bounded "group.timedOut" (perChat (·.timedOut.size)) maxSavedTimeouts
  , bounded "group.invited" (perChat (·.invited.size)) maxSavedInvites
  , bounded "group.introduced" (perChat (·.introduced.size)) maxIntroduced
  , bounded "group.strangers" (perChat (·.strangers.size)) maxStrangers
  , bounded "group.questions" (perChat (·.questions.size)) maxQuestions
  , bounded "group.kicked" (perChat (·.kicked.size)) maxKicked
  , bounded "group.returning" (perChat (·.returning.size)) maxReturning
  , bounded "group.pendingExited" (perChat (·.pendingExited.size)) peerCap
  , bounded "group.moderators" (perChat (·.moderation.moderators.size)) maxModerators
  , bounded "group.sanctions" (perChat (·.moderation.sanctions.size)) maxSanctions
  , bounded "group.peer.relays" (perPeer (·.relays.size)) maxPeerRelays
  , bounded "group.peer.ownRelays" (perPeer (·.ownRelays.size)) maxPeerRelays
  , bounded "group.peer.kicksPending" (perPeer (·.pending.kicks.size)) maxPendingKicks
  , bounded "group.delivery.unacked" (perPeer (·.delivery.unacked.size)) deliveryWindow
      (some (perPeer (·.delivery.unackedBytes)))
  , bounded "group.delivery.ahead" (perPeer (·.delivery.ahead.size)) deliveryWindow
      (some (perPeer (·.delivery.aheadBytes)))
  , bounded "group.delivery.fragmentBytes" (perPeer (·.delivery.fragmentBytes)) maxFragmentBuffer
  , { name := "group.delivery.totalBytes", count := totalBytes, limit := none
      bytes := some totalBytes } ]

def latest {β σ : Type} [WireBytes β] [Primitives β σ] (s : State β σ) : Option Time :=
  s.chats.latest

def earliest {β σ : Type} [WireBytes β] [Primitives β σ] (s : State β σ) : Option Time :=
  s.chats.earliest

/-- True when we hold packets back for `clientWindow`. -/
def isHolding {β σ : Type} [WireBytes β] [Primitives β σ] (s : State β σ) : Bool :=
  !s.waitingChats.isEmpty

/-- Construct the `Group` layer. -/
@[inline] def layer (β σ : Type) [WireBytes β] [Primitives β σ] :
    Layer β σ (interface β) (Below β) (State β σ) (Saved β) where
  call := handleCall
  handleEvent := handleEvent
  filter := wantsEvent
  handleTimer := handleTimer
  drain := handleDrain
  stop := handleStop
  latest := latest
  earliest := earliest
  buffered := isHolding
  save s _ :=
    { chats := s.chats.foldl (init := #[]) fun out _ c =>
        match c.toSaved with | some g => out.push g | none => out
      unread := s.unread }
  sizes := collectSizes
  status s now := s.chats.foldl (init := "") fun out _ c => out ++ c.statusLines now

end LayerImpl

end Tox.Group
