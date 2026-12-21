import Std.Data.TreeMap
import Std.Data.TreeSet
import Tox.Base.BoundedArray
import Tox.Base.Codec
import Tox.Base.Time
import Tox.Base.WireBytes
import Tox.Conference.Interface
import Tox.Conference.Wire
import Tox.Crypto.Key
import Tox.Crypto.Primitives
import Tox.Framework.Interface
import Tox.Framework.Program
import Tox.Framework.Timed
import Tox.Messaging.Interface
import Tox.Session.Interface

/-!
Types, state, and single-chat helpers for the `Conference` layer.

Each chat lives in a `TimerQueue` with two deadline kinds: freezing inactive remote
peers (60 s) and sending keep-alive pings while at least one session is online. A
chat that is alone, stopped, or has no online sessions schedules no ping wake-up.
-/

namespace Tox.Conference

open Crypto Framework

/-- Lower interfaces used by `Conference`. -/
abbrev Below (β : Type) [WireBytes β] : Interface :=
  Session.interface β ⊞ Messaging.internalInterface β

/-- Persistent peer state shared by active and offline peers. Offline peers hold
only a wall-clock `lastActiveUnix` so they can never be compared against the
monotonic offline clock. -/
structure PeerCore (β : Type) [WireBytes β] where
  number : UInt16
  key : PublicKey β .identity
  nodeId : PublicKey β .node
  lastActiveUnix : UnixTime
  /-- Most recent reliable sequence numbers and sub-kinds (newest first). -/
  recent : BoundedArray recentMessages (UInt32 × UInt8) := .empty
  name : ByteArray := .empty
  /-- True once the name came directly from the peer (not a peer list). -/
  nameFresh : Bool := false
  /-- Sliding window of seen unreliable sequence numbers ending at `unreliableTop`. -/
  unreliableTop : UInt16 := 0
  unreliableBottom : UInt16 := 0
  unreliableSeen : Bytes unreliableWindow := Bytes.zero unreliableWindow

/-- An active peer in a conference. -/
structure Member (β : Type) [WireBytes β] extends PeerCore β where
  /-- True once the node ID is fresh (not inherited from an offline entry). -/
  nodeIdFresh : Bool := true
  /-- Monotonic timestamp of the last accepted activity from this peer. -/
  lastActive : Time
  /-- True when a `messageNewPeer` broadcast is still pending for this peer. -/
  queueAnnounce : Bool := false
  /-- How far the window of seen unreliable numbers can move ahead now. -/
  unreliableBudget : TokenBucket := {}

/-- Monotonic deadline when an inactive remote member should be offline. -/
def Member.offlineAt [WireBytes β] (m : Member β) : Time :=
  m.lastActive + offlineTimeout.positive

/-- Build the active `Member` entry for our own node. -/
def mkSelfMember [WireBytes β] (number : UInt16) (key : PublicKey β .identity)
    (nodeId : PublicKey β .node) (name : ByteArray) (clock : Clock) : Member β :=
  { number, key, nodeId, name
    lastActive := clock.now
    lastActiveUnix := clock.unix
    nameFresh := true }

/-- An offline (disconnected) peer in a conference. -/
structure OfflinePeer (β : Type) [WireBytes β] extends PeerCore β where
  /-- True when a `dataRejoin` send was refused for lack of room. -/
  queueRejoin : Bool := false

/-- Bounded protocol sends pending on one session after a window refusal. -/
structure PendingSends where
  online : Bool := false
  peerQuery : Bool := false
  /-- Index of the next `directPeerResponse` chunk still to send. -/
  peersFrom : Option Nat := none
  directTitle : Bool := false
  introduced : Bool := false
  name : Bool := false
  title : Bool := false
  /-- Peer numbers waiting for a retried `messageNewPeer` on this session. -/
  announces : BoundedArray maxPeers UInt16 := .empty
  deriving DecidableEq, Repr

namespace PendingSends

def any (o : PendingSends) : Bool :=
  o.online || o.peerQuery || o.peersFrom.isSome || o.directTitle ||
    o.introduced || o.name || o.title || !o.announces.isEmpty

/-- Add or remove one peer number in the pending announcement list. -/
def setAnnounce (num : UInt16) (pending : Bool) (o : PendingSends) : PendingSends :=
  let others := o.announces.erase num
  { o with announces := if pending then (others.push num).1 else others }

end PendingSends

/-- Connection state of a conference session. Any live state carries the `Session`
session epoch, so an online session can never lack an epoch. -/
inductive SessionState where
  | connecting
  | sessionUp (epoch : Session.Epoch)
  | online (epoch : Session.Epoch) (remoteChat : UInt16)
  deriving DecidableEq, Repr

/-- A session held by one conference. Each entry owns one
`Session.Op.use .conference` reference. -/
structure PeerSession (β : Type) [WireBytes β] where
  peer : PublicKey β .identity
  /-- Last node ID observed for or passed to `Session` on this session. -/
  nodeId : Option (PublicKey β .node) := none
  state : SessionState := .connecting
  /-- True while this peer is a chosen ring neighbour. -/
  closest : Bool := false
  /-- True while we are introducing this peer. -/
  introducing : Bool := false
  /-- True while this peer is our introducer. -/
  introducer : Bool := false
  /-- Time when we last answered a peer query. -/
  answeredAt : Option Time := none
  /-- Protocol sends waiting for `Session.Event.window` on this session. -/
  pending : PendingSends := {}

namespace PeerSession

variable {β : Type} [WireBytes β]

def epoch (l : PeerSession β) : Option Session.Epoch :=
  match l.state with
  | .connecting => none
  | .sessionUp e | .online e _ => some e

def remoteChat? (l : PeerSession β) : Option UInt16 :=
  match l.state with
  | .online _ n => some n
  | _ => none

def sessionUp (l : PeerSession β) : Bool := l.epoch.isSome
def online (l : PeerSession β) : Bool := l.remoteChat?.isSome
def hasEpoch (l : PeerSession β) (epoch : Session.Epoch) : Bool := l.epoch == some epoch
def isOnlineAt (l : PeerSession β) (epoch : Session.Epoch) : Bool := l.online && l.hasEpoch epoch

end PeerSession

/-- An invite that we accepted. -/
structure AnsweredInvite (β : Type) [WireBytes β] where
  contact : PublicKey β .identity
  cookie : Cookie
  time : Time

/-- State of one conference. -/
structure Chat (β : Type) [WireBytes β] where
  id : Id
  selfId : PublicKey β .identity
  /-- True once our own peer number is known and we can send. -/
  connected : Bool
  /-- True after `stop` releases sessions. We keep `connected` and `peers` for save. -/
  stopped : Bool := false
  ownNumber : UInt16 := 0
  peers : BoundedArray maxPeers (Member β) := .empty
  offline : BoundedArray maxOfflineCap (OfflinePeer β) := .empty
  /-- Maximum number of offline peers kept for this chat, up to `maxOfflineCap`. -/
  offlineLimit : Nat := maxOffline
  sessions : BoundedArray maxSessions (PeerSession β) := .empty
  /-- True when the active peer list changed and ring sessions need updating. -/
  changed : Bool := false
  title : ByteArray := .empty
  /-- True if we don't know a newer title. Others can change it without us once we are alone. -/
  titleFresh : Bool := false
  /-- When we last sent the title or heard that it changed. A member that was silent since then can
  have missed it. -/
  titleAt : Option UnixTime := none
  /-- When to send the title again. -/
  titleDue : Option Time := none
  /-- The title before the last change. -/
  titleBefore : ByteArray := .empty
  /-- True if nobody sent a title after us. -/
  titleOurs : Bool := false
  /-- True if we have to send the title again after another one replaced it. Titles that arrive
  meanwhile don't change that. -/
  titleCrossed : Bool := false
  needSendName : Bool := false
  messageSequence : UInt32 := 0
  unreliableSequence : UInt16 := 0
  /-- Monotonic timestamp of the last accepted keep-alive ping. -/
  lastPing : Option Time := none
  /-- True when a due ping was refused on every online session and waits for room
  or a newly online session. -/
  pingWaitingWindow : Bool := false
  /-- The newest invite that we answered, until we are connected. We answer it again if the
  contact comes back. -/
  answered : Option (AnsweredInvite β) := none
  /-- Contacts that want to rejoin, but that we don't know as members. We invite them once we are
  connected and they are online. -/
  strangers : BoundedArray maxSessions (PublicKey β .identity) := .empty
  /-- Try these old neighbours after a restart or an outage. They expect us until this time. -/
  recalled : Option (Time × Array (PublicKey β .identity)) := none
  /-- Numbers of members that left, with their keys if we knew them, and the numbers of their last
  messages. Others may still send them to us. A member that comes back gets a new number, unless it
  has an old save file. -/
  left : BoundedArray maxLeft (UInt16 × Option (PublicKey β .identity) × UInt32) := .empty
  /-- Numbers of senders that we don't know. We have asked who they are. -/
  unknown : BoundedArray maxLeft UInt16 := .empty

/-- Timer kinds tracked per conference. `setOffline` precedes `ping` so expired
peers are removed before deciding whether a ping is still needed. -/
inductive TimerKind where
  | offlineExpiry
  | ping
  | title
  | recall
  deriving DecidableEq, Ord, Repr

/-- Ping window derived from the timestamp of the last accepted ping. -/
def pingIntervalAfter (last : Time) : Interval :=
  Interval.periodic last pingInterval pingSlack

/-- Pure deadline specification for a single conference. -/
def chatDeadlines (β : Type) [WireBytes β] : Deadlines (Chat β) TimerKind where
  kinds := [.offlineExpiry, .ping, .title, .recall]
  due
    | .offlineExpiry, g =>
      if !g.connected || g.stopped then none
      else
        let soonest := g.peers.foldl (init := none) fun acc p =>
          if p.key == g.selfId then acc
          else Time.earliest acc (some p.offlineAt)
        soonest.map Interval.at
    | .ping, g =>
      if !g.connected || g.stopped || !g.sessions.any (·.online) || g.pingWaitingWindow then none
      else g.lastPing.map pingIntervalAfter
    | .title, g =>
      if !g.connected || g.stopped || !g.sessions.any (·.online) then none
      else g.titleDue.map Interval.at
    | .recall, g =>
      if !g.connected || g.stopped then none else g.recalled.map fun (at_, _) => Interval.at at_

/-- State of the `Conference` layer. -/
structure State (β : Type) [WireBytes β] where
  selfId : PublicKey β .identity
  selfNode : PublicKey β .node
  selfName : ByteArray
  chats : TimerQueue UInt16 (Chat β) (chatDeadlines β) := .empty
  byId : Std.TreeMap Id UInt16 := {}
  /-- Contacts that want to rejoin a conference that we aren't in. -/
  rejoining : BoundedArray maxRejoining (PublicKey β .identity × Id) := .empty
  unread : Option ByteArray := none

private def setByte (b : Bytes n) (i : Nat) (v : UInt8) (h : i < n) : Bytes n :=
  have hi : i < b.data.size := by rw [b.size_eq]; exact h
  ⟨b.data.set i v hi, by
    change (b.data.data.set i v hi).size = n
    rw [Array.size_set]
    exact b.size_eq⟩

private def clearUnreliableSlots (seen : Bytes unreliableWindow) (base : Nat) : Nat → Bytes unreliableWindow
  | 0 => seen
  | k + 1 =>
    let idx := (base + k) % unreliableWindow
    clearUnreliableSlots (setByte seen idx 0 (Nat.mod_lt _ (by decide))) base k

def mapContactSendError : Messaging.SendError → ConferenceError
  | .unknownContact | .offline => .contactNotOnline
  | _ => .sendFailed

namespace PeerCore

variable {β : Type} [WireBytes β]

/-- Check whether a reliable message is new and record it. Older name and title
updates are rejected when a newer update of the same kind was already seen. Numbers only count
upwards, without wrap-around. -/
def isNew (peer : PeerCore β) (number : UInt32) (type : UInt8) : Option (PeerCore β) :=
  let replaces := type == messageName || type == messageTitle
  match slot replaces 0 peer.recent.toList with
  | some i =>
    if i ≥ recentMessages then none
    else
      let recent := BoundedArray.truncate (peer.recent.items.insertIdxIfInBounds i (number, type))
      some { peer with recent }
  | none => none
where
  slot (replaces : Bool) (i : Nat) : List (UInt32 × UInt8) → Option Nat
    | [] => some i
    | (n, k) :: rest =>
      if number > n then some i
      else if number == n || (replaces && type == k) then none
      else slot replaces (i + 1) rest

/-- Check whether an unreliable sequence number is new and record it in the sliding
window. Also returns how far the window moved ahead. -/
def isNewUnreliable (peer : PeerCore β) (number : UInt16) : Option (PeerCore β × Nat) :=
  let slot := number.toNat % unreliableWindow
  have hslot : slot < unreliableWindow := Nat.mod_lt _ (by decide)
  let window : UInt16 := (unreliableWindow - 1).toUInt16
  let mark (p : PeerCore β) : PeerCore β :=
    { p with unreliableSeen := setByte p.unreliableSeen slot 1 hslot }
  let restart (seen : Bytes unreliableWindow) : PeerCore β :=
    mark { peer with unreliableTop := number, unreliableBottom := number - window, unreliableSeen := seen }
  if peer.unreliableBottom == peer.unreliableTop then some (restart peer.unreliableSeen, 0)
  else if (number - peer.unreliableBottom).toNat < unreliableWindow then
    if peer.unreliableSeen.get slot hslot == 1 then none else some (mark peer, 0)
  else if (number - peer.unreliableBottom).toNat > unreliableAhead then none
  else
    let ahead := (number - peer.unreliableTop).toNat
    if ahead ≥ unreliableWindow then some (restart (Bytes.zero unreliableWindow), ahead)
    else
      let seen := clearUnreliableSlots peer.unreliableSeen peer.unreliableBottom.toNat ahead
      some (restart seen, ahead)

def toSavedPeer (p : PeerCore β) : SavedPeer β :=
  { key := p.key
    nodeId := p.nodeId
    number := p.number
    lastActive := p.lastActiveUnix
    name := p.name }

end PeerCore

/-- Keep the newest unique remote peers up to `min limit maxOfflineCap`. Both
`Chat.toSaved` and `restoreOffline` use this so saves round-trip consistently. -/
def selectSavedPeers [WireBytes β] (selfId : PublicKey β .identity) (ownNumber : UInt16)
    (limit : Nat) (saved : Array (SavedPeer β)) : Array (SavedPeer β) :=
  let cap := min limit maxOfflineCap
  let filtered := saved.toList.filter fun p => p.key != selfId && p.number != ownNumber
  let sorted := filtered.mergeSort fun a b => b.lastActive ≤ a.lastActive
  let (kept, _, _) := sorted.foldl
    (init := ((#[] : Array (SavedPeer β)),
              ({} : Std.TreeSet (PublicKey β .identity)),
              ({} : Std.TreeSet UInt16)))
    fun (acc, keys, nums) p =>
      if acc.size ≥ cap || keys.contains p.key || nums.contains p.number then
        (acc, keys, nums)
      else
        let entry := { p with name := p.name.extract 0 maxNameLength }
        (acc.push entry, keys.insert p.key, nums.insert p.number)
  kept

/-- Restore saved peers into the offline list, keeping up to `maxOfflineCap`
newest unique remote entries. -/
def restoreOffline [WireBytes β] (selfId : PublicKey β .identity) (ownNumber : UInt16)
    (saved : Array (SavedPeer β)) : BoundedArray maxOfflineCap (OfflinePeer β) :=
  let kept := selectSavedPeers selfId ownNumber maxOfflineCap saved
  BoundedArray.truncate <| kept.map fun p =>
    { number := p.number
      key := p.key
      nodeId := p.nodeId
      lastActiveUnix := p.lastActive
      name := p.name }

/-- Keep the `limit` newest peers. -/
private def trimOffline [WireBytes β] (limit : Nat) (offline : List (OfflinePeer β)) :
    BoundedArray maxOfflineCap (OfflinePeer β) :=
  let sorted := offline.mergeSort fun a b => b.lastActiveUnix ≤ a.lastActiveUnix
  BoundedArray.truncate (sorted.take limit).toArray

namespace Chat

section Pure

variable {β : Type} [WireBytes β]

def isActive (g : Chat β) : Bool :=
  g.connected && !g.stopped

def session? (g : Chat β) (key : PublicKey β .identity) : Option (PeerSession β) :=
  g.sessions.find? (·.peer == key)

/-- Check if we answered an invite of this contact in the current session. -/
def isAnswered (g : Chat β) (key : PublicKey β .identity) : Bool :=
  g.answered.any (·.contact == key) && (g.session? key).any (·.online)

def onlineSessions (g : Chat β) : Nat :=
  g.sessions.foldl (fun n l => if l.online then n + 1 else n) 0

def peer? (g : Chat β) (number : UInt16) : Option (Member β) :=
  g.peers.find? (·.number == number)

def offlinePeer? (g : Chat β) (number : UInt16) : Option (OfflinePeer β) :=
  g.offline.find? (·.number == number)

/-- Find an active or offline peer by number. -/
def anyPeer? (g : Chat β) (number : UInt16) : Option (PeerCore β) :=
  (g.peer? number).map (·.toPeerCore) <|> (g.offlinePeer? number).map (·.toPeerCore)

/-- Find an active or offline peer by key. -/
def known? (g : Chat β) (key : PublicKey β .identity) : Option (PeerCore β) :=
  (g.peers.find? (·.key == key)).map (·.toPeerCore)
    <|> (g.offline.find? (·.key == key)).map (·.toPeerCore)

def modifyPeer (g : Chat β) (number : UInt16) (f : Member β → Member β) : Chat β :=
  { g with peers := g.peers.map fun p => if p.number == number then f p else p }

def modifyOffline (g : Chat β) (key : PublicKey β .identity)
    (f : OfflinePeer β → OfflinePeer β) : Chat β :=
  { g with offline := g.offline.map fun p => if p.key == key then f p else p }

def modifySession (g : Chat β) (key : PublicKey β .identity)
    (f : PeerSession β → PeerSession β) : Chat β :=
  { g with sessions := g.sessions.map fun l => if l.peer == key then f l else l }

def modifyPending (g : Chat β) (key : PublicKey β .identity)
    (f : PendingSends → PendingSends) : Chat β :=
  g.modifySession key fun l => { l with pending := f l.pending }

/-- Update the offline peer limit (clamped to `maxOfflineCap`) and drop the oldest
excess entries. -/
def setMaxOffline (g : Chat β) (limit : Nat) : Chat β :=
  let limit := min limit maxOfflineCap
  { g with offlineLimit := limit, offline := trimOffline limit g.offline.toList }

private def nextMessageSequence (g : Chat β) : UInt32 :=
  max 1 (g.messageSequence + 1)

/-- Return the closest ring neighbours before and after `self`. -/
def closestTo {σ : Type} [Primitives β σ] (self : PublicKey β .identity)
    (others : List (PublicKey β .identity)) : Array (PublicKey β .identity) :=
  let before := (others.mergeSort fun a b =>
    PublicKey.ringDistance self a ≤ PublicKey.ringDistance self b).take closestPerSide
  let rest := others.filter (!before.contains ·)
  let after := (rest.mergeSort fun a b =>
    PublicKey.ringDistance a self ≤ PublicKey.ringDistance b self).take closestPerSide
  (before ++ after).toArray

/-- Return our neighbours, including those that we try to reach again. -/
def closest {σ : Type} [Primitives β σ] (g : Chat β) : Array (PublicKey β .identity) :=
  let recalled := g.offline.toList.filter fun p => g.recalled.any fun (_, keys) => keys.contains p.key
  closestTo g.selfId
    ((g.peers.toList.map (·.key)).filter (· != g.selfId) ++ recalled.map (·.key))

/-- Serialise a connected conference into its saved snapshot, including the
c-toxcore message-number offsets. -/
def toSaved (g : Chat β) : SavedConference β :=
  let all := g.peers.items.map (·.toPeerCore.toSavedPeer)
    ++ g.offline.items.map (·.toPeerCore.toSavedPeer)
  { id := g.id
    messageSequence := g.messageSequence + savedMessageOffset
    unreliableSequence := g.unreliableSequence + savedUnreliableOffset
    ownNumber := g.ownNumber
    title := g.title
    peers := selectSavedPeers g.selfId g.ownNumber maxOfflineCap all }

end Pure

section QuietOps

variable {β σ ε st : Type} [WireBytes β]

abbrev Q (β σ : Type) [WireBytes β] (ε st α : Type) :=
  Handler β σ (Below β) ε st α

/-- Send a packet about the conference that has the number `remoteChat` at the peer. -/
private def sendFrame (to : PublicKey β .identity) (type : UInt8) (remoteChat : UInt16)
    (body : β) : Q β σ ε st (Except Session.Refused UInt32) :=
  Handler.ask (Session.Op.send to .unpaced type (Wire.encode (ChatFrame.mk remoteChat body)))

private def sendOrQueue (g : Chat β) (to : PublicKey β .identity) (type : UInt8) (payload : β)
    (mark : Bool → PendingSends → PendingSends) : Q β σ ε st (Chat β × Bool) := do
  let pending ← match ← Handler.ask (Session.Op.send to .unpaced type payload) with
    | .ok _ => pure false
    | .error err => pure err.waitsForWindow
  return (g.modifyPending to (mark pending), pending)

private def sendDirectOrQueue (g : Chat β) (to : PublicKey β .identity) (msg : Direct β)
    (mark : Bool → PendingSends → PendingSends) : Q β σ ε st (Chat β × Bool) := do
  let some remoteChat := (g.session? to).bind (·.remoteChat?) | return (g, false)
  let frame : ChatFrame β := ⟨remoteChat, Wire.encode msg⟩
  g.sendOrQueue to dataDirect (Wire.encode frame) mark

def sendOnline (g : Chat β) (to : PublicKey β .identity) (localChat : UInt16) :
    Q β σ ε st (Chat β) :=
  (·.1) <$> g.sendOrQueue to dataOnline (Wire.encode (Online.mk localChat g.id))
    fun b o => { o with online := b }

def sendPeerQuery (g : Chat β) (to : PublicKey β .identity) : Q β σ ε st (Chat β) :=
  (·.1) <$> g.sendDirectOrQueue to .peerQuery fun b o => { o with peerQuery := b }

/-- Broadcast a message to every online session. Advances `messageSequence` (skipping
0) only when at least one session accepts the packet. Returns the updated chat,
whether any session accepted, and whether any session refused for lack of room.
`mark` records window refusals on partial success. If no session accepts, the caller
sends to all of them again. We don't need the flags then. -/
def broadcastMessage (g : Chat β) (body : MessageBody β)
    (mark : Bool → PendingSends → PendingSends := fun _ pending => pending) :
    Q β σ ε st (Chat β × Bool × Bool) := do
  if !g.isActive || g.onlineSessions == 0 then return (g, false, false)
  let number := g.nextMessageSequence
  let raw : β := Wire.encode (Message.mk g.ownNumber number body)
  let mut sent := false
  let mut refused := #[]
  for session in g.sessions.items do
    let some remoteChat := session.remoteChat? | continue
    match ← sendFrame session.peer dataMessage remoteChat raw with
    | .ok _ => sent := true
    | .error err => if err.waitsForWindow then refused := refused.push session.peer
  let waiting := if sent then refused else #[]
  let sessions := g.sessions.map fun l =>
    { l with pending := mark (waiting.contains l.peer) l.pending }
  let messageSequence := if sent then number else g.messageSequence
  return ({ g with messageSequence, sessions }, sent, !refused.isEmpty)

/-- Broadcast a message to every online session, returning whether at least one
session accepted it. -/
def sendMessage (g : Chat β) (body : MessageBody β) : Q β σ ε st (Chat β × Bool) := do
  let (g, sent, _) ← g.broadcastMessage body
  return (g, sent)

/-- Send a state message to one online session and update its pending flag. Advances
`messageSequence` only when that session accepts the packet. -/
private def sendMessageTo (g : Chat β) (to : PublicKey β .identity)
    (body : MessageBody β) (mark : Bool → PendingSends → PendingSends) :
    Q β σ ε st (Chat β) := do
  if !g.isActive then return g
  let some remoteChat := (g.session? to).bind (·.remoteChat?) | return g
  let number := g.nextMessageSequence
  match ← sendFrame to dataMessage remoteChat (Wire.encode (Message.mk g.ownNumber number body)) with
  | .ok _ => return { g with messageSequence := number }.modifyPending to (mark false)
  | .error err => return g.modifyPending to (mark err.waitsForWindow)

/-- Broadcast pending `messageNewPeer` announcements. If some sessions accept and
others refuse for lack of room, we record the peer number on each refusing session
and clear `queueAnnounce`. -/
private def flushAnnounces (g : Chat β) : Q β σ ε st (Chat β) := do
  if !g.isActive || g.onlineSessions == 0 then return g
  let mut g := g
  for p in g.peers.items.filter (·.queueAnnounce) do
    let (next, sent, windowRefused) ← g.broadcastMessage
      (.newPeer ⟨p.number, p.key, p.nodeId⟩) (PendingSends.setAnnounce p.number)
    g := next
    if !sent && windowRefused then break
    g := g.modifyPeer p.number ({ · with queueAnnounce := false })
  return g

/-- Retry `messageNewPeer` announcements pending to one session after a partial
broadcast refusal. -/
private def flushSessionAnnounces (g : Chat β) (to : PublicKey β .identity) :
    Q β σ ε st (Chat β) := do
  let some session := g.session? to | return g
  if !g.isActive || !session.online then return g
  let mut g := g
  for num in session.pending.announces.items do
    match g.peer? num with
    | none =>
      g := g.modifyPending to (PendingSends.setAnnounce num false)
    | some p =>
      g ← g.sendMessageTo to (.newPeer ⟨p.number, p.key, p.nodeId⟩)
        (PendingSends.setAnnounce num)
      if (g.session? to).any (·.pending.announces.contains num) then
        break
  return g

/-- Send the title to all members. Returns `false` if no session accepted it. -/
def sendTitle (g : Chat β) : Q β σ ε st (Chat β × Bool) := do
  let (g, sent, _) ← g.broadcastMessage (.title g.title) fun refused o => { o with title := refused }
  if !sent then return (g, false)
  let titleAt ← Handler.unix
  return ({ g with
    titleFresh := true, titleAt := some titleAt, titleDue := none, titleOurs := true
    titleCrossed := false }, true)

/-- Send the title again. If every online session refuses, we try once more later. -/
def titleNow (g : Chat β) : Q β σ ε st (Chat β) := do
  let (g, sent) ← g.sendTitle
  if sent then return g
  return { g with titleDue := some ((← Handler.now) + pingInterval) }

/-- Send the title at a random time within `pingInterval` from `start`. If another member is
faster, we don't have to. When two parts of a conference have a new title each, the first one
decides. -/
private def planTitle [Primitives β σ] (g : Chat β) (start : Time) : Q β σ ε st (Chat β) := do
  let delay := (← Handler.randBelow pingInterval.toMillis) + 1
  return { g with titleDue := some (start + Duration.millis delay) }

/-- Send the title again if a member was silent since the last time. If we were alone, the others can
have a newer one, and this member may tell us before we send ours. -/
def remindTitle [Primitives β σ] (g : Chat β) (key : PublicKey β .identity) :
    Q β σ ε st (Chat β) := do
  let heard := (g.known? key).map (·.lastActiveUnix)
  if !g.titleAt.any fun sent => heard.all (· ≤ sent) then return g
  if g.titleDue.isSome then return g
  g.planTitle (← Handler.now)

/-- Check if a member that tells us this title missed the last change. -/
def missedTitle (g : Chat β) (title : ByteArray) : Bool :=
  g.titleAt.isSome && g.titleBefore == title && g.title != title

/-- A member that is sure about the title tells it right after the peer list. If nothing comes and
we aren't sure either, one of us has to decide. -/
def expectTitle [Primitives β σ] (g : Chat β) : Q β σ ε st (Chat β) := do
  if g.titleFresh || g.title.isEmpty || g.titleDue.isSome then return g
  g.planTitle ((← Handler.now) + answerTimeout)

/-- Send the title again for a newcomer. It can have an old one from another member. -/
def tellTitle [Primitives β σ] (g : Chat β) : Q β σ ε st (Chat β) := do
  if !g.titleFresh || g.title.isEmpty || g.titleDue.isSome then return g
  g.planTitle (← Handler.now)

/-- Send a ping immediately. Records `lastPing` on success, or waits for room
without arming a retry timer when every online session refuses. The ping carries our name. A
member that was away for less than a minute can have missed it, and nobody notices that. -/
def pingNow (g : Chat β) : Q β σ ε st (Chat β) := do
  if !g.isActive || g.onlineSessions == 0 then return g
  let now ← Handler.now
  let name := (g.peers.find? (·.key == g.selfId)).elim .empty (·.name)
  let (g, sent) ← g.sendMessage (if name.isEmpty then .ping else .name name)
  if sent then return { g with lastPing := some now, pingWaitingWindow := false }
  else return { g with pingWaitingWindow := true }

/-- Send a ping when none has gone out yet, when `chatDeadlines` marks `.ping`
eligible, or when `retryWaiting` permits retrying a refused ping. -/
private def pingIfDue (g : Chat β) (retryWaiting : Bool := false) : Q β σ ε st (Chat β) := do
  if !g.isActive || g.onlineSessions == 0 then return g
  if g.pingWaitingWindow then
    if retryWaiting then return ← g.pingNow else return g
  let now ← Handler.now
  if g.lastPing.isNone || (chatDeadlines β).isEligible now .ping g then
    g.pingNow
  else return g

/-- Send a pending local name across online sessions. Clears `needSendName` when at
least one session accepts, and marks `pending.name` on any session that refused for lack
of room. -/
def flushName (g : Chat β) (selfName : ByteArray) : Q β σ ε st (Chat β) := do
  if !g.isActive || !g.needSendName || g.onlineSessions == 0 then return g
  let (g, sent, _) ← g.broadcastMessage (.name selfName) fun refused o => { o with name := refused }
  return if sent then { g with needSendName := false } else g

/-- Remove the session with `key` and release its `Session` reference. Returns `true`
when `Session` closed the underlying connection. -/
def removeSession (g : Chat β) (key : PublicKey β .identity) : Q β σ ε st (Chat β × Bool) := do
  if (g.session? key).isNone then return (g, false)
  let closed ← Handler.ask (Session.Op.release .conference key)
  return ({ g with sessions := g.sessions.filter (·.peer != key) }, closed)

/-- Release every session. -/
def releaseSessions (g : Chat β) : Q β σ ε st (Chat β) := do
  for session in g.sessions.items do
    discard <| Handler.ask (Session.Op.release .conference session.peer)
  return { g with sessions := .empty, pingWaitingWindow := false }

/-- Broadcast our exit message if active and release every session. -/
def exitAndRelease (g : Chat β) (permanent : Bool) : Q β σ ε st (Chat β) := do
  let body := if permanent then MessageBody.peerLeave g.ownNumber else .peerOffline g.ownNumber
  let g ← if g.isActive then (·.1) <$> g.sendMessage body else pure g
  g.releaseSessions

/-- Drop non-neighbour sessions to keep `freeSessions` slots open, preferring offline
sessions and leaving `keep` intact. -/
private def cleanSessions (g : Chat β) (keep : Option (PublicKey β .identity) := none) :
    Q β σ ε st (Chat β) := do
  let mut g := g
  for _ in [0:freeSessions] do
    if g.sessions.size + freeSessions ≤ maxSessions then break
    let eligible (l : PeerSession β) : Bool := !l.closest && some l.peer != keep
    let some spare :=
      g.sessions.find? (fun l => eligible l && !l.online) <|> g.sessions.find? eligible | break
    g := (← g.removeSession spare.peer).1
  return g

/-- Add or update a peer session using `reason`. If `requireEpoch` is set, we
reject the update when the live session does not match that epoch. Returns whether
there is a session now. -/
def addSession (g : Chat β) (key : PublicKey β .identity) (nodeId : Option (PublicKey β .node))
    (reason : PeerSession β → PeerSession β) (requireEpoch : Option Session.Epoch := none) :
    Q β σ ε st (Chat β × Bool) := do
  if key == g.selfId then return (g, false)
  if let some session := g.session? key then
    if requireEpoch.any (!session.hasEpoch ·) then return (g, false)
    let mut next := session
    if let some newNode := nodeId.filter (some · != session.nodeId) then
      next := { session with nodeId := some newNode }
      if !session.sessionUp then
        -- Forward the node ID via `use` and release the extra reference at
        -- once so this session still owns exactly one reference in `Session`.
        let conn ← Handler.ask (Session.Op.use .conference key (some newNode))
        discard <| Handler.ask (Session.Op.release .conference key)
        if let some info := conn.session then
          next := { session with nodeId := some info.node, state := .sessionUp info.epoch }
    let updated := reason next
    return (g.modifySession key fun _ => updated, true)
  if g.sessions.isFull && g.sessions.all (·.closest) then return (g, false)
  let conn ← Handler.ask <|
    Session.Op.use .conference key (if requireEpoch.isSome then none else nodeId)
  if requireEpoch.isSome && conn.session.map (·.epoch) != requireEpoch then
    discard <| Handler.ask (Session.Op.release .conference key)
    return (g, false)
  let g ← if g.sessions.isFull then g.cleanSessions else pure g
  let state := conn.session.elim SessionState.connecting (.sessionUp ·.epoch)
  let nodeId := conn.session.map (·.node) <|> nodeId
  match g.sessions.push (reason { peer := key, nodeId, state }) with
  | (sessions, none) =>
    return (← cleanSessions { g with sessions } (some key), true)
  | (_, some _) =>
    discard <| Handler.ask (Session.Op.release .conference key)
    return (g, false)

/-- Remove a session when no reason remains to keep it open. -/
def dropIfUnused (g : Chat β) (key : PublicKey β .identity) : Q β σ ε st (Chat β) := do
  let some session := g.session? key | return g
  if session.closest || session.introducing || session.introducer || session.pending.introduced then return g
  return (← g.removeSession key).1

/-- Send `directIntroduced` if online, keeping the session open while waiting for
room after a refusal. -/
def sendIntroduced (g : Chat β) (key : PublicKey β .identity) : Q β σ ε st (Chat β) := do
  let some session := g.session? key | return g
  let (g, pending) ← if session.online then
      g.sendDirectOrQueue key .introduced fun b o => { o with introduced := b }
    else
      pure (g.modifyPending key ({ · with introduced := false }), false)
  if pending then return g else g.dropIfUnused key

/-- Clear the introducer flag for a peer and notify it when online. -/
def dropIntroducer (g : Chat β) (key : PublicKey β .identity) : Q β σ ε st (Chat β) := do
  if !(g.session? key).any (·.introducer) then return g
  (g.modifySession key ({ · with introducer := false })).sendIntroduced key

/-- Send a rejoin request to an already-connected peer. Opens an introducer session
only when `Session` accepts the packet, and records `queueRejoin` on a window refusal. -/
def tryRejoin (g : Chat β) (key : PublicKey β .identity) : Q β σ ε st (Chat β) := do
  let payload := (rejoinCodec (β := β)).encode g.id
  match ← Handler.ask (Session.Op.send key .unpaced dataRejoin payload) with
  | .ok _ =>
    let g := g.modifyOffline key ({ · with queueRejoin := false })
    return (← g.addSession key none fun l =>
      { l with introducer := true, pending := { l.pending with introduced := false } }).1
  | .error err =>
    return g.modifyOffline key ({ · with queueRejoin := err.waitsForWindow })

/-- Update ring neighbour sessions to match the current active peer list. -/
private def connectClosest [Primitives β σ] (g : Chat β) (localChat : UInt16)
    (skipOnline : Option (PublicKey β .identity) := none) : Q β σ ε st (Chat β) := do
  if !g.isActive || !g.changed then return g
  let wanted := g.closest
  let mut g := { g with changed := false }
  for key in g.sessions.items.map (·.peer) do
    if !wanted.contains key then
      g ← (g.modifySession key ({ · with closest := false })).dropIfUnused key
  for key in wanted do
    let nodeId := (g.known? key).map (·.nodeId)
    g := (← g.addSession key nodeId ({ · with closest := true })).1
    if some key != skipOnline && (g.session? key).any fun l => l.sessionUp && !l.online then
      g ← g.sendOnline key localChat
  return g

/-- Reconcile ring sessions, title freshness, pending state sends, and (optionally)
the ping schedule after a chat state transition. -/
def finish [Primitives β σ] (g : Chat β) (localChat : UInt16) (selfName : ByteArray)
    (skipOnline : Option (PublicKey β .identity) := none) (checkPing : Bool := true)
    (retryWaiting : Bool := false) : Q β σ ε st (Chat β) := do
  if !g.isActive then return g
  let mut g ← g.connectClosest localChat skipOnline
  if g.onlineSessions == 0 then return { g with pingWaitingWindow := false }
  if retryWaiting then g ← g.flushAnnounces
  g ← g.flushName selfName
  if checkPing then g.pingIfDue retryWaiting else return g

/-- Forward a raw message body to all online sessions, skipping `except`. Refused
relays are dropped rather than queued behind a slow peer. -/
def relay (g : Chat β) (rawBody : β) (except : Option (PublicKey β .identity)) :
    Q β σ ε st Unit := do
  for session in g.sessions.items do
    if some session.peer != except then
      if let some remoteChat := session.remoteChat? then
        discard <| sendFrame session.peer dataMessage remoteChat rawBody

/-- Forward a raw unreliable body to all non-neighbour online sessions plus one ring
neighbour on each side. Returns `true` if at least one send succeeded. -/
def relayUnreliable [Primitives β σ] (g : Chat β) (rawBody : β)
    (except : Option (PublicKey β .identity)) : Q β σ ε st Bool := do
  let (neighbours, others) :=
    (g.sessions.toList.filter fun l => l.online && some l.peer != except).partition (·.closest)
  let sorted := neighbours.mergeSort fun a b =>
    PublicKey.ringDistance g.selfId a.peer ≤ PublicKey.ringDistance g.selfId b.peer
  let chosen := others ++ sorted.take 1 ++ (sorted.drop 1).getLast?.toList
  let mut sent := false
  for session in chosen do
    if let some remoteChat := session.remoteChat? then
      let frame : ChatFrame β := ⟨remoteChat, rawBody⟩
      let res ← Handler.ask (Session.Op.sendUnreliable session.peer dataUnreliable (Wire.encode frame))
      if res.isOk then sent := true
  return sent

/-- Send the current non-empty title directly to one online session. -/
def sendDirectTitle (g : Chat β) (to : PublicKey β .identity) : Q β σ ε st (Chat β) := do
  if g.title.isEmpty then return g.modifyPending to ({ · with directTitle := false })
  (·.1) <$> g.sendDirectOrQueue to (.title g.title) fun b o => { o with directTitle := b }

/-- Send active peer-list chunks starting at `start`, followed by the current
non-empty title. Stops and records the next chunk index on a window refusal. -/
def sendPeersFrom (g : Chat β) (to : PublicKey β .identity) (start : Nat)
    (withTitle : Bool := true) : Q β σ ε st (Chat β) := do
  let some remoteChat := (g.session? to).bind (·.remoteChat?) | return g
  let entries := g.peers.items.map fun p => PeerEntry.mk p.number p.key p.nodeId p.name
  let chunks := packPeerEntries entries
  for i in [start:chunks.size] do
    let some chunk := chunks[i]? | break
    if let .error err ← sendFrame to dataDirect remoteChat (Wire.encode (Direct.peerResponse chunk)) then
      let retry := err.waitsForWindow
      return g.modifyPending to ({ · with
        peersFrom := if retry then some i else none
        directTitle := retry && withTitle && !g.title.isEmpty })
  let g := g.modifyPending to ({ · with peersFrom := none })
  if withTitle then g.sendDirectTitle to else return g

/-- Answer a peer query. We only tell a title that we are sure about, because c-toxcore believes
us even if it has set a new one. -/
def answerPeerQuery (g : Chat β) (to : PublicKey β .identity) : Q β σ ε st (Chat β) :=
  g.sendPeersFrom to 0 (withTitle := g.titleFresh)

/-- Retry pending protocol sends on `key`, plus chat-wide sends waiting for room
when `key` is online. -/
def flushSession (g : Chat β) (key : PublicKey β .identity) (localChat : UInt16)
    (selfName : ByteArray) : Q β σ ε st (Chat β) := do
  let some session := g.session? key | return g
  if !session.sessionUp then return g
  let mut g := g
  if session.pending.online then
    g ← g.sendOnline key localChat
  let some session := g.session? key | return g
  if !session.online then return g
  if session.pending.peerQuery then
    g ← g.sendPeerQuery key
  if let some session := g.session? key then
    if let some start := session.pending.peersFrom then
      g ← g.sendPeersFrom key start (withTitle := session.pending.directTitle)
    else if session.pending.directTitle then
      g ← g.sendDirectTitle key
  if g.isActive then
    g ← g.flushAnnounces
    g ← g.flushSessionAnnounces key
    if g.needSendName then
      g ← g.flushName selfName
    else if (g.session? key).any (·.pending.name) then
      g ← g.sendMessageTo key (.name selfName) fun b o => { o with name := b }
    if (g.session? key).any (·.pending.title) then
      if g.title.isEmpty then
        g := g.modifyPending key ({ · with title := false })
      else
        g ← g.sendMessageTo key (.title g.title) fun b o => { o with title := b }
    if g.pingWaitingWindow then
      g ← g.pingNow
  if (g.session? key).any (·.pending.introduced) then
    g ← g.sendIntroduced key
  return g

/-- Open or update a session after an invite exchange. We only mark it online when
the session already has an epoch. -/
def openInviteSession [Primitives β σ] (g : Chat β) (localChat : UInt16)
    (peer : PublicKey β .identity) (nodeId : Option (PublicKey β .node))
    (remoteChat : UInt16) (introducer introducing sendPeers : Bool)
    (selfName : ByteArray) : Q β σ ε st (Chat β) := do
  let prevRemote := (g.session? peer).bind (·.remoteChat?)
  let (g, added) ← g.addSession peer nodeId fun l =>
    { l with
      introducer := l.introducer || introducer
      introducing := l.introducing || introducing
      pending := { l.pending with introduced := l.pending.introduced && !introducer } }
  let mut g := g
  if added then
    g := g.modifySession peer fun l =>
      { l with state := l.epoch.elim l.state (.online · remoteChat) }
    -- `Node.step` delivers `Session` events before `Messaging` events. A peer
    -- query sent right after packet 96 may have been dropped, so we send our
    -- peer list whenever this session was not already online for `remoteChat`.
    if sendPeers && prevRemote != some remoteChat then
      -- A newcomer doesn't have any title yet.
      g ← if introducer then g.answerPeerQuery peer else g.sendPeersFrom peer 0
    if introducer then
      g ← g.sendPeerQuery peer
  g.finish localChat selfName (retryWaiting := true)

/-- Invite a contact. A member answers without asking its user. -/
def sendInvite (g : Chat β) (localChat : UInt16) (contact : PublicKey β .identity) :
    Q β σ ε st (Except Messaging.SendError Unit) :=
  Handler.ask (Messaging.InternalOp.sendContactPacket contact .conferenceInvite
    (Wire.encode (Invite.new ⟨localChat, g.id⟩)))

/-- Invite a contact that wants to rejoin, to learn its number. We don't know it as a member if
one of us left and came back while the other one was away. -/
def inviteStranger (g : Chat β) (localChat : UInt16) (contact : PublicKey β .identity) :
    Q β σ ε st (Chat β) := do
  let strangers := g.strangers.erase contact
  if !g.connected then return { g with strangers := (strangers.push contact).1 }
  if (g.known? contact).isSome then return { g with strangers }
  match ← g.sendInvite localChat contact with
  | .error .offline => return { g with strangers := (strangers.push contact).1 }
  | _ => return { g with strangers }

/-- Reply to an invite through `Messaging` and use the contact as introducer. -/
def answerInvite [Primitives β σ] (g : Chat β) (localChat : UInt16)
    (contact : PublicKey β .identity) (cookie : Cookie) (selfName : ByteArray) :
    Q β σ ε st (Except ConferenceError (Chat β)) := do
  let reply : Invite :=
    if g.connected then .member localChat cookie g.ownNumber
    else .accept localChat cookie
  let res ← Handler.ask
    (Messaging.InternalOp.sendContactPacket contact .conferenceInvite (Wire.encode reply))
  match res with
  | .error err => return .error (mapContactSendError err)
  | .ok () =>
    let now ← Handler.now
    let g := { g with answered := if g.connected then none else some ⟨contact, cookie, now⟩ }
    let g ← g.remindTitle contact
    let g ← g.openInviteSession localChat contact none cookie.chat
      (introducer := true) (introducing := g.connected) (sendPeers := false) selfName
    return .ok g

end QuietOps

section EventOps

variable {β σ : Type} [WireBytes β]

abbrev E (β σ : Type) [WireBytes β] (α : Type) :=
  Handler β σ (Below β) (Event β) (State β) α

/-- Remove an active peer and any session to it. Returns `true` when releasing the
session closed the underlying `Session` connection. -/
def deletePeer (g : Chat β) (peer : Member β) : E β σ (Chat β × Bool) := do
  let (g, closed) ← g.removeSession peer.key
  let sessions := g.sessions.map fun l =>
    { l with pending := l.pending.setAnnounce peer.number false }
  Handler.tell (.peersChanged g.id)
  let peers := g.peers.filter (·.number != peer.number)
  let g := { g with peers, sessions, changed := true }
  if peers.size > 1 then return (g, closed)
  -- We are alone. If we still had to send the title, all others can have missed it. If somebody was
  -- here after we sent it, the others have it. We take theirs when we come back.
  let hasHeard := g.titleAt.any fun sent => (peer.toPeerCore :: g.offline.toList.map (·.toPeerCore)).any
    (sent < ·.lastActiveUnix)
  let titleAt ←
    if g.titleFresh && g.titleDue.isSome then some <$> Handler.unix
    else pure (if hasHeard then none else g.titleAt)
  return ({ g with titleFresh := false, titleAt, titleDue := none, titleCrossed := false }, closed)

/-- Move an active remote peer into `offline`. Only attempts `tryRejoin` when the
peer still has a live connection after releasing this chat's session. -/
def setOffline (g : Chat β) (localChat : UInt16) (peer : Member β) : E β σ (Chat β) := do
  if peer.key == g.selfId then return g
  let prevSession? := g.session? peer.key
  let (g, closed) ← g.deletePeer peer
  let stillOnline ← match prevSession? with
    | some session => pure (!closed && session.sessionUp)
    | none => do
      let s ← get
      let inOther := s.chats.foldl (init := false) fun acc otherChat other =>
        acc || (otherChat != localChat && (other.session? peer.key).any (·.sessionUp))
      if inOther then pure true
      else Handler.ask (Messaging.InternalOp.isContactOnline peer.key)
  let others := g.offline.toList.filter fun p => p.key != peer.key && p.number != peer.number
  -- We can miss a new name from now on.
  let lost : OfflinePeer β := { toPeerCore := { peer.toPeerCore with nameFresh := false } }
  let offline := trimOffline g.offlineLimit (lost :: others)
  let g := { g with offline }
  if stillOnline then g.tryRejoin peer.key else pure g

/-- Mark a peer active by number, thawing from `offline` only when `peers` has
room below `maxPeers`. Returns whether the peer is active now. -/
def noteActive [Primitives β σ] (g : Chat β) (number : UInt16) : E β σ (Chat β × Bool) := do
  let clock ← Handler.clock
  if (g.peer? number).isSome then
    let active := g.modifyPeer number
      ({ · with lastActive := clock.now, lastActiveUnix := clock.unix })
    return (active, true)
  let some peer := g.offlinePeer? number | return (g, false)
  let g ← g.remindTitle peer.key
  let thawed : Member β :=
    { peer.toPeerCore with
      nodeIdFresh := false
      lastActive := clock.now
      lastActiveUnix := clock.unix }
  let (peers, none) := g.peers.push thawed | return (g, false)
  Handler.tell (.peersChanged g.id)
  let offline := g.offline.filter (·.number != number)
  return ({ g with peers, offline, changed := true, needSendName := true }, true)

/-- Add or update a peer entry. Checks key equality before thawing an offline peer
or updating an active entry. Returns whether the peer is active now. -/
def addPeer [Primitives β σ] (g : Chat β) (selfNode : PublicKey β .node)
    (key : PublicKey β .identity)
    (nodeId : PublicKey β .node) (number : UInt16) (fresh : Bool) :
    E β σ (Chat β × Bool) := do
  let isSelf := key == g.selfId
  if g.connected && isSelf != (number == g.ownNumber) then return (g, false)
  let nodeId := if isSelf then selfNode else nodeId
  if let some peer := g.peer? number then
    if peer.key != key then return (g, false)
    let g ← if fresh then do
        let g ← g.remindTitle key
        (·.1) <$> g.noteActive number
      else pure g
    if !isSelf && !fresh && peer.nodeIdFresh then return (g, true)
    let g := g.modifyPeer number ({ · with nodeId, nodeIdFresh := true })
    return ({ g with changed := g.changed || (!isSelf && peer.nodeId != nodeId) }, true)
  if let some peer := g.offlinePeer? number then
    if peer.key != key then return (g, false)
    if !fresh then return (g.modifyOffline key ({ · with nodeId }), false)
    let (g, true) ← g.noteActive number | return (g, false)
    return (g.modifyPeer number ({ · with nodeId, nodeIdFresh := true }), true)
  if g.left.any fun (n, k, _) => n == number && k.all (· == key) then return (g, false)
  -- A list can be old. We only take a new number from it if we have heard from that number.
  if !fresh && !g.unknown.contains number && (g.known? key).any (!·.recent.isEmpty) then
    return (g, false)
  let g := { g with unknown := g.unknown.filter (· != number) }
  let g ← match g.peers.find? (·.key == key) with
    | some old => (·.1) <$> g.deletePeer old
    | none => pure g
  let clock ← Handler.clock
  let member : Member β :=
    { number, key, nodeId, lastActive := clock.now, lastActiveUnix := clock.unix }
  let (peers, none) := g.peers.push member | return (g, false)
  Handler.tell (.peersChanged g.id)
  let g := { g with peers, offline := g.offline.filter (·.key != key), changed := true }
  return (← g.tellTitle, true)

def setPeerName (g : Chat β) (peer : PeerCore β) (name : ByteArray) : E β σ (Chat β) := do
  if peer.key == g.selfId then return g
  if peer.name != name then Handler.tell (.peerName g.id peer.key name)
  return g.modifyPeer peer.number ({ · with name, nameFresh := true })

/-- Take a title from a message, or with `isNews := false` from the answer to a peer query. -/
def setChatTitle [Primitives β σ] (g : Chat β) (author : Option (PublicKey β .identity))
    (title : ByteArray) (isNews : Bool := true) : E β σ (Chat β) := do
  let replaced := isNews && g.titleOurs && g.title != title
  let titleDue := if g.titleCrossed then g.titleDue else none
  let g := { g with titleFresh := true, titleDue, titleOurs := false }
  if g.title == title then return g
  Handler.tell (.title g.id author title)
  let sessions := g.sessions.map fun l => { l with pending := { l.pending with title := false } }
  let titleAt ← if isNews then some <$> Handler.unix else pure none
  let g := { g with title, titleBefore := g.title, titleAt, sessions }
  -- If two members set a title at the same moment, each one gets the title of the other.
  if !replaced then return g
  { g with titleCrossed := true }.planTitle (← Handler.now)

private def offlineWhile (g : Chat β) (localChat : UInt16) (pred : Member β → Bool) :
    E β σ (Chat β) := do
  let mut g := g
  for peer in g.peers.items do
    if pred peer then g ← g.setOffline localChat peer
  return g

/-- Freeze all remote peers when no online session remains. -/
def checkDisconnected [Primitives β σ] (g : Chat β) (localChat : UInt16) : E β σ (Chat β) := do
  if g.onlineSessions != 0 || g.peers.size ≤ 1 then return g
  let recalled := some ((← Handler.now) + offlineTimeout, g.closest (σ := σ))
  { g with recalled }.offlineWhile localChat fun _ => true

/-- Freeze every remote peer with an elapsed inactivity timeout at `now`. -/
def offlineExpired (g : Chat β) (localChat : UInt16) (now : Time) : E β σ (Chat β) :=
  g.offlineWhile localChat fun p => p.offlineAt ≤ now

/-- Apply a decoded peer-list response. Entries are already length-validated by
`decodePeerEntries`, and still-offline peers are skipped without stopping. -/
def handlePeers [Primitives β σ] (g : Chat β) (selfNode : PublicKey β .node) (selfName : ByteArray)
    (raw : β) : E β σ (Chat β) := do
  let entries := decodePeerEntries raw
  let mut g := g
  for entry in entries.items do
    let (next, active) ← g.addPeer selfNode entry.key entry.nodeId entry.number false
    g := next
    if !active then
      -- Take the name, because the member is active for the sender.
      if !entry.name.isEmpty then
        g := g.modifyOffline entry.key ({ · with name := entry.name })
      continue
    if entry.key == g.selfId then
      if !g.connected then
        g := { g with
          ownNumber := entry.number, connected := true, needSendName := true, answered := none }
        g := g.modifyPeer entry.number ({ · with name := selfName, nameFresh := true })
        Handler.tell (.connected g.id)
    else if let some peer := (g.peer? entry.number).filter (!·.nameFresh) then
      if peer.name != entry.name && !entry.name.isEmpty then
        Handler.tell (.peerName g.id entry.key entry.name)
        g := g.modifyPeer entry.number ({ · with name := entry.name })
  return g

end EventOps

end Chat

namespace State

variable {β : Type} [WireBytes β]

def find? (s : State β) (id : Id) : Option UInt16 :=
  s.byId[id]?

def getChat? (s : State β) (id : Id) : Option (Chat β) :=
  (s.find? id).bind s.chats.get?

def putChat (s : State β) (chat : UInt16) (g : Chat β) : State β :=
  { s with
    chats := s.chats.insert chat g
    byId := s.byId.insert g.id chat }

def eraseChat (s : State β) (chat : UInt16) (id : Id) : State β :=
  { s with
    chats := s.chats.erase chat
    byId := s.byId.erase id }

/-- Get an unused number for a conference. We start with the first bytes of its ID, so that the
number stays the same after a restart. Contacts can still accept an old invite with this number. -/
def freeNumber (s : State β) (id : Id) : Option UInt16 :=
  go 0
where
  go (n : Nat) : Option UInt16 :=
    if n < 65536 then
      let k := id.prefix16 + n.toUInt16
      if s.chats.contains k then go (n + 1) else some k
    else none
  termination_by 65536 - n

end State

end Tox.Conference
