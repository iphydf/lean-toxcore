import Std.Data.TreeSet
import Tox.Base.BoundedArray
import Tox.Base.Codec
import Tox.Base.Time
import Tox.Base.WireBytes
import Tox.Crypto.Key
import Tox.Framework.Interface
import Tox.Framework.Metrics
import Tox.Framework.Program
import Tox.Framework.Timed
import Tox.Messaging.Interface
import Tox.Messaging.Files
import Tox.Net.Address
import Tox.Session.Interface
import Tox.Wire.Packet

/-!
Implementation of the `Messaging` layer on top of `Session`.

A contact is online once `Session` has an established session and the contact sends
an empty `dataOnline` (24) packet on that session's epoch. That confirms both
sides hold each other on their contact list.

Nothing polls when waiting for readiness. Contact-request retries, chunk requests
unlocked by a `call`, and removal notices for deleted online contacts are
scheduled through `TimerQueue`, `Timed`, and `SoloTimed`. Refused session sends wait
for `Session.Event.window` or `Session.Event.route`, and chunk requests held back for
`clientWindow` resume on `drain`.
-/

namespace Tox.Messaging

open Crypto Framework Net

/-- Reliable packet IDs exchanged between contacts (peer-enforced). -/
def dataContactRequest : UInt8 := 18
def dataOnline : UInt8 := 24
def dataOffline : UInt8 := 25
def dataName : UInt8 := 48
def dataStatusMessage : UInt8 := 49
def dataUserStatus : UInt8 := 50
def dataTyping : UInt8 := 51
def dataMessage : UInt8 := 64
def dataAction : UInt8 := 65

/-- Onion data packet ID used for contact requests (peer-enforced). -/
def onionContactRequest : UInt8 := Wire.PacketType.innerContactRequest

/-- Maximum number of recent contact-request senders kept for deduplication. -/
def maxRequestsFrom : Nat := 32

/-- Maximum unacknowledged outgoing message receipts kept per online contact. -/
def maxReceipts : Nat := 32768

/-- Maximum round-robin passes per `requestChunks` run, matching c-toxcore. -/
def maxChunkRounds : Nat := 128

/-- Initial delay before retrying an unanswered contact request. -/
def initialRequestTimeout : Duration := .seconds 5

/-- Upper bound on the exponential contact-request retry delay. -/
def maxRequestTimeout : Duration := .hours 1

/-- Delay used to wake after a `call` unlocks outgoing file chunk requests. -/
def chunkWakeDelay : Duration := .micros 1

/-- Wire format of a contact request payload: 4-byte nospam plus a 1..1016-byte
message (peer-enforced). -/
def contactRequestCodec {β : Type} [WireBytes β] : Codec β .toEnd (Nospam × β) :=
  (Codec.bytes 4 ×ᶜ Codec.rest).filterMap
    (fun (nospam, msg) =>
      let len := WireBytes.size msg
      if 1 ≤ len && len ≤ maxRecvContactRequestLength then some (nospam, msg)
      else none)
    id

/-- True when `kind` is a reliable packet type handled by `Messaging`. -/
def isHandledReliable (type : UInt8) : Bool :=
  type == dataContactRequest
    || type == dataOnline
    || type == dataOffline
    || type == dataName
    || type == dataStatusMessage
    || type == dataUserStatus
    || type == dataTyping
    || type == dataMessage
    || type == dataAction
    || type == dataFileOffer
    || type == dataFileControl
    || type == dataFileData
    || type == ContactPacketType.group.wireId
    || type == ContactPacketType.conferenceInvite.wireId
    || isAllowedReliableCustom type

/-- Active session held before a contact confirms with `dataOnline`. -/
structure PendingSession where
  epoch : Session.Epoch
  /-- Most recent transport seen for this session. -/
  route : Transport
  /-- True when an outgoing `dataOnline` packet was refused and awaits retry. -/
  onlinePending : Bool := false
  deriving DecidableEq, Repr

/-- Outgoing contact request for a contact not yet confirmed. -/
structure PendingRequest (β : Type) where
  message : β
  nospam : Nospam
  /-- Delay before retrying after a request is sent. -/
  timeout : Duration := initialRequestTimeout
  /-- Timestamp of the last sent request, or `none` when waiting to send. -/
  sentAt : Option Time := none
  /-- Timestamp of the last failed onion send attempt while `dataReady` is true. -/
  retryAt : Option Time := none
  /-- True once `Session` has reported onion data readiness for this contact. -/
  dataReady : Bool := false
  deriving DecidableEq

/-- State held only when a contact is confirmed online on a live session. -/
structure OnlineState where
  epoch : Session.Epoch
  /-- Last reported transport, retained across transient `route none` events. -/
  route : Transport
  /-- True when the contact is currently typing to us. -/
  typing : Bool := false
  /-- True when the reply `dataOnline` packet was refused and awaits retry. -/
  onlinePending : Bool := false
  nameSent : Bool := false
  statusMessageSent : Bool := false
  userStatusSent : Bool := false
  typingSent : Bool := false
  /-- Packet numbers of the unacknowledged outgoing messages by message ID. -/
  receipts : BoundedMap maxReceipts UInt32 UInt32 := .empty
  /-- Active file transfers scoped to this session epoch. -/
  files : Files := .empty
  /-- Wake-up scheduled from `call` to emit newly eligible chunk requests. -/
  nextChunkAt : Option Time := none
  /-- True when outgoing chunk requests stopped because `clientWindow` was 0. -/
  waitingClient : Bool := false
  /-- True when an unpaced client send was refused for lack of send room. -/
  wantsUnpacedWindow : Bool := false
  /-- True when a paced client send was refused for lack of send room. -/
  wantsPacedWindow : Bool := false

def OnlineState.hasPendingProfile (o : OnlineState) : Bool :=
  o.onlinePending || !o.nameSent || !o.statusMessageSent || !o.userStatusSent || !o.typingSent

/-- Lifecycle state of a contact. -/
inductive ContactStateData (β : Type) where
  /-- Pending contact request (`sentAt = none` is added, `some` is requested). -/
  | pending (req : PendingRequest β) (session : Option PendingSession)
  /-- Confirmed contact who is not currently online. -/
  | offline (session : Option PendingSession)
  /-- Confirmed contact who sent `dataOnline` on a live session. -/
  | online (state : OnlineState)

/-- Stored record for one contact. -/
structure Contact (β : Type) where
  state : ContactStateData β
  name : ByteArray := .empty
  statusMessage : ByteArray := .empty
  userStatus : UserStatus := .none
  lastSeen : Option UnixTime := none
  /-- True when the local user is typing to this contact. -/
  weType : Bool := false
  /-- Last message ID assigned to an outgoing message. -/
  messageId : UInt32 := 0
  /-- Next `FileId` counter preserved across disconnects. -/
  nextFileId : UInt64 := 1

namespace Contact

def contactState (f : Contact β) : ContactState :=
  match f.state with
  | .pending req _ => if req.sentAt.isSome then .requested else .added
  | .offline _ => .offline
  | .online o => .online o.route

def sessionEpoch? (f : Contact β) : Option Session.Epoch :=
  match f.state with
  | .pending _ (some sess) => some sess.epoch
  | .offline (some sess) => some sess.epoch
  | .online o => some o.epoch
  | _ => none

def isWaitingClient (f : Contact β) : Bool :=
  match f.state with
  | .online o => o.waitingClient
  | _ => false

def currentNextFileId (f : Contact β) : UInt64 :=
  match f.state with
  | .online o => max f.nextFileId o.files.nextId
  | _ => f.nextFileId

def toInfo {β : Type} [WireBytes β] (key : PublicKey β .identity) (f : Contact β)
    (unix : UnixTime) : ContactInfo β :=
  { key
    state := f.contactState
    name := f.name
    statusMessage := f.statusMessage
    userStatus := f.userStatus
    typing := match f.state with | .online o => o.typing | _ => false
    lastSeen := match f.state with | .online _ => some unix | _ => f.lastSeen }

end Contact

/-- Timer kinds owned by each contact in the `TimerQueue`. -/
inductive ContactTimer where
  | requestRetry
  | chunkRequest
  deriving DecidableEq, Repr

/-- Pure deadline specification for one contact. -/
def contactDeadlines (β : Type) : Deadlines (Contact β) ContactTimer where
  kinds := [.requestRetry, .chunkRequest]
  due kind f :=
    match kind, f.state with
    | .requestRetry, .pending req _ =>
      (req.sentAt <|> req.retryAt).map fun t => Interval.at (t + req.timeout)
    | .chunkRequest, .online o =>
      o.nextChunkAt.map Interval.at
    | _, _ => none

/-- State of the `Messaging` layer. It holds no secret keys. -/
structure State (β : Type) [WireBytes β] where
  selfId : PublicKey β .identity
  selfNode : PublicKey β .node
  nospam : Nospam
  name : ByteArray := .empty
  statusMessage : ByteArray := .empty
  userStatus : UserStatus := .none
  selfConnection : Option Transport := none
  contacts : TimerQueue (PublicKey β .identity) (Contact β) (contactDeadlines β) := .empty
  /-- Contacts currently holding back `fileChunkRequest` events for `clientWindow`. -/
  waitingContacts : Std.TreeSet (PublicKey β .identity) := {}
  /-- Recent contact-request senders, evicting the oldest entry when full. -/
  requestsFrom : BoundedArray maxRequestsFrom (PublicKey β .identity) := .empty
  /-- High-water `FileId` counter kept when contacts are deleted and re-added. -/
  nextFileId : UInt64 := 1
  /-- Deleted online contacts waiting for an internal `contactRemoved` event. -/
  pendingRemoved : Std.TreeSet (PublicKey β .identity) := {}
  /-- Wake-up time for emitting queued `contactRemoved` events. -/
  notifyAt : Option Time := none

/-- Layer-wide timer kinds for `Messaging`. -/
inductive SoloTimer where
  | notifyRemoved
  deriving DecidableEq, Repr

/-- Pure deadline specification for layer-wide `Messaging` timers. -/
def soloDeadlines (β : Type) [WireBytes β] : Deadlines (State β) SoloTimer where
  kinds := [.notifyRemoved]
  due
    | .notifyRemoved, s => s.notifyAt.map Interval.at

namespace State

variable {β : Type} [WireBytes β]

private def putContact (s : State β) (key : PublicKey β .identity) (f : Contact β) : State β :=
  { s with
    contacts := s.contacts.insert key f
    waitingContacts :=
      if f.isWaitingClient then s.waitingContacts.insert key
      else s.waitingContacts.erase key }

private def eraseContact (s : State β) (key : PublicKey β .identity) : State β :=
  { s with
    contacts := s.contacts.erase key
    waitingContacts := s.waitingContacts.erase key }

private def modifyContact (s : State β) (key : PublicKey β .identity)
    (change : Contact β → Contact β) : State β :=
  match s.contacts.get? key with
  | some f => s.putContact key (change f)
  | none => s

private def modifyOnline (s : State β) (key : PublicKey β .identity)
    (change : OnlineState → OnlineState) : State β :=
  s.modifyContact key fun f =>
    match f.state with
    | .online o => { f with state := .online (change o) }
    | _ => f

/-- Get an online contact and the state of the session. -/
private def online? (s : State β) (key : PublicKey β .identity) :
    Option (Contact β × OnlineState) := do
  let f ← s.contacts.get? key
  let .online o := f.state | none
  some (f, o)

private def isContactOnline (s : State β) (key : PublicKey β .identity) : Bool :=
  (s.online? key).isSome

private def onlineContacts (s : State β) : Array (PublicKey β .identity) :=
  s.contacts.foldl (init := #[]) fun acc key f =>
    if f.state matches .online _ then acc.push key else acc

/-- Check that schedule, waiting-contact, and file indices match stored state
(for tests). -/
def indexValid (s : State β) : Bool :=
  let (ok, waitCount) := s.contacts.foldl (init := (true, 0)) fun (ok, n) key f =>
    let w := f.isWaitingClient
    let filesOk := match f.state with | .online o => o.files.indexValid | _ => true
    (ok && filesOk && s.waitingContacts.contains key == w, if w then n + 1 else n)
  s.contacts.indexValid && ok && s.waitingContacts.size == waitCount
    && s.pendingRemoved.isEmpty == s.notifyAt.isNone

end State

section Helpers

variable {β σ ε : Type} [WireBytes β]

@[inline] private def singleByte (b : UInt8) : β :=
  WireBytes.push (WireBytes.emptyWithCapacity 1) b

@[inline] private def prependByte (b : UInt8) (payload : β) : β :=
  let head := WireBytes.push (WireBytes.emptyWithCapacity (1 + WireBytes.size payload)) b
  WireBytes.append head payload

private def mapRefused : Session.Refused → SendError
  | .unknown => .unknownContact
  | .notEstablished => .offline
  | .noRoute => .noRoute
  | .badType => .badType
  | .tooLarge => .tooLong
  | .windowFull | .paced | .notReady => .full

private def noteWindowWanted (key : PublicKey β .identity) (priority : Session.Priority) :
    Handler β σ (Session.interface β) ε (State β) Unit :=
  modify fun s => s.modifyOnline key fun o =>
    match priority with
    | .unpaced => { o with wantsUnpacedWindow := true }
    | .paced => { o with wantsPacedWindow := true }

private def sendUnpaced (key : PublicKey β .identity) (type : UInt8) (payload : β) :
    Handler β σ (Session.interface β) ε (State β) (Except Session.Refused UInt32) :=
  Handler.ask (Session.Op.send key .unpaced type payload)

private def sendClient (key : PublicKey β .identity) (priority : Session.Priority)
    (type : UInt8) (payload : β) :
    Handler β σ (Session.interface β) ε (State β) (Except Session.Refused UInt32) := do
  let res ← Handler.ask (Session.Op.send key priority type payload)
  if let .error r := res then
    if r.waitsForWindow then noteWindowWanted key priority
  return res

private def setPendingSession (state : ContactStateData β) (sess : PendingSession) : ContactStateData β :=
  match state with
  | .pending req _ => .pending req (some sess)
  | .offline _ => .offline (some sess)
  | .online o => .online o

/-- Send a queued `dataOnline` packet for a contact that is not yet online. -/
private def flushPendingOnline (key : PublicKey β .identity) :
    Handler β σ (Session.interface β) ε (State β) Unit := do
  let some f := (← get).contacts.get? key | return
  let sess? := match f.state with
    | .pending _ s | .offline s => s
    | .online _ => none
  let some sess := sess? | return
  if !sess.onlinePending then return
  match ← sendUnpaced key dataOnline WireBytes.empty with
  | .ok _ =>
    modify fun s => s.modifyContact key fun f =>
      { f with state := setPendingSession f.state { sess with onlinePending := false } }
  | .error _ => pure ()

/-- Attempt to send an unsent contact request over a live session (packet 18) or
over onion data (ID 32). Empty saved requests are kept without sending an
invalid wire packet. When `dataReady` is already true, `Session` only emits
`dataReady` on a false-to-true edge, so a transient `notReady` or zero count
schedules a retry instead of waiting forever. -/
private def trySendRequest (key : PublicKey β .identity) :
    Handler β σ (Session.interface β) ε (State β) Unit := do
  let some f := (← get).contacts.get? key | return
  let .pending req session := f.state | return
  if req.sentAt.isSome || WireBytes.isEmpty req.message then return
  let payload : β := contactRequestCodec.encode (req.nospam, req.message)
  let now ← Handler.now
  let (sentAt, retryAt) : Option Time × Option Time ←
    if session.isSome then
      let sent := (← sendUnpaced key dataContactRequest payload).isOk
      pure (if sent then some now else none, none)
    else if !req.dataReady then
      pure (none, none)
    else
      match ← Handler.ask (Session.Op.sendData key onionContactRequest payload) with
      | .ok count => pure (if count > 0 then (some now, none) else (none, some now))
      | .error .notReady => pure (none, some now)
      | .error _ => pure (none, none)
  if sentAt != req.sentAt || retryAt != req.retryAt then
    modify fun s => s.modifyContact key fun f =>
      match f.state with
      | .pending r sess => { f with state := .pending { r with sentAt, retryAt } sess }
      | _ => f

/-- Retry queued `dataOnline` and any unsent contact request. -/
private def retryPending (key : PublicKey β .identity) :
    Handler β σ (Session.interface β) ε (State β) Unit := do
  flushPendingOnline key
  trySendRequest key

/-- Send any pending `dataOnline` reply and dirty profile fields to an online
contact. Stops on the first refusal so `dataOnline` and field order stay intact. -/
private def flushOnline (key : PublicKey β .identity) :
    Handler β σ (Session.interface β) ε (State β) Unit := do
  let s ← get
  let some (f, o) := s.online? key | return
  if !o.hasPendingProfile then return
  let steps : List (Bool × UInt8 × β × (OnlineState → OnlineState)) :=
    [ (o.onlinePending, dataOnline, WireBytes.empty, ({ · with onlinePending := false }))
    , (!o.nameSent, dataName, WireBytes.ofBytes s.name, ({ · with nameSent := true }))
    , (!o.statusMessageSent, dataStatusMessage, WireBytes.ofBytes s.statusMessage,
        ({ · with statusMessageSent := true }))
    , (!o.userStatusSent, dataUserStatus, singleByte s.userStatus.toUInt8,
        ({ · with userStatusSent := true }))
    , (!o.typingSent, dataTyping, singleByte (if f.weType then 1 else 0),
        ({ · with typingSent := true })) ]
  for (needed, type, payload, mark) in steps do
    if needed then
      if !(← sendUnpaced key type payload).isOk then return
      modify (·.modifyOnline key mark)

/-- Register a new contact with `Session` and send immediate `dataOnline` or contact
request packets when the returned connection is already ready. -/
private def attachContact (key : PublicKey β .identity) (base : Contact β) :
    Handler β σ (Session.interface β) ε (State β) Unit := do
  let conn ← Handler.ask (Session.Op.use .messaging key none)
  let session : Option PendingSession := conn.session.map fun info =>
    { epoch := info.epoch, route := info.lastRoute, onlinePending := true }
  let state := match base.state with
    | .pending req _ => .pending { req with dataReady := conn.dataReady } session
    | .offline _ => .offline session
    | .online o => .online o
  modify fun s => s.putContact key { base with state }
  retryPending key

/-- Schedule a short wake-up after a `call` when an online contact has outgoing
transfers that can use available paced slots, or clear stale flags otherwise. -/
private def maybeScheduleChunks (key : PublicKey β .identity) :
    Handler β σ (Session.interface β) ε (State β) Unit := do
  let some (_, o) := (← get).online? key | return
  let wanting := o.files.hasWantingChunk
  let waitingClient := o.waitingClient && o.files.wantsClientRequest
  let mut nextChunkAt := if wanting then o.nextChunkAt else none
  if wanting && nextChunkAt.isNone && (!waitingClient || o.files.hasZeroBytePending) then
    if o.files.canRequest (← Handler.ask (Session.Op.window key)) then
      nextChunkAt := some ((← Handler.now) + chunkWakeDelay)
  let next := nextChunkAt
  modify fun s => s.modifyOnline key ({ · with waitingClient, nextChunkAt := next })

/-- Split acknowledged leading receipts strictly before `below` modulo `2^32`. -/
private def drainReceipts (receipts : BoundedMap maxReceipts UInt32 UInt32) (below : UInt32) :
    Array UInt32 × BoundedMap maxReceipts UInt32 UInt32 :=
  go receipts.size receipts #[]
where
  go : Nat → BoundedMap maxReceipts UInt32 UInt32 → Array UInt32 →
      Array UInt32 × BoundedMap maxReceipts UInt32 UInt32
    | 0, rest, acked => (acked, rest)
    | n + 1, rest, acked =>
      match rest.minEntry? with
      | none => (acked, rest)
      | some (messageId, packet) =>
        if packetDelivered packet below then go n (rest.erase messageId) (acked.push messageId)
        else (acked, rest)

/-- Broadcast a profile dirty flag to all currently online contacts. -/
private def broadcastProfile (mark : OnlineState → OnlineState) :
    Handler β σ (Session.interface β) ε (State β) Unit := do
  for key in (← get).onlineContacts do
    modify fun s => s.modifyOnline key mark
    flushOnline key

end Helpers

section Events

variable {β σ : Type} [WireBytes β]

/-- Emit outgoing `fileChunkRequest` events (and empty packets for zero-byte
files) within available `Session.Op.window` minus unanswered requests and
`clientWindow`. -/
private def requestChunks (key : PublicKey β .identity) :
    Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  let some (_, o) := (← get).online? key | return
  if !o.files.hasWantingChunk && o.nextChunkAt.isNone && !o.waitingClient then return
  let room ← Handler.ask (Session.Op.window key)
  let share := o.files.requestShare room
  let mut free := o.files.freeRequests room
  let mut files := o.files
  let mut blockedOnClient := false
  if free > 0 then
    for _ in List.range maxChunkRounds do
      let mut progress := false
      for (slot, t) in files.sendingEntries do
        if free == 0 then break
        if t.isZeroBytePending then
          match ← Handler.ask (Session.Op.send key .paced dataFileData (singleByte slot)) with
          | .ok packet =>
            files := files.update { t with status := .finished packet }
            free := free - 1
            progress := true
          | .error _ =>
            free := 0
            break
        else if t.wantsClientRequest && t.unsentChunks < share && !blockedOnClient then
          if ← Handler.takeWindow 1 then
            let length := min (t.size - t.requested).toNat maxFileChunk
            let pos := t.requested
            files := files.update { t with requested := pos + length.toUInt64 }
            Handler.tell (.client (.fileChunkRequest key t.fileId pos length))
            free := free - 1
            progress := true
          else
            blockedOnClient := true
      if !progress || free == 0 then break
  if !blockedOnClient && free > 0 && files.wantsClientRequest then
    blockedOnClient := (← Handler.clientWindow) == 0
  let waitingClient := blockedOnClient && free > 0 && files.wantsClientRequest
  modify fun s => s.modifyOnline key fun cur =>
    { cur with files, nextChunkAt := none, waitingClient }

/-- Move an online contact to `.offline`, stamping `lastSeen`, clearing receipts
and active file transfers, and emitting `contactConnection key none`. -/
private def goOffline (key : PublicKey β .identity) (f : Contact β) (o : OnlineState)
    (session : Option PendingSession) :
    Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  let seen ← Handler.unix
  let next : Contact β :=
    { f with
      state := .offline session
      lastSeen := some seen
      nextFileId := max f.nextFileId o.files.nextId }
  modify fun s => s.putContact key next
  Handler.tell (.client (.contactConnection key none))

/-- Handle an incoming contact request from onion data or reliable packet 18.
When `chargeWindow` is true (onion data), reserve one `clientWindow` slot before
recording the sender so a dropped request can be retried later. Reliable
requests already have room reserved by `Session`. -/
private def handleContactRequest (sender : PublicKey β .identity) (payload : β)
    (chargeWindow : Bool) :
    Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  let len := WireBytes.size payload
  if len ≤ 4 || len > 4 + maxRecvContactRequestLength then return
  let some (nospam, message) := contactRequestCodec.decode payload | return
  let s ← get
  if sender == s.selfId then return
  if s.requestsFrom.contains sender then return
  if nospam != s.nospam then return
  if s.contacts.contains sender then return
  if chargeWindow then
    if !(← Handler.takeWindow 1) then return
  let (requestsFrom, _) := s.requestsFrom.pushEvictOldest sender
  modify fun st => { st with requestsFrom }
  Handler.tell (.client (.contactRequest sender message))

private def handleFileControl (key : PublicKey β .identity) (o : OnlineState) (payload : β) :
    Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  let some pkt := Wire.decode (α := FileControlPacket) payload | return
  let incoming := !pkt.fromReceiver
  match o.files.controlled incoming pkt.number pkt.control with
  | .unknown =>
    if pkt.control != .cancel then
      let reply : FileControlPacket := ⟨!pkt.fromReceiver, pkt.number, .cancel⟩
      let _ ← sendUnpaced key dataFileControl (Wire.encode reply)
  | .invalid => pure ()
  | .applied files' fid =>
    modify fun s => s.modifyOnline key fun cur => { cur with files := files' }
    if !(pkt.control matches .seek _) then
      Handler.tell (.client (.fileControl key fid pkt.control))
    if !incoming then
      match pkt.control with
      | .accept | .pause | .cancel => requestChunks key
      | .seek _ => pure ()

private def handleFileData (key : PublicKey β .identity) (o : OnlineState) (payload : β) :
    Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  let len := WireBytes.size payload
  if len < 1 || len - 1 > maxFileChunk then return
  let some slot := WireBytes.byteAt? payload 0 | return
  let some t := o.files.getBySlot? true slot | return
  -- In-flight chunks are still delivered when paused locally.
  if t.status != .transferring then return
  let left := if t.transferred ≤ t.size then (t.size - t.transferred).toNat else 0
  let chunkLen := min (len - 1) left
  let chunk := WireBytes.slice payload 1 (1 + chunkLen)
  let transferred := t.transferred + chunkLen.toUInt64
  let done := chunkLen == 0 || transferred ≥ t.size || chunkLen != maxFileChunk
  let files' :=
    if done then o.files.removeById t.fileId
    else o.files.update { t with transferred }
  modify fun s => s.modifyOnline key fun cur => { cur with files := files' }
  Handler.tell (.client (.fileData key t.fileId t.transferred chunk))
  if done && chunkLen != 0 then
    Handler.tell (.client (.fileData key t.fileId transferred WireBytes.empty))

private def handleOnlinePacket (key : PublicKey β .identity) (f : Contact β) (o : OnlineState)
    (type : UInt8) (payload : β) :
    Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  let len := WireBytes.size payload
  if type == dataOnline then
    pure ()
  else if type == dataOffline then
    if len == 0 then
      goOffline key f o (some { epoch := o.epoch, route := o.route })
  else if type == dataName then
    if len ≤ maxNameLength then
      if let some name := WireBytes.toBytes? payload then
        modify fun s => s.modifyContact key fun cur => { cur with name }
        Handler.tell (.client (.contactName key name))
  else if type == dataStatusMessage then
    if len ≤ maxStatusMessageLength then
      if let some msg := WireBytes.toBytes? payload then
        modify fun s => s.modifyContact key fun cur => { cur with statusMessage := msg }
        Handler.tell (.client (.contactStatusMessage key msg))
  else if type == dataUserStatus then
    if len == 1 then
      if let some status := (WireBytes.byteAt? payload 0).bind UserStatus.ofUInt8? then
        modify fun s => s.modifyContact key fun cur => { cur with userStatus := status }
        Handler.tell (.client (.contactStatus key status))
  else if type == dataTyping then
    if len == 1 then
      if let some byte := WireBytes.byteAt? payload 0 then
        let typing := byte != 0
        modify fun s => s.modifyOnline key fun cur => { cur with typing }
        Handler.tell (.client (.contactTyping key typing))
  else if type == dataMessage || type == dataAction then
    if 1 ≤ len && len ≤ maxMessageLength then
      Handler.tell (.client (.contactMessage key (type == dataAction) payload))
  else if type == dataFileOffer then
    if let some offer := Wire.decode (α := FileOffer) payload then
      if let some (files', fid) := o.files.openReceiving offer.number offer.size offer.id then
        modify fun s => s.modifyOnline key fun cur => { cur with files := files' }
        Handler.tell (.client (.fileOffer key fid offer.kind (decodeFileSize offer.size) offer.id offer.name))
  else if type == dataFileControl then
    handleFileControl key o payload
  else if type == dataFileData then
    handleFileData key o payload
  else if type == ContactPacketType.group.wireId then
    if 1 + len ≤ Session.maxDataSize then
      Handler.tell (.internal (.contactPacket key .group payload))
  else if type == ContactPacketType.conferenceInvite.wireId then
    if 1 + len ≤ Session.maxDataSize then
      Handler.tell (.internal (.contactPacket key .conferenceInvite payload))
  else if isAllowedReliableCustom type then
    if 1 + len ≤ maxCustomPacket then
      Handler.tell (.client (.contactReliable key (prependByte type payload)))

private def handleReliable (key : PublicKey β .identity) (epoch : Session.Epoch)
    (type : UInt8) (payload : β) :
    Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  if type == dataContactRequest then
    handleContactRequest key payload false
    return
  let some f := (← get).contacts.get? key | return
  match f.state with
  | .online o =>
    if o.epoch == epoch then
      handleOnlinePacket key f o type payload
  | .pending _ (some sess) | .offline (some sess) =>
    if sess.epoch == epoch && type == dataOnline && WireBytes.isEmpty payload then
      let route := sess.route
      let online : OnlineState :=
        { epoch := sess.epoch
          route
          onlinePending := true
          files := Files.empty f.nextFileId }
      modify fun s => s.putContact key { f with state := .online online }
      Handler.tell (.client (.contactConnection key (some route)))
      flushOnline key
  | _ => pure ()

private def handleUp (key : PublicKey β .identity) (info : Session.SessionInfo β) :
    Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  let some f := (← get).contacts.get? key | return
  let fresh : PendingSession := { epoch := info.epoch, route := info.lastRoute, onlinePending := true }
  match f.state with
  | .online o =>
    if o.epoch == info.epoch then
      if info.lastRoute != o.route then
        modify fun s => s.modifyOnline key fun cur => { cur with route := info.lastRoute }
        Handler.tell (.client (.contactConnection key (some info.lastRoute)))
    else
      goOffline key f o (some fresh)
      flushPendingOnline key
  | .offline _ | .pending _ _ =>
    modify fun s => s.putContact key { f with state := setPendingSession f.state fresh }
    retryPending key

private def handleDown (key : PublicKey β .identity) (epoch : Session.Epoch) :
    Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  let some f := (← get).contacts.get? key | return
  match f.state with
  | .online o =>
    if o.epoch == epoch then
      goOffline key f o none
  | .offline (some sess) =>
    if sess.epoch == epoch then
      modify fun s => s.putContact key { f with state := .offline none }
  | .pending req (some sess) =>
    if sess.epoch == epoch then
      modify fun s => s.putContact key { f with state := .pending req none }
      trySendRequest key
  | _ => pure ()

private def handleDelivered (key : PublicKey β .identity) (epoch : Session.Epoch) (below : UInt32) :
    Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  let some (_, o) := (← get).online? key | return
  if o.epoch != epoch then return
  let (acked, receipts) := drainReceipts o.receipts below
  let (files, doneFiles) := o.files.takeDelivered below
  if !acked.isEmpty || !doneFiles.isEmpty then
    modify fun s => s.modifyOnline key fun cur => { cur with receipts, files }
  for messageId in acked do
    Handler.tell (.client (.readReceipt key messageId))
  for (fid, transferred) in doneFiles do
    Handler.tell (.client (.fileChunkRequest key fid transferred 0))

private def handleWindow (key : PublicKey β .identity) (epoch : Session.Epoch) :
    Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  let some f := (← get).contacts.get? key | return
  match f.state with
  | .pending _ (some sess) | .offline (some sess) =>
    if sess.epoch == epoch then
      retryPending key
  | .online o =>
    if o.epoch == epoch then
      flushOnline key
      requestChunks key
      let some (_, o) := (← get).online? key | return
      if o.hasPendingProfile then return
      -- `Session.Op.window` counts paced slots. Unpaced sends can proceed when it is 0.
      let room ← if o.wantsPacedWindow then Handler.ask (Session.Op.window key) else pure 0
      if o.wantsUnpacedWindow || room > 0 then
        modify fun s => s.modifyOnline key fun o =>
          { o with
            wantsUnpacedWindow := false
            wantsPacedWindow := o.wantsPacedWindow && room == 0 }
        Handler.tell (.client (.contactWindow key))
  | _ => pure ()

private def handleRoute (key : PublicKey β .identity) (route : Option Transport) :
    Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  -- Retain the last reported transport when `route` is temporarily `none`.
  let some r := route | return
  let some f := (← get).contacts.get? key | return
  match f.state with
  | .online o =>
    if o.route != r then
      modify fun s => s.modifyOnline key fun cur => { cur with route := r }
      Handler.tell (.client (.contactConnection key (some r)))
    if o.hasPendingProfile then
      flushOnline key
    if o.files.hasZeroBytePending then
      requestChunks key
  | .pending _ (some sess) | .offline (some sess) =>
    modify fun s => s.putContact key
      { f with state := setPendingSession f.state { sess with route := r } }
    retryPending key
  | _ => pure ()

def wantsEvent : Session.Event β → Bool
  | .reliable _ _ kind _ => isHandledReliable kind
  | .unreliable _ _ kind _ => isAllowedUnreliableCustom kind
  | .data _ id _ => id == onionContactRequest
  | .up .. | .down .. | .delivered .. | .window .. | .route ..
  | .addr .. | .dataReady .. | .selfConnection .. => true

@[nospecialize]
private def handleEvent : Session.Event β → Handler β σ (Session.interface β) (Event β) (State β) Unit
  | .up key info => handleUp key info
  | .down key epoch => handleDown key epoch
  | .reliable key epoch kind payload => handleReliable key epoch kind payload
  | .unreliable key epoch kind payload => do
    if !isAllowedUnreliableCustom kind then return
    if 1 + WireBytes.size payload > maxCustomPacket then return
    let some f := (← get).contacts.get? key | return
    if let .online o := f.state then
      if o.epoch == epoch then
        Handler.tell (.client (.contactUnreliable key (prependByte kind payload)))
  | .delivered key epoch below => handleDelivered key epoch below
  | .window key epoch => handleWindow key epoch
  | .route key route => handleRoute key route
  | .addr key addr => do
    if (← get).isContactOnline key then
      Handler.tell (.internal (.contactAddr key addr))
  | .data sender id payload => do
    if id == onionContactRequest then
      handleContactRequest sender payload true
  | .dataReady key => do
    if let some f := (← get).contacts.get? key then
      if let .pending req session := f.state then
        if !req.dataReady then
          modify fun s => s.putContact key
            { f with state := .pending { req with dataReady := true } session }
        if session.isNone then
          trySendRequest key
  | .selfConnection route => do
    if (← get).selfConnection != route then
      modify fun s => { s with selfConnection := route }
      Handler.tell (.client (.selfConnection route))

private def fireContact (key : PublicKey β .identity) :
    ContactTimer → Handler β σ (Session.interface β) (Event β) (State β) Unit
  | .requestRetry => do
    let some f := (← get).contacts.get? key | return
    let .pending req session := f.state | return
    let nextTimeout :=
      Duration.min maxRequestTimeout (Duration.max initialRequestTimeout (req.timeout * 2))
    let req' := { req with sentAt := none, retryAt := none, timeout := nextTimeout }
    modify fun s => s.putContact key { f with state := .pending req' session }
    trySendRequest key
  | .chunkRequest => do
    modify fun s => s.modifyOnline key fun o => { o with nextChunkAt := none }
    requestChunks key

private def fireSolo : SoloTimer → Handler β σ (Session.interface β) (Event β) (State β) Unit
  | .notifyRemoved => do
    -- Clear before emitting so the deadline cannot stay eligible.
    let removed ← modifyGet fun s =>
      let out := s.pendingRemoved.toArray.filter (!s.isContactOnline ·)
      (out, { s with pendingRemoved := {}, notifyAt := none })
    for key in removed do
      Handler.tell (.internal (.contactRemoved key))

@[nospecialize]
private def handleDrain : Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  let keys := (← get).waitingContacts.toArray
  for key in keys do
    if (← Handler.clientWindow) == 0 then break
    requestChunks key

end Events

section Calls

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Check that the last bit of the key is zero, like c-toxcore `public_key_valid`. -/
private def publicKeyValid (key : PublicKey β .identity) : Bool :=
  Primitives.keyByte key.bytes ⟨31, by decide⟩ < 128

private def callAddContact (address : Address β) (message : β) :
    Handler β σ (Session.interface β) Empty (State β) (Except AddError Unit) := do
  if WireBytes.size message > maxSendContactRequestLength then return .error .tooLong
  if !publicKeyValid address.key then return .error .badKey
  if WireBytes.isEmpty message then return .error .noMessage
  let s ← get
  if address.key == s.selfId then return .error .ownKey
  if let some f := s.contacts.get? address.key then
    match f.state with
    | .offline _ | .online _ => return .error .alreadySent
    | .pending req session =>
      if req.nospam == address.nospam then return .error .alreadySent
      modify fun st => st.putContact address.key
        { f with state := .pending { req with nospam := address.nospam } session }
      return .error .newNospam
  let base : Contact β :=
    { state := .pending { message, nospam := address.nospam } none
      nextFileId := s.nextFileId }
  attachContact address.key base
  return .ok ()

private def callAddContactNoRequest (key : PublicKey β .identity) :
    Handler β σ (Session.interface β) Empty (State β) (Except AddError Unit) := do
  if !publicKeyValid key then return .error .badKey
  let s ← get
  if key == s.selfId then return .error .ownKey
  if s.contacts.contains key then return .error .alreadySent
  attachContact key { state := .offline none, nextFileId := s.nextFileId }
  return .ok ()

private def callDeleteContact (key : PublicKey β .identity) :
    Handler β σ (Session.interface β) Empty (State β) Bool := do
  let some f := (← get).contacts.get? key | return false
  if f.sessionEpoch?.isSome then
    let _ ← sendUnpaced key dataOffline WireBytes.empty
  let _ ← Handler.ask (Session.Op.release .messaging key)
  let nextId := f.currentNextFileId
  let wasOnline := f.state matches .online _
  let notifyNow ← if wasOnline then some <$> Handler.now else pure none
  modify fun s =>
    let s := s.eraseContact key
    { s with
      requestsFrom := s.requestsFrom.filter (· != key)
      nextFileId := max s.nextFileId nextId
      pendingRemoved := if wasOnline then s.pendingRemoved.insert key else s.pendingRemoved
      notifyAt := s.notifyAt <|> notifyNow }
  return true

private def callSendMessage (key : PublicKey β .identity) (action : Bool) (text : β) :
    Handler β σ (Session.interface β) Empty (State β) (Except SendError UInt32) := do
  let some f := (← get).contacts.get? key | return .error .unknownContact
  let .online o := f.state | return .error .offline
  let len := WireBytes.size text
  if len == 0 then return .error .empty
  if len > maxMessageLength then return .error .tooLong
  if o.receipts.isFull then
    noteWindowWanted key .unpaced
    return .error .full
  let type := if action then dataAction else dataMessage
  match ← sendClient key .unpaced type text with
  | .error r => return .error (mapRefused r)
  | .ok packet =>
    let messageId := max 1 (f.messageId + 1)
    let (receipts, _) := o.receipts.insert messageId packet
    modify fun s => s.putContact key { f with messageId, state := .online { o with receipts } }
    return .ok messageId

private def callSendCustom (reliable : Bool) (key : PublicKey β .identity) (data : β) :
    Handler β σ (Session.interface β) Empty (State β) (Except SendError Unit) := do
  let some f := (← get).contacts.get? key | return .error .unknownContact
  let .online _ := f.state | return .error .offline
  let len := WireBytes.size data
  if len == 0 then return .error .empty
  if len > maxCustomPacket then return .error .tooLong
  let some type := WireBytes.byteAt? data 0 | return .error .badType
  let allowed := if reliable then isAllowedReliableCustom type else isAllowedUnreliableCustom type
  if !allowed then return .error .badType
  let payload := WireBytes.slice data 1 len
  let sent ←
    if reliable then Except.map (fun _ => ()) <$> sendClient key .unpaced type payload
    else Handler.ask (Session.Op.sendUnreliable key type payload)
  return sent.mapError mapRefused

private def callSendFile (key : PublicKey β .identity) (kind : UInt32) (size : Option UInt64)
    (fileId : Bytes 32) (name : ByteArray) :
    Handler β σ (Session.interface β) Empty (State β) (Except FileSendError FileId) := do
  let some f := (← get).contacts.get? key | return .error .unknownContact
  let .online o := f.state | return .error .offline
  if name.size > maxFileNameLength then return .error .nameTooLong
  let wireSize := encodeFileSize size
  let some (files', slot, fid) := o.files.openSending wireSize fileId | return .error .tooMany
  let offer : FileOffer := ⟨slot, kind, wireSize, fileId, name⟩
  match ← sendClient key .unpaced dataFileOffer (Wire.encode offer) with
  | .ok _ =>
    modify fun s => s.modifyOnline key fun cur => { cur with files := files' }
    return .ok fid
  | .error .unknown | .error .notEstablished => return .error .offline
  | .error _ => return .error .full

private def callControlFile (key : PublicKey β .identity) (file : FileId) (control : FileControl) :
    Handler β σ (Session.interface β) Empty (State β) (Except FileControlError Unit) := do
  let some f := (← get).contacts.get? key | return .error .unknownContact
  let .online o := f.state | return .error .offline
  match o.files.control file control with
  | .error e => return .error e
  | .ok (files', slot) =>
    let pkt : FileControlPacket := ⟨file.incoming, slot, control⟩
    match ← sendClient key .unpaced dataFileControl (Wire.encode pkt) with
    | .ok _ =>
      modify fun s => s.modifyOnline key fun cur => { cur with files := files' }
      if !file.incoming then
        maybeScheduleChunks key
      return .ok ()
    | .error .unknown | .error .notEstablished => return .error .offline
    | .error _ => return .error .full

private def callSendFileChunk (key : PublicKey β .identity) (file : FileId)
    (position : UInt64) (data : β) :
    Handler β σ (Session.interface β) Empty (State β) (Except ChunkError Unit) := do
  let some f := (← get).contacts.get? key | return .error .unknownContact
  let .online o := f.state | return .error .offline
  if file.incoming then return .error .unknownFile
  let some t := o.files.getById? file | return .error .unknownFile
  if t.status != .transferring then return .error .notTransferring
  -- A pause doesn't stop chunks that we already requested. We request each chunk
  -- only once, so refusing one would stall the file after the pause ends.
  if t.isPaused && t.requested ≤ position then return .error .notTransferring
  let dataLen := WireBytes.size data
  if dataLen > maxFileChunk then return .error .badLength
  let length := dataLen.toUInt64
  let remaining := if t.transferred ≤ t.size then t.size - t.transferred else 0
  if remaining < length then return .error .badLength
  if t.size != unknownFileSize && dataLen != maxFileChunk && t.transferred + length != t.size then
    return .error .badLength
  if position != t.transferred || (t.requested ≤ position && t.size != 0) then
    return .error .badPosition
  match ← sendClient key .paced dataFileData (prependByte t.slot data) with
  | .error .unknown | .error .notEstablished => return .error .offline
  | .error .tooLarge => return .error .badLength
  | .error _ => return .error .later
  | .ok packet =>
    let transferred := t.transferred + length
    let status :=
      if dataLen != maxFileChunk || transferred == t.size then .finished packet
      else .transferring
    let files' := o.files.update { t with transferred, status }
    modify fun s => s.modifyOnline key fun cur => { cur with files := files' }
    maybeScheduleChunks key
    return .ok ()

private def handleClientCall :
    {α : Type} → ClientOp β α → Handler β σ (Session.interface β) Empty (State β) α
  | _, .selfKeys => do
    let s ← get
    return (s.selfId, s.selfNode)
  | _, .address => do
    let s ← get
    return ⟨s.selfId, s.nospam⟩
  | _, .nospam => return (← get).nospam
  | _, .setNospam nospam => modify fun s => { s with nospam }
  | _, .name => return (← get).name
  | _, .statusMessage => return (← get).statusMessage
  | _, .userStatus => return (← get).userStatus
  | _, .setName name => do
    if name.size > maxNameLength then return .error .tooLong
    modify fun s => { s with name }
    broadcastProfile fun o => { o with nameSent := false }
    return .ok ()
  | _, .setStatusMessage message => do
    if message.size > maxStatusMessageLength then return .error .tooLong
    modify fun s => { s with statusMessage := message }
    broadcastProfile fun o => { o with statusMessageSent := false }
    return .ok ()
  | _, .setUserStatus status => do
    modify fun s => { s with userStatus := status }
    broadcastProfile fun o => { o with userStatusSent := false }
  | _, .selfConnection => return (← get).selfConnection
  | _, .addContact address message => callAddContact address message
  | _, .addContactNoRequest key => callAddContactNoRequest key
  | _, .deleteContact key => callDeleteContact key
  | _, .setTyping key typing => do
    let some f := (← get).contacts.get? key | return false
    if f.weType != typing then
      modify fun s => s.modifyContact key fun cur =>
        match cur.state with
        | .online o => { cur with weType := typing, state := .online { o with typingSent := false } }
        | _ => { cur with weType := typing }
      if f.state matches .online _ then
        flushOnline key
    return true
  | _, .contactInfo key => do
    let some f := (← get).contacts.get? key | return none
    return some (f.toInfo key (← Handler.unix))
  | _, .contacts => return (← get).contacts.keys
  | _, .sendMessage key action text => callSendMessage key action text
  | _, .sendReliable key data => callSendCustom true key data
  | _, .sendUnreliable key data => callSendCustom false key data
  | _, .sendFile key kind size fileId name => callSendFile key kind size fileId name
  | _, .controlFile key file control => callControlFile key file control
  | _, .sendFileChunk key file position data => callSendFileChunk key file position data
  | _, .fileId key file => do
    return ((← get).online? key).bind fun (_, o) => o.files.fileId? file
  | _, .contactWindow key => do
    if (← get).isContactOnline key then Handler.ask (Session.Op.window key)
    else return 0

private def handleInternalCall :
    {α : Type} → InternalOp β α → Handler β σ (Session.interface β) Empty (State β) α
  | _, .selfId => return (← get).selfId
  | _, .onlineContacts => return (← get).onlineContacts
  | _, .isContactOnline key => return (← get).isContactOnline key
  | _, .contactAddr key => do
    if (← get).isContactOnline key then Handler.ask (Session.Op.addr key)
    else return none
  | _, .sendContactPacket key kind data => do
    let some f := (← get).contacts.get? key | return .error .unknownContact
    let .online _ := f.state | return .error .offline
    if 1 + WireBytes.size data > Session.maxDataSize then return .error .tooLong
    return ((← sendUnpaced key kind.wireId data).map fun _ => ()).mapError mapRefused

@[nospecialize]
private def handleCall : {α : Type} → Op β α → Handler β σ (Session.interface β) Empty (State β) α
  | _, .inl op => handleClientCall op
  | _, .inr op => handleInternalCall op

end Calls

private def contactTimed (β σ : Type) [WireBytes β] :
    Timed β σ (Session.interface β) (Event β) (State β) (PublicKey β .identity) (Contact β) ContactTimer where
  deadlines := contactDeadlines β
  fire := fireContact

private def soloTimed (β σ : Type) [WireBytes β] :
    SoloTimed β σ (Session.interface β) (Event β) (State β) SoloTimer where
  deadlines := soloDeadlines β
  fire := fireSolo

/-- Build a `Saved` snapshot, stamping `lastSeen` to `unix` for online contacts. -/
@[nospecialize]
private def saveState {β : Type} [WireBytes β] (s : State β) (unix : UnixTime) : Saved β :=
  let contacts := s.contacts.foldl (init := #[]) fun acc key f =>
    let base : SavedContact β :=
      { status := .confirmed
        key
        name := f.name
        statusMessage := f.statusMessage
        userStatus := f.userStatus
        lastSeen := f.lastSeen }
    acc.push <|
      match f.state with
      | .pending req _ =>
        { base with
          status := if req.sentAt.isSome then .requested else .added
          request := req.message
          nospam := req.nospam }
      | .offline _ => base
      | .online _ => { base with lastSeen := some unix }
  { nospam := s.nospam
    name := s.name
    statusMessage := s.statusMessage
    userStatus := s.userStatus
    contacts }

@[nospecialize] private def stateSizes {β : Type} [WireBytes β] (s : State β) : List Size :=
  let (receipts, files, contactBytes) := s.contacts.foldl (init := (0, 0, 0)) fun (r, fl, b) _ f =>
    let base := b + f.name.size + f.statusMessage.size
    match f.state with
    | .online o => (r + o.receipts.size, fl + o.files.size, base)
    | .pending req _ => (r, fl, base + WireBytes.size req.message)
    | .offline _ => (r, fl, base)
  let n := s.contacts.size
  [ { name := "contacts", count := n, limit := none, bytes := some contactBytes }
  , { name := "requestsFrom", count := s.requestsFrom.size, limit := some maxRequestsFrom }
  , { name := "receipts", count := receipts, limit := some (n * maxReceipts) }
  , { name := "files", count := files, limit := some (n * (2 * maxFilesPerDirection)) } ]

@[nospecialize]
private def stateStatus {β : Type} [WireBytes β] (s : State β) (_now : Time) : String :=
  let online := s.contacts.foldl (init := 0) fun n _ f =>
    if f.state matches .online _ then n + 1 else n
  s!"contacts {s.contacts.size} online {online} self {repr s.selfConnection} buffered {s.waitingContacts.size}"

/-- Initialise `Messaging` from saved state without drawing randomness. Calls
`Session.Op.use .messaging f.key none` for each distinct non-self saved contact and
keeps pending contacts with empty or oversized saved requests (clamping requests
to `maxSendContactRequestLength`). -/
@[nospecialize] def init {β σ : Type} [WireBytes β]
    (selfId : PublicKey β .identity) (selfNode : PublicKey β .node) (saved : Saved β) :
    Handler β σ (Session.interface β) Empty Unit (State β) := do
  let selfConnection ← Handler.ask (Session.Op.selfConnection (β := β))
  let initial : State β :=
    { selfId
      selfNode
      nospam := saved.nospam
      name := saved.name.extract 0 maxNameLength
      statusMessage := saved.statusMessage.extract 0 maxStatusMessageLength
      userStatus := saved.userStatus
      selfConnection }
  let (_, s) ← Handler.runOn initial do
    for sf in saved.contacts do
      let cur ← get
      if sf.key != selfId && !cur.contacts.contains sf.key then
        let state : ContactStateData β :=
          match sf.status with
          | .confirmed => .offline none
          | .added | .requested =>
            -- Resend pending requests once ready because prior delivery is unknown.
            .pending
              { message := WireBytes.slice sf.request 0 maxSendContactRequestLength
                nospam := sf.nospam }
              none
        let base : Contact β :=
          { state
            name := sf.name.extract 0 maxNameLength
            statusMessage := sf.statusMessage.extract 0 maxStatusMessageLength
            userStatus := sf.userStatus
            lastSeen := sf.lastSeen
            nextFileId := cur.nextFileId }
        attachContact sf.key base
  return s

def latest {β : Type} [WireBytes β] (s : State β) : Option Time :=
  Time.earliest ((soloDeadlines β).latest s) s.contacts.latest

def earliest {β : Type} [WireBytes β] (s : State β) : Option Time :=
  Time.earliest ((soloDeadlines β).earliest s) s.contacts.earliest

/-- True when we hold packets back for `clientWindow`. -/
def isHolding {β : Type} [WireBytes β] (s : State β) : Bool := !s.waitingContacts.isEmpty

@[nospecialize] private def handleTimer (β σ : Type) [WireBytes β] [Primitives β σ] :
    Handler β σ (Session.interface β) (Event β) (State β) Unit := do
  (soloTimed β σ).handleTimer
  (contactTimed β σ).handleTimer (·.contacts)

/-- The `Messaging` layer wired on top of `Session`. -/
@[inline] def layer (β σ : Type) [WireBytes β] [Primitives β σ] :
    Layer β σ (interface β) (Session.interface β) (State β) (Saved β) where
  call := handleCall
  filter := wantsEvent
  handleEvent := handleEvent
  handleTimer := handleTimer β σ
  drain := handleDrain
  stop := pure ()
  latest := latest
  earliest := earliest
  buffered := isHolding
  save := saveState
  sizes := stateSizes
  status := stateStatus

end Tox.Messaging
