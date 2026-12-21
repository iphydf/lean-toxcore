import Tox.Base.BoundedArray
import Tox.Base.Codec
import Tox.Messaging.Interface

/-!
File transfers with a single contact. The sender assigns each one-byte wire slot,
so a wire transfer is named by direction and slot. This module keeps wire slots
internal and maps them to monotonic `FileId` handles that are never reused.

Data travels in fixed-size chunks of `maxFileChunk` bytes. A shorter chunk ends
the transfer.
-/

namespace Tox.Messaging

/-- Wire packet ID for a file offer (peer-enforced). -/
def dataFileOffer : UInt8 := 80
/-- Wire packet ID for a file control message (peer-enforced). -/
def dataFileControl : UInt8 := 81
/-- Wire packet ID for a file data chunk (peer-enforced). -/
def dataFileData : UInt8 := 82

/-- Maximum concurrent file transfers per direction, fixed by the one-byte wire
slot (peer-enforced). -/
def maxFilesPerDirection : Nat := 256

/-- Wire sentinel for an unknown streaming file size (peer-enforced). -/
def unknownFileSize : UInt64 := 0xffffffffffffffff

/-- Convert an optional file size to its wire encoding. The wire format reserves
`unknownFileSize` for streaming, so `some unknownFileSize` also encodes as an
unknown size and decodes back to `none`. -/
def encodeFileSize (size : Option UInt64) : UInt64 :=
  size.getD unknownFileSize

/-- Convert a wire file size to `none` when it is the unknown-size sentinel. -/
def decodeFileSize (raw : UInt64) : Option UInt64 :=
  if raw == unknownFileSize then none else some raw

/-- True when `packetNum` lies strictly before `below` modulo `2^32`. -/
def packetDelivered (packetNum below : UInt32) : Bool :=
  let diff := below - packetNum
  0 < diff && diff < 0x80000000

/-- File offer packet that initiates a transfer. -/
structure FileOffer where
  number : UInt8
  /-- File kind hint for the client. It does not affect transfer framing. -/
  kind : UInt32
  size : UInt64
  /-- Caller-supplied 32-byte identifier used to recognise the file later. -/
  id : Bytes 32
  name : ByteArray
  deriving DecidableEq

/-- Wire format for a file offer payload (excluding packet type 80). -/
def FileOffer.codec [WireBytes β] : Codec β .toEnd FileOffer :=
  (Codec.u8 ×ᶜ Codec.u32 ×ᶜ Codec.u64 ×ᶜ Codec.bytes 32 ×ᶜ Codec.litRest).filterMap
    (fun (n, k, s, i, name) =>
      if name.size ≤ maxFileNameLength then some ⟨n, k, s, i, name⟩ else none)
    (fun o => (o.number, o.kind, o.size, o.id, o.name))

instance [WireBytes β] : Wire β FileOffer .toEnd := ⟨FileOffer.codec⟩

/-- Control packet naming a transfer relative to the packet sender. -/
structure FileControlPacket where
  /-- True when the packet sender is the receiver of the file. -/
  fromReceiver : Bool
  number : UInt8
  control : FileControl
  deriving DecidableEq, Repr

/-- Wire format for a file control payload (excluding packet type 81). Only 0
and 1 are accepted for the direction byte. -/
def FileControlPacket.codec [WireBytes β] : Codec β .bounded FileControlPacket :=
  let direction : Codec β .bounded Bool :=
    Codec.u8.filterMap
      (fun
        | 0 => some false
        | 1 => some true
        | _ => none)
      (fun b => if b then 1 else 0)
  let control : Codec β .bounded FileControl :=
    .tagged .u8 (fun | .accept => 0 | .pause => 1 | .cancel => 2 | .seek _ => 3) fun
      | 0 => .unit .accept
      | 1 => .unit .pause
      | 2 => .unit .cancel
      | 3 => Codec.u64.case .seek fun | .seek p => some p | _ => none
      | _ => .fail
  (direction ×ᶜ Codec.u8 ×ᶜ control).map
    (fun (r, n, c) => ⟨r, n, c⟩)
    (fun p => (p.fromReceiver, p.number, p.control))

instance [WireBytes β] : Wire β FileControlPacket .bounded := ⟨FileControlPacket.codec⟩

/-- Lifecycle state of one file transfer. -/
inductive TransferStatus where
  /-- Waiting for the receiver to accept the offer. -/
  | offered
  | transferring
  /-- All data has been sent, awaiting acknowledgement of `lastPacket`. -/
  | finished (lastPacket : UInt32)
  deriving DecidableEq, Repr

/-- State of one active file transfer. -/
structure Transfer where
  fileId : FileId
  slot : UInt8
  /-- Wire file size, or `unknownFileSize` for a streaming transfer. -/
  size : UInt64
  /-- Number of bytes sent or received so far. -/
  transferred : UInt64 := 0
  status : TransferStatus := .offered
  pausedByUs : Bool := false
  pausedByContact : Bool := false
  /-- For outgoing transfers, bytes already requested from the client. -/
  requested : UInt64 := 0
  /-- Caller-supplied 32-byte file identifier. -/
  hash : Bytes 32
  deriving DecidableEq, Repr

namespace Transfer

/-- True when either side has paused this transfer. -/
def isPaused (t : Transfer) : Bool :=
  t.pausedByUs || t.pausedByContact

/-- Number of already-requested outgoing chunks not yet passed to `Session`. -/
def unsentChunks (t : Transfer) : Nat :=
  if t.status == .transferring && t.requested > t.transferred then
    let pending := (t.requested - t.transferred).toNat
    (pending + maxFileChunk - 1) / maxFileChunk
  else 0

/-- True when an active outgoing transfer is an unsent zero-byte file. -/
def isZeroBytePending (t : Transfer) : Bool :=
  t.status == .transferring && !t.isPaused && t.size == 0

/-- True when an active outgoing transfer can ask the client for another chunk. -/
def wantsClientRequest (t : Transfer) : Bool :=
  t.status == .transferring && !t.isPaused && t.size != 0 && t.requested < t.size

/-- True when an active outgoing transfer can send an empty packet or request a
chunk. -/
def wantsChunk (t : Transfer) : Bool :=
  t.isZeroBytePending || t.wantsClientRequest

end Transfer

/-- Active file transfers with one contact, bounded to 256 per direction. -/
structure Files where
  private mk ::
  private sending : BoundedMap maxFilesPerDirection UInt8 Transfer := .empty
  private receiving : BoundedMap maxFilesPerDirection UInt8 Transfer := .empty
  /-- Next monotonic identifier assigned to a new `FileId`. -/
  nextId : UInt64 := 1
  /-- Wire slot after the last outgoing one. -/
  private nextSlot : UInt8 := 0

/-- Outcome of applying a file control packet received from the contact. -/
inductive RemoteControlResult where
  | unknown
  | invalid
  | applied (files : Files) (fileId : FileId)

namespace Files

/-- Empty transfer table starting `FileId` allocation at `nextId`. -/
def empty (nextId : UInt64 := 1) : Files :=
  { nextId }

instance : Inhabited Files := ⟨empty⟩

def size (f : Files) : Nat := f.sending.size + f.receiving.size

private def table (f : Files) (incoming : Bool) : BoundedMap maxFilesPerDirection UInt8 Transfer :=
  if incoming then f.receiving else f.sending

private def setTable (f : Files) (incoming : Bool)
    (table : BoundedMap maxFilesPerDirection UInt8 Transfer) : Files :=
  if incoming then { f with receiving := table } else { f with sending := table }

/-- Look up a transfer by direction and internal wire slot. -/
def getBySlot? (f : Files) (incoming : Bool) (slot : UInt8) : Option Transfer :=
  (f.table incoming).get? slot

/-- Look up a transfer by its `FileId`. -/
def getById? (f : Files) (fid : FileId) : Option Transfer :=
  (f.table fid.incoming).foldl (init := none) fun found _ t =>
    if t.fileId == fid then some t else found

/-- Return the 32-byte file identifier for an active transfer. -/
def fileId? (f : Files) (fid : FileId) : Option (Bytes 32) :=
  (f.getById? fid).map (·.hash)

/-- Snapshot all outgoing transfers ordered by wire slot. -/
def sendingEntries (f : Files) : Array (UInt8 × Transfer) :=
  f.sending.toArray

/-- Return the next unused outgoing wire slot. Controls for the last file can still be on
their way. They must not hit a new file, so we use all other slots first. -/
def freeSlot? (f : Files) : Option UInt8 :=
  let slots := (List.range maxFilesPerDirection).map (f.nextSlot + ·.toUInt8)
  slots.find? (!f.sending.contains ·)

/-- Add a transfer on `slot` with a fresh `FileId`. Returns `none` if `slot` is already
occupied. -/
private def openAt (f : Files) (incoming : Bool) (slot : UInt8) (size : UInt64)
    (hash : Bytes 32) : Option (Files × FileId) := do
  guard (!(f.table incoming).contains slot)
  let fileId : FileId := ⟨incoming, f.nextId⟩
  let (table, none) := (f.table incoming).insert slot { fileId, slot, size, hash } | none
  some ({ f.setTable incoming table with nextId := f.nextId + 1 }, fileId)

/-- Allocate the next free outgoing wire slot and a fresh `FileId`. -/
def openSending (f : Files) (size : UInt64) (hash : Bytes 32) :
    Option (Files × UInt8 × FileId) := do
  let slot ← f.freeSlot?
  let (f, fid) ← f.openAt false slot size hash
  some ({ f with nextSlot := slot + 1 }, slot, fid)

/-- Record an incoming offer on `slot` with a fresh `FileId`. Returns `none` if
`slot` is already occupied. -/
def openReceiving (f : Files) (slot : UInt8) (size : UInt64) (hash : Bytes 32) :
    Option (Files × FileId) :=
  f.openAt true slot size hash

/-- Replace an existing transfer entry when its slot and `FileId` still match. -/
def update (f : Files) (t : Transfer) : Files :=
  let incoming := t.fileId.incoming
  f.setTable incoming <| (f.table incoming).modify t.slot fun cur =>
    if cur.fileId == t.fileId then t else cur

/-- Remove a transfer by its `FileId`. -/
def removeById (f : Files) (fid : FileId) : Files :=
  f.setTable fid.incoming <| (f.table fid.incoming).filter fun _ t => t.fileId != fid

/-- Apply a local file control command. Returns the updated table and wire slot,
or an error if the transfer is unknown or the command is invalid. -/
def control (f : Files) (fid : FileId) (c : FileControl) :
    Except FileControlError (Files × UInt8) := do
  let some t := f.getById? fid | throw .unknownFile
  let next ←
    match c with
    | .cancel => pure (f.removeById fid)
    | .pause =>
      if t.pausedByUs || t.status != .transferring then throw .invalidState
      pure (f.update { t with pausedByUs := true })
    | .accept =>
      if t.status == .offered && fid.incoming then
        pure (f.update { t with status := .transferring })
      else if t.status == .transferring && t.pausedByUs then
        -- Only our own pause can be cleared locally.
        pure (f.update { t with pausedByUs := false })
      else throw .invalidState
    | .seek position =>
      if !fid.incoming || t.status != .offered then throw .invalidState
      if position ≥ t.size then throw .badPosition
      pure (f.update { t with transferred := position })
  return (next, t.slot)

/-- Apply a file control command received from the contact. `incoming` is true
when the local node is the receiver of the file. -/
def controlled (f : Files) (incoming : Bool) (slot : UInt8) (c : FileControl) :
    RemoteControlResult :=
  match f.getBySlot? incoming slot with
  | none => .unknown
  | some t =>
    let next : Option Files :=
      match c with
      | .cancel => some (f.removeById t.fileId)
      | .pause =>
        if !t.pausedByContact && t.status == .transferring then
          some (f.update { t with pausedByContact := true })
        else none
      | .accept =>
        if !incoming && t.status == .offered then
          some (f.update { t with status := .transferring })
        else if t.status == .transferring && t.pausedByContact then
          some (f.update { t with pausedByContact := false })
        else none
      | .seek position =>
        -- A receiver can seek before accepting the offer.
        if !incoming && t.status == .offered && position < t.size then
          some (f.update { t with requested := position, transferred := position })
        else none
    match next with
    | some f' => .applied f' t.fileId
    | none => .invalid

/-- Get the number of unanswered requests that each file can have if there is room for `room` chunks.
The client can be slow with one file. That must not stop the others. -/
def requestShare (f : Files) (room : Nat) : Nat :=
  let active := f.sending.foldl (init := 0) fun n _ t =>
    if !t.isPaused && (t.unsentChunks > 0 || t.wantsChunk) then n + 1 else n
  max 1 (room / max 1 active)

/-- Get the number of chunks that we can ask the client for. Requests above the share of a file
don't count. If the client answers them after all, some chunks have to wait for room. -/
def freeRequests (f : Files) (room : Nat) : Nat :=
  let share := f.requestShare room
  f.sending.foldl (init := room) fun free _ t =>
    if t.isPaused then free else free - min t.unsentChunks share

/-- True when any outgoing transfer can send an empty packet or request a chunk. -/
def hasWantingChunk (f : Files) : Bool :=
  f.sending.foldl (init := false) fun acc _ t => acc || t.wantsChunk

/-- True when any outgoing transfer can emit a `fileChunkRequest` event. -/
def wantsClientRequest (f : Files) : Bool :=
  f.sending.foldl (init := false) fun acc _ t => acc || t.wantsClientRequest

/-- True when `room` is enough to send an empty packet or to request a chunk. -/
def canRequest (f : Files) (room : Nat) : Bool :=
  let share := f.requestShare room
  f.freeRequests room > 0 && f.sending.foldl (init := false) fun acc _ t =>
    acc || t.isZeroBytePending || (t.wantsClientRequest && t.unsentChunks < share)

/-- True when any active outgoing transfer is an unsent zero-byte file. -/
def hasZeroBytePending (f : Files) : Bool :=
  f.sending.foldl (init := false) fun acc _ t => acc || t.isZeroBytePending

/-- Remove and return all finished outgoing transfers acknowledged strictly
before `below` modulo `2^32`, paired with their final byte count. -/
def takeDelivered (f : Files) (below : UInt32) : Files × Array (FileId × UInt64) :=
  let done := f.sending.foldl (init := #[]) fun acc _ t =>
    match t.status with
    | .finished lastPacket =>
      if packetDelivered lastPacket below then acc.push (t.fileId, t.transferred) else acc
    | _ => acc
  if done.isEmpty then (f, #[])
  else (done.foldl (fun acc (fid, _) => acc.removeById fid) f, done)

/-- Check that every transfer is stored under its own direction and slot (for tests). -/
def indexValid (f : Files) : Bool :=
  [false, true].all fun incoming =>
    (f.table incoming).toArray.all fun (slot, t) => t.fileId.incoming == incoming && t.slot == slot

end Files

end Tox.Messaging
