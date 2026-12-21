import Tox.Base.Codec
import Tox.Base.Time
import Tox.Conference.Interface
import Tox.Crypto.Key

/-!
Serialisation of saved conferences in the c-toxcore format (section 20). Each
entry stores the 33-byte identifier, message counters, local peer number, title,
and saved peers using little-endian integers.

Message counter offsets are already applied by `Conference.save`, so this module
writes `messageSequence` and `unreliableSequence` unchanged.
-/

namespace Tox.Save.Conference

open Crypto

/-- Fixed byte length of a saved peer entry before the name bytes
(32 + 32 + 2 + 8 + 1). -/
private def peerHeaderSize : Nat := 75

/-- Maximum byte length of a saved peer name (matches c-toxcore). -/
private def maxPeerNameLength : Nat := 128

private def putPeer (out : ByteArray) (p : Tox.Conference.SavedPeer ByteArray) : ByteArray :=
  let name := p.name.extract 0 maxPeerNameLength
  let out := out ++ p.key.bytes.data ++ p.nodeId.bytes.data
  let out := Codec.u16le.put p.number out
  let out := Codec.u64le.put p.lastActive.toUInt64 out
  (out.push name.size.toUInt8) ++ name

/-- Serialise one conference in the c-toxcore save format. -/
def encodeOne (c : Tox.Conference.SavedConference ByteArray) : ByteArray :=
  let title := c.title.extract 0 Tox.Conference.maxTitleLength
  let head := c.id.toBytes
    |> Codec.u32le.put c.messageSequence
    |> Codec.u16le.put c.unreliableSequence
    |> Codec.u16le.put c.ownNumber
    |> Codec.u32le.put c.peers.size.toUInt32
  let head := (head.push title.size.toUInt8) ++ title
  c.peers.foldl putPeer head

private def decodePeerAt? (data : ByteArray) (pos : Nat) :
    Option (Tox.Conference.SavedPeer ByteArray × Nat) := do
  let stop := data.size
  let (key, pos) ←
    (Wire.codec (β := ByteArray) (α := PublicKey ByteArray .identity)).get data pos stop
  let (nodeId, pos) ←
    (Wire.codec (β := ByteArray) (α := PublicKey ByteArray .node)).get data pos stop
  let (number, pos) ← Codec.u16le.get data pos stop
  let (lastActive, pos) ← Codec.u64le.get data pos stop
  let (nameLen, pos) ← Codec.u8.get data pos stop
  guard (nameLen.toNat ≤ maxPeerNameLength && nameLen.toNat ≤ stop - pos)
  let name := data.extract pos (pos + nameLen.toNat)
  let peer : Tox.Conference.SavedPeer ByteArray :=
    { key, nodeId, number, lastActive := UnixTime.ofSeconds lastActive.toNat, name }
  some (peer, pos + nameLen.toNat)

private def decodePeers (data : ByteArray) :
    Nat → Nat → Array (Tox.Conference.SavedPeer ByteArray) →
      Option (Array (Tox.Conference.SavedPeer ByteArray) × Nat)
  | 0, pos, acc => some (acc, pos)
  | k + 1, pos, acc => do
    let (peer, next) ← decodePeerAt? data pos
    decodePeers data k next (acc.push peer)

/-- Decode one saved conference starting at `pos`, returning the conference and
the next byte offset. -/
def decodeAt? (data : ByteArray) (pos : Nat) :
    Option (Tox.Conference.SavedConference ByteArray × Nat) := do
  let stop := data.size
  let (id, pos) ← (Wire.codec (β := ByteArray) (α := Tox.Conference.Id)).get data pos stop
  let (messageSequence, pos) ← Codec.u32le.get data pos stop
  let (unreliableSequence, pos) ← Codec.u16le.get data pos stop
  let (ownNumber, pos) ← Codec.u16le.get data pos stop
  let (count, pos) ← Codec.u32le.get data pos stop
  let (titleLen, pos) ← Codec.u8.get data pos stop
  guard (titleLen.toNat ≤ Tox.Conference.maxTitleLength && titleLen.toNat ≤ stop - pos)
  let title := data.extract pos (pos + titleLen.toNat)
  let pos := pos + titleLen.toNat
  guard (count.toNat * peerHeaderSize ≤ stop - pos)
  let (peers, pos) ← decodePeers data count.toNat pos (Array.emptyWithCapacity count.toNat)
  some ({ id, messageSequence, unreliableSequence, ownNumber, title, peers }, pos)

/-- Decode a single saved conference covering all of `data`. -/
def decodeOne? (data : ByteArray) : Option (Tox.Conference.SavedConference ByteArray) := do
  let (chat, pos) ← decodeAt? data 0
  guard (pos == data.size)
  some chat

private def decodeAll? (data : ByteArray) :
    Option (Array (Tox.Conference.SavedConference ByteArray)) :=
  go (data.size + 1) 0 #[]
where
  go : Nat → Nat → Array (Tox.Conference.SavedConference ByteArray) →
      Option (Array (Tox.Conference.SavedConference ByteArray))
    | 0, pos, acc => if pos == data.size then some acc else none
    | fuel + 1, pos, acc =>
      if pos == data.size then some acc
      else
        match decodeAt? data pos with
        | some (chat, next) =>
          if next > pos then go fuel next (acc.push chat) else none
        | none => none

/-- Serialise a conferences save section. When `chats` is empty, any preserved
unreadable section is written back unchanged. -/
def encodeSection (s : Tox.Conference.Saved ByteArray) : ByteArray :=
  if s.chats.isEmpty then s.unread.getD .empty
  else s.chats.foldl (fun out c => out ++ encodeOne c) .empty

/-- Decode a conferences save section. If parsing fails, the raw bytes are kept
in `unread`. -/
def decodeSection (data : ByteArray) : Tox.Conference.Saved ByteArray :=
  match decodeAll? data with
  | some chats => { chats }
  | none => { unread := some data }

end Tox.Save.Conference
