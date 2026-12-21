import Tox.Base.Bytes
import Tox.Base.BoundedArray
import Tox.Base.Codec
import Tox.Base.Time
import Tox.Base.WireBytes
import Tox.Conference.Interface
import Tox.Crypto.Key
import Tox.Crypto.Primitives
import Tox.Messaging.Interface
import Tox.Overlay.Interface
import Tox.Rendezvous.Interface
import Tox.Save.Conference
import Tox.Save.Group
import Tox.Wire.Common

/-!
c-toxcore TLV save-file encoder and decoder. A file starts with an 8-byte header
followed by length-type-cookie sections and an end marker (type 255).

Unrecognised sections are kept in `Profile.others` and written back unchanged.
-/

namespace Tox.Save

open Crypto Wire

/-- Complete saved profile across all layers, with raw secret bytes at the
edge. -/
structure Profile where
  identitySecret : Bytes 32
  overlay : Tox.Overlay.Saved ByteArray := {}
  rendezvous : Tox.Rendezvous.Saved ByteArray := {}
  messaging : Tox.Messaging.Saved ByteArray
  conference : Tox.Conference.Saved ByteArray := {}
  group : RawSaved := {}
  others : Array (UInt16 × ByteArray) := #[]
  deriving DecidableEq

private def fileCookie : UInt32 := 0x15ed1b1f
private def sectionCookie : UInt16 := 0x01ce
private def dhtCookie : UInt32 := 0x0159000d
private def dhtSectionCookie : UInt16 := 0x11ce
private def dhtTypeNodes : UInt16 := 4

def typeKeys : UInt16 := 1
def typeDht : UInt16 := 2
def typeContacts : UInt16 := 3
def typeName : UInt16 := 4
def typeStatusMessage : UInt16 := 5
def typeStatus : UInt16 := 6
def typeGroups : UInt16 := 7
def typeTcpRelay : UInt16 := 10
def typeCircuitNode : UInt16 := 11
def typeConferences : UInt16 := 20
/-- The `Memory` of our groups. c-toxcore doesn't know this section and skips it. -/
def typeGroupMemory : UInt16 := 100
/-- The `Memory.members` of our groups. c-toxcore and hs-toxcore don't know this section. -/
def typeGroupMembers : UInt16 := 101
def typeEnd : UInt16 := 255

/-- Maximum number of nodes read from each list (matching c-toxcore). -/
def maxNodes : Nat := Tox.Overlay.maxSavedNodes
def maxRelays : Nat := Tox.Overlay.maxSavedRelays
def maxCircuitNodes : Nat := Tox.Rendezvous.maxSavedCircuitNodes

/-- Byte length of one c-toxcore saved contact entry. -/
def contactSize : Nat := 2216

private def knownTypes : List UInt16 :=
  [ typeKeys, typeDht, typeContacts, typeName, typeStatusMessage, typeStatus
  , typeGroups, typeTcpRelay, typeCircuitNode, typeConferences, typeGroupMemory
  , typeGroupMembers ]

/-- Codec for one TLV section (length, type, and cookie followed by payload). -/
private def «section» (cookie : UInt16) : Codec ByteArray .bounded (UInt16 × ByteArray) where
  put x acc :=
    let acc := Codec.u32le.put x.2.size.toUInt32 acc
    let acc := Codec.u16le.put x.1 acc
    let acc := Codec.u16le.put cookie acc
    acc ++ x.2
  get data pos stop := do
    let (length, pos) ← Codec.u32le.get data pos stop
    let (type, pos) ← Codec.u16le.get data pos stop
    let (found, pos) ← Codec.u16le.get data pos stop
    guard (found == cookie && length.toNat ≤ stop - pos && stop ≤ data.size)
    some ((type, data.extract pos (pos + length.toNat)), pos + length.toNat)

/-- Read sections until `data.size`, or until an empty `typeEnd` section when
`stopAtEnd` is true. Trailing bytes after `typeEnd` are ignored. -/
private def readSections (cookie : UInt16) (stopAtEnd : Bool) (data : ByteArray) (start : Nat) :
    Option (Array (UInt16 × ByteArray)) :=
  go (data.size + 1) start #[]
where
  go : Nat → Nat → Array (UInt16 × ByteArray) → Option (Array (UInt16 × ByteArray))
    | 0, pos, sections => if pos == data.size then some sections else none
    | fuel + 1, pos, sections =>
      if pos == data.size then some sections
      else if pos + 8 > data.size then none
      else
        match («section» cookie).get data pos data.size with
        | some (s, next) =>
          if stopAtEnd && s.1 == typeEnd then
            if s.2.isEmpty then some sections else none
          else if next > pos then go fuel next (sections.push s)
          else none
        | none => none

/-- Truncate or zero-pad `data` to exactly `n` bytes. -/
private def padded (n : Nat) (data : ByteArray) : Bytes n :=
  let head := data.extract 0 n
  let tail : ByteArray := ⟨Array.replicate (n - head.size) 0⟩
  ⟨head ++ tail, by
    rw [ByteArray.size_append]
    have hhead : head.size = min n data.size := by
      simp [head, ByteArray.size_extract]
    have htail : tail.size = n - head.size := Array.size_replicate
    omega⟩

/-- Codec for a 2216-byte contact entry matching the c-toxcore struct layout
(including padding). Field lengths and the timestamp are big-endian. -/
private def savedContact : Codec ByteArray .bounded (Tox.Messaging.SavedContact ByteArray) :=
  (Codec.u8 ×ᶜ Wire.codec ×ᶜ Codec.bytes 1024 ×ᶜ Codec.bytes 1 ×ᶜ Codec.u16
    ×ᶜ Codec.bytes 128 ×ᶜ Codec.u16 ×ᶜ Codec.bytes 1007 ×ᶜ Codec.bytes 1 ×ᶜ Codec.u16
    ×ᶜ Codec.u8 ×ᶜ Codec.bytes 3 ×ᶜ Codec.bytes 4 ×ᶜ Codec.u64).filterMap
    (fun (status, key, request, _, requestSize, name, nameSize, message, _, messageSize,
        userStatus, _, nospam, lastSeen) =>
      let cut (data : ByteArray) (size : UInt16) : ByteArray :=
        if size.toNat > data.size then .empty else data.extract 0 size.toNat
      let mkContact (status : Tox.Messaging.SavedContactStatus) :
          Tox.Messaging.SavedContact ByteArray :=
        { status
          key
          request := cut request.data requestSize
          name := cut name.data nameSize
          statusMessage := cut message.data messageSize
          userStatus := (Tox.Messaging.UserStatus.ofUInt8? userStatus).getD .none
          nospam
          lastSeen := if lastSeen == 0 then none else some (UnixTime.ofSeconds lastSeen.toNat) }
      match status with
      | 0 => none
      | 1 => some (mkContact .added)
      | 2 => some (mkContact .requested)
      | _ => some (mkContact .confirmed))
    (fun f =>
      let statusByte : UInt8 :=
        match f.status with
        | .added => 1
        | .requested => 2
        | .confirmed => 3
      let lastSeen : UInt64 :=
        match f.lastSeen with
        | some t => t.toUInt64
        | none => 0
      ( statusByte, f.key
      , padded 1024 f.request, Bytes.zero 1, (min f.request.size 1024).toUInt16
      , padded 128 f.name, (min f.name.size 128).toUInt16
      , padded 1007 f.statusMessage, Bytes.zero 1, (min f.statusMessage.size 1007).toUInt16
      , f.userStatus.toUInt8, Bytes.zero 3, f.nospam, lastSeen ))

private def putIfNonEmpty (part : Codec ByteArray .bounded (UInt16 × ByteArray))
    (type : UInt16) (payload out : ByteArray) : ByteArray :=
  if payload.isEmpty then out else part.put (type, payload) out

/-- Encode a profile in the c-toxcore TLV format. Sections are written in order:
1, 2, 3, 4, 5, 6, others below 10, 7 (if non-empty), 10, 11, others from 10 up,
20, 100, and 101 (if non-empty), and 255. At most one section 7 and one
section 20 are written. -/
def encode {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ) (p : Profile) : ByteArray :=
  let part := «section» sectionCookie
  let idPub := Primitives.publicKey (β := ByteArray) (sc.ofBytes p.identitySecret)
  let out := Codec.u32le.put fileCookie (Codec.u32le.put 0 .empty)
  let out := part.put (typeKeys, p.messaging.nospam.data ++ idPub.data ++ p.identitySecret.data) out
  let nodeCodec := Wire.codec (β := ByteArray) (α := NodeInfo ByteArray)
  let anyNodeCodec := Wire.codec (β := ByteArray) (α := AnyNode ByteArray)
  let packedNodes := (Codec.untilEnd maxNodes nodeCodec).encode p.overlay.nodes.items
  let dhtBody := («section» dhtSectionCookie).put
    (dhtTypeNodes, packedNodes) (Codec.u32le.put dhtCookie .empty)
  let out := part.put (typeDht, dhtBody) out
  let contacts := p.messaging.contacts.foldl (fun acc f => savedContact.put f acc) .empty
  let out := part.put (typeContacts, contacts) out
  let out := part.put (typeName, p.messaging.name.extract 0 Tox.Messaging.maxNameLength) out
  let out := part.put
    (typeStatusMessage, p.messaging.statusMessage.extract 0 Tox.Messaging.maxStatusMessageLength) out
  let out := part.put (typeStatus, .mk #[p.messaging.userStatus.toUInt8]) out
  let groupBytes :=
    let encoded := Group.encodeSection sc p.group
    if !encoded.isEmpty then encoded
    else ((p.others.find? (·.1 == typeGroups)).map (·.2)).getD .empty
  let confBytes :=
    let encoded := Conference.encodeSection p.conference
    if !encoded.isEmpty then encoded
    else ((p.others.find? (·.1 == typeConferences)).map (·.2)).getD .empty
  let others := p.others.filter fun s => !knownTypes.contains s.1 && s.1 != typeEnd
  let out := (others.filter (·.1 < typeTcpRelay)).foldl (fun acc s => part.put s acc) out
  let out := putIfNonEmpty part typeGroups groupBytes out
  let packedRelays :=
    (Codec.untilEnd maxRelays anyNodeCodec).encode (p.overlay.relays.items.map AnyNode.ofTcp)
  let out := part.put (typeTcpRelay, packedRelays) out
  let packedCircuit := (Codec.untilEnd maxCircuitNodes nodeCodec).encode p.rendezvous.circuitNodes.items
  let out := part.put (typeCircuitNode, packedCircuit) out
  let out := (others.filter (·.1 ≥ typeTcpRelay)).foldl (fun acc s => part.put s acc) out
  let out := putIfNonEmpty part typeConferences confBytes out
  let out := putIfNonEmpty part typeGroupMemory (Group.encodeMemory p.group.chats) out
  let out := putIfNonEmpty part typeGroupMembers (Group.encodeMembers p.group.chats) out
  part.put (typeEnd, .empty) out

/-- Encode a single group as a profile that has nothing else in it, not even keys. -/
def encodeGroup {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ) (g : RawSavedGroup) :
    ByteArray :=
  let part := «section» sectionCookie
  let out := Codec.u32le.put fileCookie (Codec.u32le.put 0 .empty)
  let out := part.put (typeGroups, Group.encodeOne sc g) out
  let out := putIfNonEmpty part typeGroupMemory (Group.encodeMemory #[g]) out
  let out := putIfNonEmpty part typeGroupMembers (Group.encodeMembers #[g]) out
  part.put (typeEnd, .empty) out

/-- Decode a c-toxcore TLV save file. Returns `none` if the header is invalid,
sections are truncated or misaligned, the keys section is missing or its public
key does not match `identitySecret`, or the contacts section length is not a
multiple of 2216. -/
def decode? {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ) (data : ByteArray) :
    Option Profile := do
  let ((zero, cookie), start) ← (Codec.u32le ×ᶜ Codec.u32le).get data 0 data.size
  guard (zero == 0 && cookie == fileCookie)
  let sections ← readSections sectionCookie true data start
  let find (type : UInt16) : Option ByteArray :=
    (sections.find? (·.1 == type)).map (·.2)
  let keys ← find typeKeys
  guard (keys.size == 4 + 32 + 32)
  let nospam : Tox.Messaging.Nospam ← Bytes.ofByteArray? (keys.extract 0 4)
  let idPub : Fixed ByteArray 32 ← Fixed.of? (keys.extract 4 36)
  let identitySecret : Bytes 32 ← Bytes.ofByteArray? (keys.extract 36 68)
  guard (Primitives.publicKey (β := ByteArray) (sc.ofBytes identitySecret) == idPub)
  let nodeCodec := Wire.codec (β := ByteArray) (α := NodeInfo ByteArray)
  let anyNodeCodec := Wire.codec (β := ByteArray) (α := AnyNode ByteArray)
  -- Node lists are only used to reconnect, so truncate excess entries and
  -- ignore unreadable DHT headers.
  let nodes : BoundedArray Tox.Overlay.maxSavedNodes (NodeInfo ByteArray) :=
    (do
      let dht ← find typeDht
      let (found, dhtStart) ← Codec.u32le.get dht 0 dht.size
      guard (found == dhtCookie)
      let parts ← readSections dhtSectionCookie false dht dhtStart
      let (_, packed) ← parts.find? fun (s : UInt16 × ByteArray) => s.1 == dhtTypeNodes
      some (Codec.decodePrefix Tox.Overlay.maxSavedNodes nodeCodec packed)).getD .empty
  let relays : BoundedArray Tox.Overlay.maxSavedRelays (NodeInfo ByteArray) :=
    match find typeTcpRelay with
    | none => .empty
    | some packed =>
      (Codec.decodePrefix Tox.Overlay.maxSavedRelays anyNodeCodec packed).map AnyNode.toNodeInfo
  let circuitNodes : BoundedArray Tox.Rendezvous.maxSavedCircuitNodes (NodeInfo ByteArray) :=
    match find typeCircuitNode with
    | none => .empty
    | some packed =>
      Codec.decodePrefix Tox.Rendezvous.maxSavedCircuitNodes nodeCodec packed
  let contacts ← match find typeContacts with
    | none => some #[]
    | some list =>
      if list.size % contactSize != 0 then none
      else
        some <| (Array.range (list.size / contactSize)).filterMap fun i =>
          let off := i * contactSize
          (savedContact.get list off (off + contactSize)).bind fun (f, next) =>
            if next == off + contactSize then some f else none
  let name := ((find typeName).filter (·.size ≤ Tox.Messaging.maxNameLength)).getD .empty
  let statusMessage :=
    ((find typeStatusMessage).filter (·.size ≤ Tox.Messaging.maxStatusMessageLength)).getD .empty
  let userStatus :=
    ((find typeStatus).filter (·.size == 1) >>= (·[0]?) >>= Tox.Messaging.UserStatus.ofUInt8?).getD
      .none
  let conference :=
    match find typeConferences with
    | none => {}
    | some raw => Conference.decodeSection raw
  let group :=
    match find typeGroups with
    | none => {}
    | some raw =>
      let groups := Group.decodeSection sc raw
      let groups := Group.decodeMemory ((find typeGroupMemory).getD .empty) groups
      Group.decodeMembers ((find typeGroupMembers).getD .empty) groups
  some
    { identitySecret
      overlay := { nodes, relays }
      rendezvous := { circuitNodes }
      messaging := { nospam, name, statusMessage, userStatus, contacts }
      conference
      group
      others := sections.filter fun s => !knownTypes.contains s.1 }

end Tox.Save
