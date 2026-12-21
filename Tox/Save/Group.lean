import Tox.Base.Bytes
import Tox.Base.BoundedArray
import Tox.Base.Codec
import Tox.Base.MsgPack
import Tox.Base.WireBytes
import Tox.Crypto.Key
import Tox.Crypto.KeyRing
import Tox.Crypto.Primitives
import Tox.Group.Interface
import Tox.Net.Address
import Tox.Wire.Common

/-!
Serialisation of saved NGC groups in the c-toxcore MessagePack format
(section 7), plus key-ring import and export at the edge.

We save `Memory` in a new section (section 100). c-toxcore skips it. The section is a
MessagePack array with an entry for each group that has any of this:

- the group ID,
- the identity key `invitedBy` (empty if there is none),
- the identity keys of `invited`,
- the member keys of `accepted`, `kicked` and `uninformed`,
- the packet with the `observers`,
- the `password`,
- the `signatures`.

All of them are binary values. Keys and signatures follow each other without anything in between.

Secret conversion is parameterised by `SecretCodec` so save code stays
independent of libsodium and works with test crypto instances.
-/

namespace Tox.Save

/-- Edge conversion between opaque secret keys and raw 32-byte values. -/
structure SecretCodec (σ : Type) where
  ofBytes : Bytes 32 → σ
  toBytes : σ → Bytes 32

namespace Group

open Crypto Net Wire

/-- Saved state of one group with raw 32-byte signing seeds instead of key-ring
handles. -/
structure RawSavedGroup extends Tox.Group.SavedGroupBody ByteArray where
  chatSeed : Option (Bytes 32)
  selfSeed : Bytes 32
  deriving DecidableEq

/-- Decoded or exportable contents of a groups save section. `unread` holds
individual unreadable MessagePack entries; `unreadSection` holds the whole raw
section when the outer array itself could not be parsed. -/
structure RawSaved where
  chats : Array RawSavedGroup := #[]
  unread : Array ByteArray := #[]
  unreadSection : Option ByteArray := none
  deriving DecidableEq

/-- Export one saved group's signing seeds from `kr`. Returns `none` if a
referenced handle is missing from `kr`. -/
def exportGroup {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ)
    (kr : KeyRing ByteArray σ) (g : Tox.Group.SavedGroup ByteArray) : Option RawSavedGroup := do
  let selfSk ← kr.exportSign? g.selfSign
  let chatSeed ← match g.chatSign with
    | none => some none
    | some h => (kr.exportSign? h).map fun sk => some (sc.toBytes sk.secret)
  some { g.toSavedGroupBody with chatSeed, selfSeed := sc.toBytes selfSk.secret }

/-- Import one saved group's signing seeds into `kr`. The local public key pair
is derived from `selfSeed`, and `chatSeed` is imported only when its derived
signing public key matches `chatKey.sig`. -/
def importGroup {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ)
    (kr : KeyRing ByteArray σ) (g : RawSavedGroup) :
    Tox.Group.SavedGroup ByteArray × KeyRing ByteArray σ :=
  let (selfSign, selfBox, selfSig, selfEnc, kr) :=
    kr.importMemberKey ⟨sc.ofBytes g.selfSeed⟩
  let (chatSign, kr) :=
    match g.chatSeed with
    | none => (none, kr)
    | some seed =>
      let sk : SignSecretKey σ .group := ⟨sc.ofBytes seed⟩
      if sk.publicKey (β := ByteArray) == g.chatKey.signing then
        let (h, _, _, kr) := kr.importGroupKey sk
        (some h, kr)
      else (none, kr)
  let saved : Tox.Group.SavedGroup ByteArray :=
    { g.toSavedGroupBody with selfKey := ⟨selfEnc, selfSig⟩, chatSign, selfSign, selfBox }
  (saved, kr)

/-- Export all saved groups from `kr`, keeping the first entry for each chat ID
and skipping entries with missing key-ring handles. -/
def exportSaved {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ)
    (kr : KeyRing ByteArray σ) (s : Tox.Group.Saved ByteArray)
    (unreadSection : Option ByteArray := none) : RawSaved :=
  let chats := s.chats.foldl (init := #[]) fun acc g =>
    if acc.any (fun prev => prev.chatKey.signing == g.chatKey.signing) then acc
    else
      match exportGroup sc kr g with
      | some raw => acc.push raw
      | none => acc
  { chats, unread := s.unread, unreadSection }

/-- Import all saved groups into `kr`, keeping the first entry for each chat ID
so duplicate entries do not insert unused keys. -/
def importSaved {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ)
    (kr : KeyRing ByteArray σ) (s : RawSaved) :
    Tox.Group.Saved ByteArray × KeyRing ByteArray σ :=
  let (chats, kr) := s.chats.foldl (init := (#[], kr)) fun (acc, kr) g =>
    if acc.any (fun prev => prev.chatKey.signing == g.chatKey.signing) then (acc, kr)
    else
      let (saved, kr) := importGroup sc kr g
      (acc.push saved, kr)
  ({ chats, unread := s.unread }, kr)

/-- Maximum MessagePack nesting depth when skipping an unreadable group entry. -/
private def maxSkipDepth : Nat := 8

/-- Pack a public key pair (encryption key followed by signing key). -/
private def putKey (b : ByteArray) (key : Tox.Group.KeyPairPub ByteArray role) : ByteArray :=
  MsgPack.bin b (Wire.encode key)

/-- Pack a 96-byte extended secret key (box secret, signing seed, signing public
key), or 96 zero bytes when absent. -/
private def putSecret {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ)
    (b : ByteArray) (seed : Option (Bytes 32)) : ByteArray :=
  MsgPack.bin b <|
    match seed with
    | some s =>
      let sk := sc.ofBytes s
      let boxSk := sc.toBytes (Primitives.signBoxSecret (β := ByteArray) sk)
      let signPk := Primitives.signPublic (β := ByteArray) sk
      boxSk.data ++ s.data ++ signPk.data
    | none => (Bytes.zero 96).data

/-- Packed node format restricted to TCP tags (130 for IPv4, 138 for IPv6). -/
private def tcpNodeCodec : Codec ByteArray .bounded (AnyNode ByteArray) :=
  (Wire.codec (β := ByteArray) (α := AnyNode ByteArray)).filterMap
    (fun n => if n.transport == .tcp then some n else none)
    (fun n => AnyNode.ofTcp n.toNodeInfo)

/-- An empty relay. c-toxcore ignores it. -/
private def noRelay : AnyNode ByteArray := ⟨.tcp, ⟨.v4 (Bytes.zero 4), 0⟩, ⟨Fixed.zero 32⟩⟩

/-- Encode saved peers. Each valid entry writes an optional UDP address, a TCP
relay, and the peer encryption key. We always write a relay. Without one,
c-toxcore can read the key as a relay. -/
private def savedBytes
    (saved : BoundedArray Tox.Group.maxSavedPeers (Tox.Group.SavedPeer ByteArray)) : ByteArray :=
  saved.foldl (init := .empty) fun out p =>
    if p.addr.isNone && p.relay.isNone then out
    else
      let out := match p.addr with
        | some addr => (SocketAddr.packed .udp).put addr out
        | none => out
      tcpNodeCodec.put (p.relay.getD noRelay) out ++ p.key.bytes.data

/-- Decode saved peers, stopping at the first malformed entry or after
`maxSavedPeers`. Only TCP tags (130 and 138) are accepted for the optional relay
so peer keys starting with 2 or 10 are not misread as relays. -/
private def readSaved (data : ByteArray) :
    BoundedArray Tox.Group.maxSavedPeers (Tox.Group.SavedPeer ByteArray) :=
  go Tox.Group.maxSavedPeers 0 .empty
where
  go : Nat → Nat → BoundedArray Tox.Group.maxSavedPeers (Tox.Group.SavedPeer ByteArray) →
      BoundedArray Tox.Group.maxSavedPeers (Tox.Group.SavedPeer ByteArray)
    | 0, _, out => out
    | fuel + 1, pos, out =>
      let stop := data.size
      if pos ≥ stop then out
      else
        let (addr, afterAddr) :=
          match (SocketAddr.packed (β := ByteArray) .udp).get data pos stop with
          | some (a, next) => (some a, next)
          | none => (none, pos)
        let (relay, afterRelay) :=
          match tcpNodeCodec.get data afterAddr stop with
          | some (r, next) => if next + 32 ≤ stop then (some r, next) else (none, afterAddr)
          | none => (none, afterAddr)
        if addr.isNone && relay.isNone then out
        else
          match (Wire.codec (β := ByteArray) (α := PublicKey ByteArray .member)).get
              data afterRelay stop with
          | some (key, next) =>
            let relay := relay.filter (·.addr.port != noRelay.addr.port)
            go fuel next (out.push { key, addr, relay }).1
          | none => out

/-- Append one 7-element MessagePack group entry to `b`. -/
private def putOne {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ)
    (g : RawSavedGroup) (b : ByteArray) : ByteArray :=
  let name := g.shared.name.extract 0 Tox.Group.maxName
  let password := g.shared.password.extract 0 Tox.Group.maxPassword
  let topic := g.topic.topic.extract 0 Tox.Group.maxTopic
  let nick := g.nick.extract 0 Tox.Group.maxNick
  let b := MsgPack.array b 7
  -- Shared settings: scalar fields first, then byte fields.
  let b := MsgPack.array b 8
  let b := MsgPack.bool b g.disconnected
  let b := MsgPack.uint b name.size
  let b := MsgPack.uint b g.shared.privacy.toUInt8.toNat
  let b := MsgPack.uint b g.shared.maxPeers.toNat
  let b := MsgPack.uint b password.size
  let b := MsgPack.uint b g.shared.version.toNat
  let b := MsgPack.uint b g.shared.topicLock.toNat
  let b := MsgPack.uint b g.shared.voice.toUInt8.toNat
  let b := MsgPack.array b 5
  let b := MsgPack.bin b g.sharedSignature.bytes.data
  let b := putKey b g.shared.founder
  let b := MsgPack.bin b name
  let b := MsgPack.bin b password
  let b := MsgPack.bin b g.shared.modListHash.bytes.data
  -- Topic.
  let b := MsgPack.array b 6
  let b := MsgPack.uint b g.topic.version.toNat
  let b := MsgPack.uint b topic.size
  let b := MsgPack.uint b g.topic.checksum.toNat
  let b := MsgPack.bin b topic
  let b := MsgPack.bin b g.topic.setter.bytes.data
  let b := MsgPack.bin b g.topicSignature.bytes.data
  -- Moderators.
  let mods := g.moderators.items
  let b := MsgPack.uint (MsgPack.array b 2) mods.size
  let b :=
    if mods.isEmpty then MsgPack.nil b
    else MsgPack.bin b (mods.foldl (fun acc m => acc ++ m.bytes.data) .empty)
  -- Group and local key pairs.
  let b := MsgPack.array b 4
  let b := putKey b g.chatKey
  let b := putSecret sc b g.chatSeed
  let b := putKey b g.selfKey
  let b := putSecret sc b (some g.selfSeed)
  -- Local peer info (nick, role, status).
  let b := MsgPack.array b 4
  let b := MsgPack.uint b nick.size
  let b := MsgPack.uint b g.role.toUInt8.toNat
  let b := MsgPack.uint b g.status.toUInt8.toNat
  let b := MsgPack.bin b nick
  -- Saved peers.
  let saved := savedBytes g.savedPeers
  let b := MsgPack.uint (MsgPack.array b 2) saved.size
  if saved.isEmpty then MsgPack.nil b else MsgPack.bin b saved

private def binOrNil? (data : ByteArray) (pos : Nat) : Option (ByteArray × Nat) :=
  match MsgPack.nil? data pos with
  | some next => some (.empty, next)
  | none => MsgPack.bin? data pos

/-- Extract the 32-byte signing seed from the middle of a 96-byte extended
secret key. -/
private def seedOf? (bytes : ByteArray) : Option (Bytes 32) :=
  if h : bytes.size = 96 then some (Bytes.slice bytes 32 32 (by omega))
  else none

private def decodeModerators? (count : Nat) (bytes : ByteArray) :
    Option (BoundedArray Tox.Group.maxModerators (SignPublicKey ByteArray .member)) := do
  guard (count ≤ Tox.Group.maxModerators && bytes.size == count * 32)
  let mods ← (Codec.replicate count
    (Wire.codec (β := ByteArray) (α := SignPublicKey ByteArray .member))).decode bytes
  BoundedArray.ofArray? mods

/-- Decode one 7-element MessagePack group entry at `pos`, returning the group
and the next byte offset. Redundant length fields, the stored local public key,
and saved signatures are not re-checked so valid c-toxcore and hs-toxcore saves
load cleanly. -/
def decodeAt? {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ)
    (data : ByteArray) (pos : Nat) : Option (RawSavedGroup × Nat) := do
  let pos ← MsgPack.arrayOf? data pos 7
  let pos ← MsgPack.arrayOf? data pos 8
  let (disconnected, pos) ← MsgPack.bool? data pos
  let (_, pos) ← MsgPack.u16? data pos
  let (privacyByte, pos) ← MsgPack.u8? data pos
  let (maxPeers, pos) ← MsgPack.u16? data pos
  let (_, pos) ← MsgPack.u16? data pos
  let (version, pos) ← MsgPack.u32? data pos
  let (topicLock, pos) ← MsgPack.u32? data pos
  let (voiceByte, pos) ← MsgPack.u8? data pos
  let pos ← MsgPack.arrayOf? data pos 5
  let (sharedSigBytes, pos) ← MsgPack.bin? data pos
  let (founderBytes, pos) ← MsgPack.bin? data pos
  let (name, pos) ← MsgPack.bin? data pos
  let (password, pos) ← MsgPack.bin? data pos
  let (modListHashBytes, pos) ← MsgPack.bin? data pos
  let pos ← MsgPack.arrayOf? data pos 6
  let (topicVersion, pos) ← MsgPack.u32? data pos
  let (_, pos) ← MsgPack.u16? data pos
  let (topicChecksum, pos) ← MsgPack.u16? data pos
  let (topic, pos) ← MsgPack.bin? data pos
  let (topicSetterBytes, pos) ← MsgPack.bin? data pos
  let (topicSigBytes, pos) ← MsgPack.bin? data pos
  let pos ← MsgPack.arrayOf? data pos 2
  let (modCount, pos) ← MsgPack.u16? data pos
  let (modBytes, pos) ← binOrNil? data pos
  let pos ← MsgPack.arrayOf? data pos 4
  let (chatKeyBytes, pos) ← MsgPack.bin? data pos
  let (chatSecretBytes, pos) ← MsgPack.bin? data pos
  let (_, pos) ← MsgPack.bin? data pos
  let (selfSecretBytes, pos) ← MsgPack.bin? data pos
  let pos ← MsgPack.arrayOf? data pos 4
  let (_, pos) ← MsgPack.u16? data pos
  let (roleByte, pos) ← MsgPack.u8? data pos
  let (statusByte, pos) ← MsgPack.u8? data pos
  let (nick, pos) ← MsgPack.bin? data pos
  let pos ← MsgPack.arrayOf? data pos 2
  let (_, pos) ← MsgPack.u16? data pos
  let (saved, pos) ← binOrNil? data pos
  let privacy ← Tox.Group.Privacy.ofUInt8? privacyByte
  let voice ← Tox.Group.Voice.ofUInt8? voiceByte
  let role ← Tox.Group.Role.ofUInt8? roleByte
  let status ← Tox.Group.Status.ofUInt8? statusByte
  guard (name.size ≤ Tox.Group.maxName)
  guard (password.size ≤ Tox.Group.maxPassword)
  guard (topic.size ≤ Tox.Group.maxTopic)
  guard (nick.size ≤ Tox.Group.maxNick)
  let moderators ← decodeModerators? modCount.toNat modBytes
  let sharedSignature : Signature ByteArray := ⟨← Fixed.of? sharedSigBytes⟩
  let founder ← Wire.decode (β := ByteArray) (α := Tox.Group.MemberKey ByteArray) founderBytes
  let modListHash : Hash32 ByteArray := ⟨← Fixed.of? modListHashBytes⟩
  let topicSetter ← SignPublicKey.ofBytes? (role := .member) topicSetterBytes
  let topicSignature : Signature ByteArray := ⟨← Fixed.of? topicSigBytes⟩
  let chatKey ← Wire.decode (β := ByteArray) (α := Tox.Group.ChatKey ByteArray) chatKeyBytes
  let selfSeed ← seedOf? selfSecretBytes
  let selfSk := sc.ofBytes selfSeed
  let selfSig : SignPublicKey ByteArray .member := ⟨Primitives.signPublic selfSk⟩
  let selfEnc : PublicKey ByteArray .member :=
    ⟨Primitives.publicKey (Primitives.signBoxSecret (β := ByteArray) selfSk)⟩
  let chatSeed := (seedOf? chatSecretBytes).filter fun seed =>
    Primitives.signPublic (β := ByteArray) (sc.ofBytes seed) == chatKey.signing.bytes
  let group : RawSavedGroup :=
    { disconnected
      shared := { version, founder, maxPeers, name, privacy, password, modListHash, topicLock, voice }
      sharedSignature
      topic := { version := topicVersion, checksum := topicChecksum, topic, setter := topicSetter }
      topicSignature
      moderators
      chatKey
      chatSeed
      selfKey := ⟨selfEnc, selfSig⟩
      selfSeed
      nick
      role
      status
      savedPeers := readSaved saved }
  some (group, pos)

private def putKeys (keys : BoundedArray cap (PublicKey ByteArray role)) (b : ByteArray) : ByteArray :=
  MsgPack.bin b (keys.foldl (· ++ ·.bytes.data) .empty)

/-- Decode keys that follow each other. If there are more than `cap`, only the last ones count. -/
private def keysAt? (cap : Nat) (role : KeyRole) (data : ByteArray) (pos : Nat) :
    Option (BoundedArray cap (PublicKey ByteArray role) × Nat) := do
  let (bytes, pos) ← MsgPack.bin? data pos
  guard (bytes.size % 32 == 0)
  let keys ← (Codec.replicate (bytes.size / 32)
    (Wire.codec (β := ByteArray) (α := PublicKey ByteArray role))).decode bytes
  some (.truncate (keys.extract (keys.size - cap) keys.size), pos)

/-- Encode the `Memory` of all groups without `members`, see `encodeMembers`. Empty if they don't
have any. -/
def encodeMemory (chats : Array RawSavedGroup) : ByteArray :=
  let chats := chats.filter fun g => { g.memory with members := .empty } != {}
  if chats.isEmpty then .empty
  else chats.foldl (init := MsgPack.array .empty chats.size) fun b g =>
    let b := MsgPack.bin (MsgPack.array b 9) g.chatKey.signing.bytes.data
    let b := MsgPack.bin b (g.memory.invitedBy.elim .empty (·.bytes.data))
    let b := putKeys g.memory.invited b
    let b := putKeys g.memory.accepted b
    let b := putKeys g.memory.kicked b
    let b := putKeys g.memory.uninformed b
    let b := MsgPack.bin (MsgPack.bin b g.memory.observers) g.memory.password
    MsgPack.bin b (g.memory.signatures.foldl (· ++ ·.bytes.data) .empty)

private def memoryAt? (data : ByteArray) (pos : Nat) :
    Option (ByteArray × Tox.Group.Memory ByteArray × Nat) := do
  let pos ← MsgPack.arrayOf? data pos 9
  let (chatId, pos) ← MsgPack.bin? data pos
  let (invitedBy, pos) ← keysAt? 1 .identity data pos
  let (invited, pos) ← keysAt? _ _ data pos
  let (accepted, pos) ← keysAt? _ _ data pos
  let (kicked, pos) ← keysAt? _ _ data pos
  let (uninformed, pos) ← keysAt? _ _ data pos
  let (observers, pos) ← MsgPack.bin? data pos
  let (password, pos) ← MsgPack.bin? data pos
  let (bytes, pos) ← MsgPack.bin? data pos
  let signatures ← (Codec.replicate (bytes.size / 64)
    (Wire.codec (β := ByteArray) (α := Signature ByteArray))).decode bytes
  some
    ( chatId
    , { invitedBy := invitedBy.items[0]?, invited, accepted, kicked, uninformed, observers, password
        signatures := .truncate signatures }
    , pos )

/-- Give each group its memory back. We ignore everything after an entry that we can't read. -/
def decodeMemory (data : ByteArray) (s : RawSaved) : RawSaved :=
  match MsgPack.array? data 0 with
  | none => s
  | some (count, start) => go count start s
where
  go : Nat → Nat → RawSaved → RawSaved
    | 0, _, s => s
    | n + 1, pos, s =>
      match memoryAt? data pos with
      | none => s
      | some (chatId, memory, next) =>
        go n next { s with chats := s.chats.map fun g =>
          if g.chatKey.signing.bytes.data == chatId then { g with memory } else g }

/-- Encode the `Memory.members` of all groups. Empty if they don't have any. hs-toxcore reads
`encodeMemory` and only takes groups with the fields that it knows, so these are separate. -/
def encodeMembers (chats : Array RawSavedGroup) : ByteArray :=
  let chats := chats.filter (!·.memory.members.isEmpty)
  if chats.isEmpty then .empty
  else chats.foldl (init := MsgPack.array .empty chats.size) fun b g =>
    putKeys g.memory.members (MsgPack.bin (MsgPack.array b 2) g.chatKey.signing.bytes.data)

/-- Give each group its members back, after `decodeMemory`. We ignore everything after an entry that
we can't read. -/
def decodeMembers (data : ByteArray) (s : RawSaved) : RawSaved :=
  match MsgPack.array? data 0 with
  | none => s
  | some (count, start) => go count start s
where
  entryAt? (pos : Nat) : Option (ByteArray ×
      BoundedArray Tox.Group.maxMembers (PublicKey ByteArray .member) × Nat) := do
    let pos ← MsgPack.arrayOf? data pos 2
    let (chatId, pos) ← MsgPack.bin? data pos
    let (members, pos) ← keysAt? _ _ data pos
    some (chatId, members, pos)
  go : Nat → Nat → RawSaved → RawSaved
    | 0, _, s => s
    | n + 1, pos, s =>
      match entryAt? pos with
      | none => s
      | some (chatId, members, next) =>
        go n next { s with chats := s.chats.map fun g =>
          if g.chatKey.signing.bytes.data != chatId then g
          else { g with memory.members := members } }

/-- Serialise one group as a 1-element MessagePack array (`0x91` followed by the
7-element group array), matching the portable single-group `Groups` save
format. -/
def encodeOne {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ)
    (g : RawSavedGroup) : ByteArray :=
  putOne sc g (MsgPack.array .empty 1)

/-- Decode one group from a 1-element MessagePack array covering all of
`data`. -/
def decodeOne? {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ)
    (data : ByteArray) : Option RawSavedGroup := do
  let pos ← MsgPack.arrayOf? data 0 1
  let (g, pos) ← decodeAt? sc data pos
  guard (pos == data.size)
  some g

private def decodeEntries? {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ)
    (data : ByteArray) :
    Nat → Nat → Array RawSavedGroup → Array ByteArray →
      Option (Array RawSavedGroup × Array ByteArray × Nat)
  | 0, pos, chats, unread => some (chats, unread, pos)
  | k + 1, pos, chats, unread =>
    match decodeAt? sc data pos with
    | some (chat, next) => decodeEntries? sc data k next (chats.push chat) unread
    | none =>
      match MsgPack.skip? data pos maxSkipDepth with
      | some next => decodeEntries? sc data k next chats (unread.push (data.extract pos next))
      | none => none

/-- Serialise a groups save section (empty if there is nothing to save). When
`chats` and `unread` are both empty, any preserved `unreadSection` is returned
unchanged; otherwise `unreadSection` is omitted so only one valid section is
written. -/
def encodeSection {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ)
    (s : RawSaved) : ByteArray :=
  if s.chats.isEmpty && s.unread.isEmpty then
    s.unreadSection.getD .empty
  else
    let head := MsgPack.array .empty (s.chats.size + s.unread.size)
    let body := s.chats.foldl (fun b g => putOne sc g b) head
    s.unread.foldl (· ++ ·) body

/-- Decode a groups save section. Unreadable per-group MessagePack values are
kept in `unread`. If the outer array header fails, an entry cannot be skipped,
or trailing bytes remain, the whole payload is kept in `unreadSection`. -/
def decodeSection {σ : Type} [Primitives ByteArray σ] (sc : SecretCodec σ)
    (data : ByteArray) : RawSaved :=
  let parsed : Option RawSaved := do
    let (count, start) ← MsgPack.array? data 0
    let (chats, unread, pos) ← decodeEntries? sc data count start #[] #[]
    guard (pos == data.size)
    some { chats, unread }
  parsed.getD { unreadSection := some data }

end Group

export Group (RawSavedGroup RawSaved)

end Tox.Save
