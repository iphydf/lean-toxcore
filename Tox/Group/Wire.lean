import Tox.Group.Interface
import Tox.Wire.Announce
import Tox.Wire.Packet

/-!
Wire formats and protocol constants for new group chats (NGC). Public announce
formats live in `Tox.Wire.Announce` and are reused here without duplication.
-/

namespace Tox.Group

open Crypto Net Wire

/-- Default maximum number of members in a group (peer-enforced default). -/
def defaultMaxPeers : UInt16 := 100
/-- Maximum number of TCP relays shared in one packet (peer-enforced). -/
def sharedRelays : Nat := 3
/-- Maximum payload bytes in one outgoing reliable datagram (peer-enforced). -/
def chunkSize : Nat := 500
/-- Maximum payload bytes in one incoming fragment (peer-enforced). -/
def maxIncomingChunk : Nat := maxMessage
/-- Maximum reassembled reliable payload size in bytes (peer-enforced). -/
def maxDataSize : Nat := 50000
/-- Maximum buffered fragment bytes, including the leading inner type byte. -/
def maxFragmentBuffer : Nat := maxDataSize + 1
/-- Modulus for leading zero padding on encrypted group datagrams. -/
def maxPadding : Nat := 8
/-- Encoded byte length of `SharedState` (peer-enforced). -/
def sharedStateSize : Nat := 192
/-- Encoded byte length of `Sanction` (peer-enforced). -/
def sanctionSize : Nat := 137
/-- Encoded byte length of `Credentials` (peer-enforced). -/
def credentialsSize : Nat := 134

/-- Handshake request step: ask to join the group. -/
def requestInvite : UInt8 := 0
/-- Handshake request step: exchange peer info with an existing member. -/
def requestPeerInfo : UInt8 := 1
/-- Handshake join method: public via the group key. -/
def joinPublic : UInt8 := 0
/-- Handshake join method: private via a contact or saved state. -/
def joinPrivate : UInt8 := 1

/-- Unreliable inner packet types (carried in `0x5c`). -/
def unreliablePing : UInt8 := 0x01
def unreliableAck : UInt8 := 0x02
def unreliableReject : UInt8 := 0x03
/-- Proves that we have the settings. c-toxcore ignores this packet. -/
def unreliableProof : UInt8 := 0x20

/-- Reliable inner packet types (carried in `0x5b`). Custom kinds are also
accepted in `0x5c`. -/
def dataCustomPrivate : UInt8 := 0xee
def dataFragment : UInt8 := 0xef
def dataKeyRotation : UInt8 := 0xf0
def dataRelays : UInt8 := 0xf1
def dataCustom : UInt8 := 0xf2
def dataBroadcast : UInt8 := 0xf3
def dataPeerInfoRequest : UInt8 := 0xf4
def dataPeerInfoResponse : UInt8 := 0xf5
def dataInviteRequest : UInt8 := 0xf6
def dataInviteResponse : UInt8 := 0xf7
def dataSyncRequest : UInt8 := 0xf8
def dataSyncResponse : UInt8 := 0xf9
def dataTopic : UInt8 := 0xfa
def dataSharedState : UInt8 := 0xfb
def dataModList : UInt8 := 0xfc
def dataSanctions : UInt8 := 0xfd
def dataHandshakeAck : UInt8 := 0xff

/-- Leading byte of group packets carried over a contact connection (kind 95). -/
def contactInvite : UInt8 := 0xfe

/-- Subtypes of contact-carried group packets. -/
def inviteNew : UInt8 := 0
def inviteAccepted : UInt8 := 1
def inviteConfirmed : UInt8 := 2
def inviteProbe : UInt8 := 3
def inviteProbeResponse : UInt8 := 4

/-- Broadcast subtypes carried inside `dataBroadcast`. -/
def castStatus : UInt8 := 0
def castNick : UInt8 := 1
def castMessage : UInt8 := 2
def castAction : UInt8 := 3
def castPrivate : UInt8 := 4
def castExit : UInt8 := 5
def castKick : UInt8 := 6
def castSetModerator : UInt8 := 7
def castSetObserver : UInt8 := 8

/-- Bit flags for `dataSyncRequest`. -/
def syncPeers : UInt16 := 1
def syncTopic : UInt16 := 2
def syncState : UInt16 := 4

/-- True when `a` has at least the rank of `b`. -/
def Role.atLeast (a b : Role) : Bool :=
  a.toUInt8 ≤ b.toUInt8

/-- True when a member with `role` may send public group messages. -/
def Voice.allows (voice : Voice) (role : Role) : Bool :=
  match voice with
  | .all => role.atLeast .user
  | .moderators => role.atLeast .moderator
  | .founder => role == .founder

/-- True when the saved peer has a direct address or a relay. -/
def SavedPeer.valid [WireBytes β] (p : SavedPeer β) : Bool :=
  p.addr.isSome || p.relay.isSome

/-- Contribution of one member to the ping roles checksum. -/
def roleValue [WireBytes β] [Primitives β σ] (role : Role) (key : PublicKey β .member) : UInt16 :=
  role.toUInt8.toUInt16 + key.firstByte.toUInt16

/-- 2-byte XOR checksum of a topic byte string. -/
def topicChecksum [WireBytes β] [Primitives β σ] (topic : ByteArray) : UInt16 :=
  Crypto.xorChecksum (WireBytes.ofBytes (β := β) topic)

/-- SHA-256 digest used by contact membership probes. -/
def probeDigest [WireBytes β] [Primitives β σ] (chatId : GroupId β) (salt : Fixed β 32) :
    Hash32 β :=
  Crypto.sha256 (chatId.bytes.data ++ salt.data)

/-- Size of the masked part of a probe. It contains the signing key and signature of the sender. -/
def probeProofSize : Nat := 32 + 64

/-- Get the bytes that we sign in a probe for `contact`. Nobody else can use this probe. -/
def probeContents [WireBytes β] (chatId : GroupId β) (salt : Fixed β 32)
    (contact : PublicKey β .identity) : β :=
  chatId.bytes.data ++ salt.data ++ contact.bytes.data

/-- Hide the sender of a probe from those who don't know the group ID. Doing it again shows it. -/
def maskProbe [WireBytes β] [Primitives β σ] (chatId : GroupId β) (salt : Fixed β 32) (data : β) :
    β :=
  let block (n : UInt8) : β :=
    (Crypto.sha256 (WireBytes.push WireBytes.empty n ++ chatId.bytes.data ++ salt.data)).bytes.data
  match WireBytes.toBytes? (block 0 ++ block 1 ++ block 2), WireBytes.toBytes? data with
  | some mask, some raw => WireBytes.ofBytes ⟨Array.zipWith (· ^^^ ·) mask.data raw.data⟩
  | _, _ => data

/-- Open a probe for this group. Returns the keys of the sender. -/
def openProbe [WireBytes β] [Primitives β σ] (chatId : GroupId β) (self : PublicKey β .identity)
    (salt : Fixed β 32) (digest : Hash32 β) (proof : Fixed β probeProofSize) :
    Option (MemberKey β) := do
  guard (probeDigest chatId salt == digest)
  let shown := maskProbe chatId salt proof.data
  let signing : SignPublicKey β .member := ⟨← Fixed.slice? shown 0 32⟩
  let sig : Signature β := ⟨← Fixed.slice? shown 32 64⟩
  let encryption ← signing.boxKey
  guard (signing.verify (probeContents chatId salt self) sig)
  return ⟨encryption, signing⟩

/-- Compute a digest that proves that the sender has the settings with this signature. It doesn't help
to guess the password. -/
def settingsProof [WireBytes β] [Primitives β σ] (signature : Signature β)
    (sender receiver : PublicKey β .member) : Hash32 β :=
  Crypto.sha256 (signature.bytes.data ++ sender.bytes.data ++ receiver.bytes.data)

/-- Codec for an `unreliableProof` body: settings version and digest. -/
def proofCodec [WireBytes β] : Codec β .toEnd (UInt32 × Hash32 β) :=
  (Codec.u32 ×ᶜ Wire.codec).toEnd

/-- A 16-bit length followed by a fixed `size`-byte zero-padded field.
If `strict` is true, decoding rejects lengths above `size`. Otherwise we clamp
longer lengths to `size`. We ignore trailing padding bytes on decode so
`Codec.withRaw` can keep non-canonical founder bytes. -/
def paddedRaw [WireBytes β] (size : Nat) (strict : Bool := false) : Codec β .bounded β where
  put x acc :=
    let x := WireBytes.slice x 0 size
    let len := WireBytes.size x
    let acc := Codec.u16.put len.toUInt16 acc
    let acc := acc ++ x
    acc ++ (WireBytes.zeros (size - len)).1
  get data pos stop := do
    let (length, pos') ← Codec.u16.get data pos stop
    guard (pos' + size ≤ stop && pos' + size ≤ WireBytes.size data)
    guard (!strict || length.toNat ≤ size)
    some (WireBytes.slice data pos' (pos' + min length.toNat size), pos' + size)

/-- Like `paddedRaw`, but only accepts concrete literal bytes. -/
def padded [WireBytes β] (size : Nat) (strict : Bool := false) : Codec β .bounded ByteArray :=
  (paddedRaw size strict).filterMap WireBytes.toBytes? WireBytes.ofBytes

/-- Public profile info (nickname and status) shared by a group member. -/
structure PeerInfo where
  nick : ByteArray
  status : Status
  deriving DecidableEq

/-- Encoded size of `PeerInfo`. -/
def peerInfoSize : Nat := 2 + maxNick + 1

/-- Encoded size of the group password in front of `PeerInfo` and other packets. -/
def passwordFieldSize : Nat := 2 + maxPassword

instance [WireBytes β] : Wire β PeerInfo .bounded :=
  ⟨(padded maxNick ×ᶜ Codec.u8.filterMap Status.ofUInt8? Status.toUInt8).map
    (fun (n, s) => ⟨n, s⟩) (fun p => (p.nick, p.status))⟩

namespace SharedState

variable {β : Type} [WireBytes β]

/-- Check field bounds matching c-toxcore `validate_gc_shared_state`. -/
def valid (s : SharedState β) : Bool :=
  s.maxPeers > 0 && s.name.size > 0 && s.name.size ≤ maxName
    && WireBytes.size s.password ≤ maxPassword

/-- Wire codec for `SharedState`. Rejects `privacy` outside 0..1 and `voice`
outside 0..2, matching c-toxcore `validate_gc_shared_state`. -/
def codec : Codec β .bounded (SharedState β) :=
  let privacyC := Codec.u8.filterMap Privacy.ofUInt8? Privacy.toUInt8
  let voiceC := Codec.u8.filterMap Voice.ofUInt8? Voice.toUInt8
  (Codec.u32 ×ᶜ Wire.codec ×ᶜ Codec.u16 ×ᶜ padded maxName ×ᶜ privacyC
      ×ᶜ paddedRaw maxPassword true ×ᶜ Wire.codec ×ᶜ Codec.u32 ×ᶜ voiceC).map
    (fun (v, f, m, n, p, pw, h, l, vo) => ⟨v, f, m, n, p, pw, h, l, vo⟩)
    (fun s => (s.version, s.founder, s.maxPeers, s.name, s.privacy, s.password,
      s.modListHash, s.topicLock, s.voice))

instance : Wire β (SharedState β) .bounded := ⟨codec⟩

end SharedState

/-- Decoded `SharedState` paired with its signature and exact signed wire slice
so forwarding never invalidates a signature over non-canonical padding. -/
structure SignedShared (β : Type) [WireBytes β] where
  state : SharedState β
  signature : Signature β
  raw : β
  deriving DecidableEq

namespace SignedShared

variable {β : Type} [WireBytes β]

def ofCanonical (state : SharedState β) (signature : Signature β) : SignedShared β :=
  ⟨state, signature, Wire.encode state⟩

def codec : Codec β .bounded (SignedShared β) :=
  (Wire.codec ×ᶜ Codec.withRaw SharedState.codec).map
    (fun (sig, st, raw) => ⟨st, sig, raw⟩)
    (fun s => (s.signature, s.state, s.raw))

instance : Wire β (SignedShared β) .bounded := ⟨codec⟩

end SignedShared

namespace TopicInfo

variable {β : Type} [WireBytes β]

private def textCodec : Codec β .bounded ByteArray where
  put x acc :=
    let x := x.extract 0 maxTopic
    Codec.u16.put x.size.toUInt16 acc ++ WireBytes.ofBytes x
  get data pos stop := do
    let (length, pos') ← Codec.u16.get data pos stop
    let len := length.toNat
    guard (len ≤ maxTopic && pos' + len ≤ stop && pos' + len ≤ WireBytes.size data)
    let raw ← WireBytes.toBytes? (WireBytes.slice data pos' (pos' + len))
    some (raw, pos' + len)

def codec : Codec β .bounded (TopicInfo β) :=
  (Codec.u32 ×ᶜ Codec.u16 ×ᶜ textCodec ×ᶜ Wire.codec).map
    (fun (v, c, t, s) => ⟨v, c, t, s⟩)
    (fun t => (t.version, t.checksum, t.topic, t.setter))

instance : Wire β (TopicInfo β) .bounded := ⟨codec⟩

end TopicInfo

/-- Decoded `TopicInfo` paired with its signature and exact signed wire slice. -/
structure SignedTopic (β : Type) [WireBytes β] where
  info : TopicInfo β
  signature : Signature β
  raw : β
  deriving DecidableEq

namespace SignedTopic

variable {β : Type} [WireBytes β]

def ofCanonical (info : TopicInfo β) (signature : Signature β) : SignedTopic β :=
  ⟨info, signature, Wire.encode info⟩

def codec : Codec β .bounded (SignedTopic β) :=
  (Wire.codec ×ᶜ Codec.withRaw TopicInfo.codec).map
    (fun (sig, info, raw) => ⟨info, sig, raw⟩)
    (fun t => (t.signature, t.info, t.raw))

instance : Wire β (SignedTopic β) .bounded := ⟨codec⟩

end SignedTopic

/-- Sanction restricting a member to read-only (observer) status. -/
structure Sanction (β : Type) [WireBytes β] where
  setter : SignPublicKey β .member
  time : UInt64
  target : PublicKey β .member
  signature : Signature β
  deriving DecidableEq, Repr

namespace Sanction

variable {β : Type} [WireBytes β]

/-- Serialise the 73 sanction bytes covered by `signature`. -/
def signedBytes (setter : SignPublicKey β .member) (time : UInt64)
    (target : PublicKey β .member) : β :=
  let c : Codec β .bounded (Unit × SignPublicKey β .member × UInt64 × PublicKey β .member) :=
    Codec.const 0 ×ᶜ Wire.codec ×ᶜ Codec.u64 ×ᶜ Wire.codec
  c.encode ((), setter, time, target)

instance : Wire β (Sanction β) .bounded :=
  ⟨(Codec.const 0 ×ᶜ Wire.codec ×ᶜ Codec.u64 ×ᶜ Wire.codec ×ᶜ Wire.codec).map
    (fun (_, s, t, k, sig) => ⟨s, t, k, sig⟩)
    (fun s => ((), s.setter, s.time, s.target, s.signature))⟩

end Sanction

/-- Signed credentials for a sanction list, signed by the last editor. -/
structure Credentials (β : Type) [WireBytes β] where
  version : UInt32
  hash : Hash32 β
  checksum : UInt16
  signer : SignPublicKey β .member
  signature : Signature β
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (Credentials β) .bounded :=
  ⟨(Codec.u32 ×ᶜ Wire.codec ×ᶜ Codec.u16 ×ᶜ Wire.codec ×ᶜ Wire.codec).map
    (fun (v, h, c, k, s) => ⟨v, h, c, k, s⟩)
    (fun c => (c.version, c.hash, c.checksum, c.signer, c.signature))⟩

/-- Sanction list paired with its signed credentials. -/
structure SanctionList (β : Type) [WireBytes β] where
  sanctions : BoundedArray maxSanctions (Sanction β)
  credentials : Credentials β
  deriving DecidableEq

namespace SanctionList

variable {β : Type} [WireBytes β]

/-- Codec for an exact known `count` of sanctions followed by credentials. -/
def exactCodec (count : Nat) : Codec β .bounded (SanctionList β) :=
  if count ≤ maxSanctions then
    let items := (Codec.replicate count (Wire.codec (β := β) (α := Sanction β))).filterMap
      BoundedArray.ofArray? (·.items)
    (items ×ᶜ Wire.codec).map (fun (s, c) => ⟨s, c⟩) (fun l => (l.sanctions, l.credentials))
  else .fail

/-- Codec for a `dataSanctions` payload: `u16` count, exact sanctions, then
credentials. -/
def packetCodec : Codec β .bounded (SanctionList β) :=
  let count := Codec.u16.map (·.toNat) (·.toUInt16)
  (Codec.bounded maxSanctions count Wire.codec ×ᶜ Wire.codec).map
    (fun (s, c) => ⟨s, c⟩) (fun l => (l.sanctions, l.credentials))

end SanctionList

/-- Codec for a `dataModList` payload: `u16` count followed by signing keys. -/
def modListCodec [WireBytes β] :
    Codec β .bounded (BoundedArray maxModerators (SignPublicKey β .member)) :=
  Codec.bounded maxModerators (Codec.u16.map (·.toNat) (·.toUInt16)) Wire.codec

/-- Codec for up to `sharedRelays` packed relay entries extending to the end. -/
def relaysCodec [WireBytes β] : Codec β .toEnd (BoundedArray sharedRelays (AnyNode β)) :=
  Codec.untilEndBounded sharedRelays Wire.codec

/-- Codec for a `unreliableAck` body: flag (0 ack, 1 resend request) and sequence. -/
def ackCodec [WireBytes β] : Codec β .bounded (UInt8 × UInt64) :=
  Codec.u8 ×ᶜ Codec.u64

/-- Codec for a `dataKeyRotation` body: response flag and session public key. -/
def keyRotationCodec [WireBytes β] : Codec β .bounded (UInt8 × PublicKey β .session) :=
  Codec.u8 ×ᶜ Wire.codec

/-- Handshake payload exchanged between two members to open a session. -/
structure Handshake (β : Type) [WireBytes β] where
  response : Bool
  session : PublicKey β .session
  sig : SignPublicKey β .member
  request : UInt8
  join : UInt8
  relay : Option (AnyNode β) := none
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (Handshake β) .toEnd where
  codec :=
    { put := fun h acc =>
        let acc := WireBytes.push acc (if h.response then 1 else 0)
        let acc := Wire.codec.put h.sig (Wire.codec.put h.session acc)
        let acc := WireBytes.push (WireBytes.push acc h.request) h.join
        match h.relay with
        | some relay => Wire.codec.put relay acc
        | none => acc
      get := fun data pos stop => do
        let (kind, pos) ← Codec.u8.get data pos stop
        guard (kind ≤ 1)
        let (session, pos) ← (Wire.codec (α := PublicKey β .session)).get data pos stop
        let (sig, pos) ← (Wire.codec (α := SignPublicKey β .member)).get data pos stop
        let (request, pos) ← Codec.u8.get data pos stop
        let (join, pos) ← Codec.u8.get data pos stop
        guard (join ≤ joinPrivate)
        let relay := ((Wire.codec (α := AnyNode β)).get data pos stop).map (·.1)
        some (⟨kind == 1, session, sig, request, join, relay⟩, stop) }

/-- Number of leading zero padding bytes added to obscure payload length. -/
def paddingFor (length max : Nat) : Nat :=
  if length ≥ max then 0 else (max - length) % maxPadding

/-- Decrypted group datagram payload with optional reliable sequence number. -/
structure Plain (β : Type) where
  type : UInt8
  number : Option UInt64
  data : β
  deriving DecidableEq

namespace Plain

variable {β : Type} [WireBytes β]

def codec (reliable : Bool) : Codec β .toEnd (Plain β) where
  put p acc :=
    let cap := if reliable then chunkSize else maxCustom
    let acc := acc ++ (WireBytes.zeros (paddingFor (WireBytes.size p.data) cap)).1
    let acc := WireBytes.push acc p.type
    let acc := match p.number with
      | some number => if reliable then Codec.u64.put number acc else acc
      | none => acc
    acc ++ p.data
  get data pos stop := do
    guard (pos ≤ stop && stop ≤ WireBytes.size data)
    let (start, kind) ← WireBytes.firstNonZero? data pos stop
    if reliable then
      let (number, bodyPos) ← Codec.u64.get data (start + 1) stop
      some (⟨kind, some number, WireBytes.slice data bodyPos stop⟩, stop)
    else
      some (⟨kind, none, WireBytes.slice data (start + 1) stop⟩, stop)

def encode (p : Plain β) : β :=
  (codec p.number.isSome).encode p

def decode? (bytes : β) (reliable : Bool) : Option (Plain β) :=
  (codec reliable).decode bytes

end Plain

/-- Outer datagram exchanged between two group members (`0x5a` to `0x5c`). -/
inductive Packet (β : Type) [WireBytes β] where
  | handshake (sender target : PublicKey β .member) (nonce : Nonce β) (cipher : β)
  | data (reliable : Bool) (sender : PublicKey β .member) (nonce : Nonce β) (cipher : β)
  deriving DecidableEq

namespace Packet

variable {β : Type} [WireBytes β]

def type : Packet β → UInt8
  | .handshake .. => PacketType.groupHandshake
  | .data true .. => PacketType.groupReliable
  | .data false .. => PacketType.groupUnreliable

def codec : Codec β .toEnd (Packet β) :=
  let hs : Codec β .toEnd (Packet β) :=
    (Wire.codec ×ᶜ Wire.codec ×ᶜ Wire.codec ×ᶜ Codec.rest).case
      (fun (s, t, n, c) => .handshake s t n c)
      (fun | .handshake s t n c => some (s, t, n, c) | _ => none)
  let dat (reliable : Bool) : Codec β .toEnd (Packet β) :=
    (Wire.codec ×ᶜ Wire.codec ×ᶜ Codec.rest).case
      (fun (s, n, c) => .data reliable s n c)
      (fun | .data l s n c => if l == reliable then some (s, n, c) else none | _ => none)
  Codec.tagged Codec.u8 type fun k =>
    if k == PacketType.groupHandshake then hs
    else if k == PacketType.groupReliable then dat true
    else if k == PacketType.groupUnreliable then dat false
    else .fail

instance : Wire β (Packet β) .toEnd := ⟨codec⟩

end Packet

/-- Periodic ping used by members to detect stale group state. -/
structure Ping where
  peersChecksum : UInt16
  peerCount : UInt16
  stateVersion : UInt32
  credentialsVersion : UInt32
  rolesChecksum : UInt16
  topicVersion : UInt32
  topicChecksum : UInt16
  addr : Option SocketAddr := none
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β Ping .toEnd where
  codec :=
    let fixed :=
      Codec.u16 ×ᶜ Codec.u16 ×ᶜ Codec.u32 ×ᶜ Codec.u32 ×ᶜ Codec.u16 ×ᶜ Codec.u32 ×ᶜ Codec.u16
    { put := fun p acc =>
        let acc := fixed.put (p.peersChecksum, p.peerCount, p.stateVersion, p.credentialsVersion,
          p.rolesChecksum, p.topicVersion, p.topicChecksum) acc
        match p.addr with
        | some addr => (SocketAddr.packed .udp).put addr acc
        | none => acc
      get := fun data pos stop => do
        let ((pc, n, sv, cv, rc, tv, tc), pos) ← fixed.get data pos stop
        let addr := ((SocketAddr.packed .udp).get data pos stop).map (·.1)
        some (⟨pc, n, sv, cv, rc, tv, tc, addr⟩, stop) }

/-- Codec for a knock. This is an `unreliablePing` that contains only a number. Each knock has a
higher number than the last one. c-toxcore ignores it. -/
def knockCodec [WireBytes β] : Codec β .toEnd UInt64 :=
  Codec.u64.toEnd

/-- Group packet carried inside a contact reliable packet of kind 95. -/
inductive ContactPacket (β : Type) [WireBytes β] where
  | invite (data : InviteData β) (name : ByteArray)
  | accepted (chatId : GroupId β) (peer : PublicKey β .member)
  | confirmed (chatId : GroupId β) (peer : PublicKey β .member)
      (relays : BoundedArray sharedRelays (AnyNode β))
  | probe (salt : Fixed β 32) (digest : Hash32 β) (proof : Fixed β probeProofSize)
  | probeResponse (chatId : GroupId β) (peer : PublicKey β .member)
      (relays : BoundedArray sharedRelays (AnyNode β))
  deriving DecidableEq

namespace ContactPacket

variable {β : Type} [WireBytes β]

private def subtype : ContactPacket β → UInt8
  | .invite .. => inviteNew
  | .accepted .. => inviteAccepted
  | .confirmed .. => inviteConfirmed
  | .probe .. => inviteProbe
  | .probeResponse .. => inviteProbeResponse

private def nameTail : Codec β .toEnd ByteArray where
  put name acc := acc ++ WireBytes.ofBytes (name.extract 0 maxName)
  get data pos stop := do
    guard (pos < stop && stop ≤ WireBytes.size data)
    let endPos := min stop (pos + maxName)
    let raw ← WireBytes.toBytes? (WireBytes.slice data pos endPos)
    guard (!raw.isEmpty)
    some (raw, stop)

private def relayTail : Codec β .toEnd (BoundedArray sharedRelays (AnyNode β)) where
  put rs acc := (relaysCodec (β := β)).put rs acc
  get data pos stop := do
    guard (pos ≤ stop && stop ≤ WireBytes.size data)
    let tail := WireBytes.slice data pos stop
    some (Codec.decodePrefix sharedRelays (Wire.codec (α := AnyNode β)) tail, stop)

private def ignoreTail : Codec β .toEnd Unit where
  put _ acc := acc
  get _ pos stop := if pos ≤ stop then some ((), stop) else none

def codec : Codec β .toEnd (ContactPacket β) :=
  let body : Codec β .toEnd (ContactPacket β) :=
    Codec.tagged Codec.u8 subtype fun t =>
      if t == inviteNew then
        (Wire.codec ×ᶜ nameTail).case
          (fun (d, n) => .invite d n)
          (fun | .invite d n => some (d, n) | _ => none)
      else if t == inviteAccepted then
        (Wire.codec ×ᶜ Wire.codec ×ᶜ ignoreTail).case
          (fun (c, p, _) => .accepted c p)
          (fun | .accepted c p => some (c, p, ()) | _ => none)
      else if t == inviteConfirmed then
        (Wire.codec ×ᶜ Wire.codec ×ᶜ relayTail).case
          (fun (c, p, rs) => .confirmed c p rs)
          (fun | .confirmed c p rs => some (c, p, rs) | _ => none)
      else if t == inviteProbe then
        (Codec.fixed 32 ×ᶜ Wire.codec ×ᶜ Codec.fixed probeProofSize ×ᶜ ignoreTail).case
          (fun (s, d, p, _) => .probe s d p)
          (fun | .probe s d p => some (s, d, p, ()) | _ => none)
      else if t == inviteProbeResponse then
        (Wire.codec ×ᶜ Wire.codec ×ᶜ relayTail).case
          (fun (c, p, rs) => .probeResponse c p rs)
          (fun | .probeResponse c p rs => some (c, p, rs) | _ => none)
      else .fail
  (Codec.const contactInvite ×ᶜ body).map (·.2) (fun p => ((), p))

instance : Wire β (ContactPacket β) .toEnd := ⟨codec⟩

end ContactPacket

end Tox.Group
