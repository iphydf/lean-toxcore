import Tox.Crypto.Box
import Tox.Session.Interface
import Tox.Wire.Packet

/-!
Wire formats for encrypted contact sessions (`0x18`..`0x1c`): cookie exchange,
classic and Noise IK handshakes, and encrypted data packets.
-/

namespace Tox.Session

open Crypto Wire

def cookieSize : Nat := 112
def cookieRequestCipherSize : Nat := 32 + 32 + 8 + macSize
def cookieResponseCipherSize : Nat := cookieSize + 8 + macSize
def handshakePlainSize : Nat := 24 + 32 + 64 + cookieSize
def handshakeCipherSize : Nat := handshakePlainSize + macSize

/-- Supported Noise IK wire protocol version (peer-enforced). -/
def noiseVersion : UInt8 := 1
def noiseStaticCipherSize : Nat := 32 + macSize
def noisePayloadCipherSize : Nat := cookieSize + macSize
def noiseInitBodySize : Nat :=
  1 + cookieSize + 32 + noiseStaticCipherSize + noisePayloadCipherSize
def noiseResponseBodySize : Nat := 1 + 32 + noisePayloadCipherSize

/-- Maximum size of a `0x1b` datagram including the type byte (peer-enforced). -/
def maxCryptoPacket : Nat := 1400

/-- Maximum payload size inside `0x1b` including the inner type byte. -/
def maxCryptoData : Nat := maxDataSize

/-- Padding alignment for `0x1b` payloads (peer-enforced). -/
def cryptoPadding : Nat := 8

/-- Inner `0x1b` control and `Session`-owned packet types. -/
def dataRequest : UInt8 := 1
def dataClose : UInt8 := 2
def dataAlive : UInt8 := 16
def dataShareRelays : UInt8 := 17

def isReliable (type : UInt8) : Bool := 16 ≤ type && type ≤ 191
def isUpperReliable (type : UInt8) : Bool := 18 ≤ type && type ≤ 191
def isUnreliable (type : UInt8) : Bool := 192 ≤ type && type ≤ 254

/-- Opaque 112-byte cookie token. Only the peer that created it can open it. -/
structure Cookie (β : Type) [WireBytes β] where
  bytes : Fixed β cookieSize
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (Cookie β) .bounded :=
  ⟨(Codec.fixed cookieSize).map .mk (·.bytes)⟩

/-- Plaintext stored inside our own cookies (72 bytes). -/
structure CookieContents (β : Type) [WireBytes β] where
  time : UInt64
  identity : PublicKey β .identity
  nodeId : PublicKey β .node
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (CookieContents β) .bounded :=
  ⟨(Codec.u64 ×ᶜ Wire.codec ×ᶜ Wire.codec).map
    (fun (t, i, d) => ⟨t, i, d⟩) (fun c => (c.time, c.identity, c.nodeId))⟩

/-- Plaintext of a `0x18` cookie request (72 bytes; 32 zero padding bytes). -/
structure CookieRequestContents (β : Type) [WireBytes β] where
  identity : PublicKey β .identity
  echo : UInt64
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (CookieRequestContents β) .bounded :=
  ⟨(Wire.codec ×ᶜ Codec.fixed 32 ×ᶜ Codec.u64).map
    (fun (i, _, e) => ⟨i, e⟩) (fun q => (q.identity, Fixed.zero 32, q.echo))⟩

/-- `0x18` cookie request (145 bytes on the wire). -/
structure CookieRequest (β : Type) [WireBytes β] where
  sender : PublicKey β .node
  nonce : Nonce β
  payload : Sealed β (CookieRequestContents β)
  deriving DecidableEq, Repr

/-- Plaintext of a `0x19` cookie response (120 bytes). -/
structure CookieResponseContents (β : Type) [WireBytes β] where
  cookie : Cookie β
  echo : UInt64
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (CookieResponseContents β) .bounded :=
  ⟨(Wire.codec ×ᶜ Codec.u64).map (fun (c, e) => ⟨c, e⟩) (fun a => (a.cookie, a.echo))⟩

/-- `0x19` cookie response (161 bytes on the wire). -/
structure CookieResponse (β : Type) [WireBytes β] where
  nonce : Nonce β
  payload : Sealed β (CookieResponseContents β)
  deriving DecidableEq, Repr

/-- Plaintext of a `0x1a` handshake (232 bytes, sealed under identity keys). -/
structure HandshakeContents (β : Type) [WireBytes β] where
  baseNonce : Nonce β
  sessionKey : PublicKey β .session
  cookieHash : Hash64 β
  cookie : Cookie β
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (HandshakeContents β) .bounded :=
  ⟨(Wire.codec ×ᶜ Wire.codec ×ᶜ Wire.codec ×ᶜ Wire.codec).map
    (fun (n, k, h, c) => ⟨n, k, h, c⟩)
    (fun h => (h.baseNonce, h.sessionKey, h.cookieHash, h.cookie))⟩

/-- `0x1a` crypto handshake (385 bytes on the wire). -/
structure Handshake (β : Type) [WireBytes β] where
  cookie : Cookie β
  nonce : Nonce β
  payload : Sealed β (HandshakeContents β)
  deriving DecidableEq, Repr

/-- `0x1c` Noise IK initiation (322 bytes on the wire, 321-byte body). -/
structure NoiseInitiation (β : Type) [WireBytes β] where
  version : UInt8
  cookie : Cookie β
  ephemeral : PublicKey β .session
  encryptedStatic : Fixed β noiseStaticCipherSize
  encryptedPayload : Fixed β noisePayloadCipherSize
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (NoiseInitiation β) .bounded :=
  ⟨(Codec.u8 ×ᶜ Wire.codec ×ᶜ Wire.codec
      ×ᶜ Codec.fixed noiseStaticCipherSize ×ᶜ Codec.fixed noisePayloadCipherSize).map
    (fun (v, c, e, s, p) => ⟨v, c, e, s, p⟩)
    (fun n => (n.version, n.cookie, n.ephemeral, n.encryptedStatic, n.encryptedPayload))⟩

/-- `0x1c` Noise IK response (162 bytes on the wire, 161-byte body). -/
structure NoiseResponse (β : Type) [WireBytes β] where
  version : UInt8
  ephemeral : PublicKey β .session
  encryptedPayload : Fixed β noisePayloadCipherSize
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (NoiseResponse β) .bounded :=
  ⟨(Codec.u8 ×ᶜ Wire.codec ×ᶜ Codec.fixed noisePayloadCipherSize).map
    (fun (v, e, p) => ⟨v, e, p⟩)
    (fun n => (n.version, n.ephemeral, n.encryptedPayload))⟩

/-- `0x1b` encrypted data packet (28..1400 bytes on the wire). -/
structure CryptoData (β : Type) where
  nonceTail : UInt16
  cipher : β
  deriving DecidableEq

/-- Decrypted payload of a `0x1b` packet. -/
structure DataContents (β : Type) where
  received : UInt32
  number : UInt32
  body : β
  deriving DecidableEq

instance [WireBytes β] : Wire β (DataContents β) .toEnd :=
  ⟨(Codec.u32 ×ᶜ Codec.u32 ×ᶜ Codec.rest).map
    (fun (r, n, b) => ⟨r, n, b⟩) (fun d => (d.received, d.number, d.body))⟩

/-- Outer session packet (`0x18`..`0x1c`). Exact sizes are enforced before
decryption for `0x18`..`0x1a` and `0x1c`. -/
inductive SessionPacket (β : Type) [WireBytes β] where
  | cookieRequest (p : CookieRequest β)
  | cookieResponse (p : CookieResponse β)
  | handshake (p : Handshake β)
  | data (p : CryptoData β)
  | noiseInit (p : NoiseInitiation β)
  | noiseResponse (p : NoiseResponse β)
  deriving DecidableEq

def SessionPacket.kind [WireBytes β] : SessionPacket β → UInt8
  | .cookieRequest _ => PacketType.cookieRequest
  | .cookieResponse _ => PacketType.cookieResponse
  | .handshake _ => PacketType.cryptoHandshake
  | .data _ => PacketType.cryptoData
  | .noiseInit _ | .noiseResponse _ => PacketType.noiseHandshake

/-- Body codec for `0x1c`. Selects initiation (321 bytes) or response (161
bytes) by exact remaining length and rejects any other length. -/
def noisePacketCodec [WireBytes β] : Codec β .toEnd (SessionPacket β) where
  put x acc :=
    match x with
    | .noiseInit p => (Wire.codec (β := β) (α := NoiseInitiation β)).put p acc
    | .noiseResponse p => (Wire.codec (β := β) (α := NoiseResponse β)).put p acc
    | _ => acc
  get data pos stop :=
    if pos ≤ stop && stop - pos == noiseInitBodySize then
      ((Wire.codec (β := β) (α := NoiseInitiation β)).toEnd.get data pos stop).map
        fun (p, pos') => (.noiseInit p, pos')
    else if pos ≤ stop && stop - pos == noiseResponseBodySize then
      ((Wire.codec (β := β) (α := NoiseResponse β)).toEnd.get data pos stop).map
        fun (p, pos') => (.noiseResponse p, pos')
    else none

instance [WireBytes β] : Wire β (SessionPacket β) .toEnd :=
  ⟨.tagged .u8 SessionPacket.kind fun
    | 0x18 =>
      (Wire.codec ×ᶜ Wire.codec ×ᶜ Sealed.fixedCodec cookieRequestCipherSize).toEnd.case
        (fun (s, n, p) => .cookieRequest ⟨s, n, p⟩) fun
        | .cookieRequest p => some (p.sender, p.nonce, p.payload) | _ => none
    | 0x19 =>
      (Wire.codec ×ᶜ Sealed.fixedCodec cookieResponseCipherSize).toEnd.case
        (fun (n, p) => .cookieResponse ⟨n, p⟩) fun
        | .cookieResponse p => some (p.nonce, p.payload) | _ => none
    | 0x1a =>
      (Wire.codec ×ᶜ Wire.codec ×ᶜ Sealed.fixedCodec handshakeCipherSize).toEnd.case
        (fun (c, n, p) => .handshake ⟨c, n, p⟩) fun
        | .handshake p => some (p.cookie, p.nonce, p.payload) | _ => none
    | 0x1b =>
      (Codec.u16 ×ᶜ Codec.rest).filterMap
        (fun (t, c) =>
          let sz := WireBytes.size c
          if sz > 8 + macSize && 1 + 2 + sz ≤ maxCryptoPacket then some (t, c) else none)
        id |>.case (fun (t, c) => .data ⟨t, c⟩) fun
        | .data p => some (p.nonceTail, p.cipher) | _ => none
    | 0x1c => noisePacketCodec
    | _ => .fail⟩

end Tox.Session
