import Tox.Crypto.Box
import Tox.Wire.Common
import Tox.Wire.Packet

/-! Wire formats for DHT packets, NAT ping payloads, and local peer discovery. -/

namespace Tox.Overlay

open Crypto Net Wire

structure PingRequest where
  id : RequestId
  deriving DecidableEq, Repr

structure PingResponse where
  id : RequestId
  deriving DecidableEq, Repr

/-- Ask a DHT node for the nodes closest to `target`. -/
structure NodesRequest (β : Type) [WireBytes β] where
  target : PublicKey β .node
  id : RequestId
  deriving DecidableEq, Repr

/-- Non-empty list of up to `maxSentNodes` nodes returned for a request. -/
structure NodesResponse (β : Type) [WireBytes β] where
  nodes : BoundedArray maxSentNodes (NodeInfo β)
  id : RequestId
  deriving DecidableEq, Repr

-- The leading byte separates a ping request from a ping response because both
-- directions share one symmetric key.
instance [WireBytes β] : Wire β PingRequest .bounded :=
  ⟨(Codec.const 0 ×ᶜ Wire.codec).map (fun (_, id) => ⟨id⟩) (fun p => ((), p.id))⟩

instance [WireBytes β] : Wire β PingResponse .bounded :=
  ⟨(Codec.const 1 ×ᶜ Wire.codec).map (fun (_, id) => ⟨id⟩) (fun p => ((), p.id))⟩

instance [WireBytes β] : Wire β (NodesRequest β) .bounded :=
  ⟨(Wire.codec ×ᶜ Wire.codec).map (fun (t, id) => ⟨t, id⟩) (fun r => (r.target, r.id))⟩

/-- Empty responses are rejected; a node with no known peers sends nothing. -/
instance [WireBytes β] : Wire β (NodesResponse β) .bounded :=
  ⟨(Codec.bounded maxSentNodes (Codec.u8.map (·.toNat) (·.toUInt8)) Wire.codec ×ᶜ Wire.codec).filterMap
    (fun (n, id) => if n.isEmpty then none else some ⟨n, id⟩) (fun r => (r.nodes, r.id))⟩

/-- Encrypted payload sent directly between two DHT nodes. -/
structure Envelope (β : Type) [WireBytes β] (α : Type) where
  sender : PublicKey β .node
  nonce : Nonce β
  payload : Sealed β α
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (Envelope β α) .toEnd :=
  ⟨(Wire.codec ×ᶜ Wire.codec ×ᶜ Wire.codec).map
    (fun (s, n, p) => ⟨s, n, p⟩) (fun e => (e.sender, e.nonce, e.payload))⟩

namespace Envelope

/-- Open an envelope with a derived shared key. -/
@[inline] def «open» {β σ α : Type} {s : Span} [WireBytes β] [Primitives β σ] [Wire β α s]
    (key : SharedKey σ) (e : Envelope β α) : Option α :=
  e.payload.open key e.nonce

end Envelope

/-- Wire header size of a `0x20` DHT request: kind, recipient, sender, nonce. -/
def requestHeaderSize : Nat := 1 + 32 + 32 + 24

/-- Minimum ciphertext size of a `0x20` DHT request (MAC plus at least one byte). -/
def minRequestCipher : Nat := macSize + 1

/-- Maximum total size of a `0x20` DHT request accepted locally or sent, including the type byte. -/
def maxRequestLocal : Nat := 1024

/-- Maximum total size of a `0x20` DHT request forwarded, including the type byte. -/
def maxRequestForward : Nat := 1024 + macSize

/-- Routed DHT request addressed to `to`. Intermediate nodes forward it without decrypting. -/
structure DhtRequest (β : Type) [WireBytes β] where
  to : PublicKey β .node
  sender : PublicKey β .node
  nonce : Nonce β
  payload : Sealed β (RequestBody β)
  deriving DecidableEq, Repr

namespace DhtRequest

variable {β : Type} [WireBytes β]

/-- Total wire size including the leading `0x20` packet type byte. -/
@[inline] def totalSize (r : DhtRequest β) : Nat :=
  requestHeaderSize + WireBytes.size r.payload.cipher

/-- True when `r` satisfies the wire bounds for forwarding. -/
@[inline] def canForward (r : DhtRequest β) : Bool :=
  minRequestCipher ≤ WireBytes.size r.payload.cipher && r.totalSize ≤ maxRequestForward

/-- True when `r` satisfies the wire bounds for local delivery. -/
@[inline] def canDeliverLocal (r : DhtRequest β) : Bool :=
  minRequestCipher ≤ WireBytes.size r.payload.cipher && r.totalSize ≤ maxRequestLocal

/-- True when `body` is non-empty and fits within `maxRequestLocal` once sealed. -/
@[inline] def canSendBody (body : RequestBody β) : Bool :=
  !WireBytes.isEmpty body.data
    && requestHeaderSize + 1 + WireBytes.size body.data + macSize ≤ maxRequestLocal

end DhtRequest

instance [WireBytes β] : Wire β (DhtRequest β) .toEnd :=
  ⟨(Wire.codec ×ᶜ Wire.codec ×ᶜ Wire.codec ×ᶜ Wire.codec).filterMap
    (fun (t, s, n, p) =>
      let r : DhtRequest β := ⟨t, s, n, p⟩
      if r.canForward then some r else none)
    (fun r => (r.to, r.sender, r.nonce, r.payload))⟩

/-- Top-level DHT UDP packet. -/
inductive DhtPacket (β : Type) [WireBytes β] where
  | pingRequest (e : Envelope β PingRequest)
  | pingResponse (e : Envelope β PingResponse)
  | nodesRequest (e : Envelope β (NodesRequest β))
  | nodesResponse (e : Envelope β (NodesResponse β))
  | request (r : DhtRequest β)
  deriving DecidableEq, Repr

namespace DhtPacket

variable {β : Type} [WireBytes β]

def type : DhtPacket β → UInt8
  | pingRequest _ => PacketType.pingRequest
  | pingResponse _ => PacketType.pingResponse
  | nodesRequest _ => PacketType.nodesRequest
  | nodesResponse _ => PacketType.nodesResponse
  | request _ => PacketType.dhtRequest

/-- Claimed sender node ID from the unencrypted header. -/
def sender : DhtPacket β → PublicKey β .node
  | pingRequest e | pingResponse e | nodesRequest e | nodesResponse e => e.sender
  | request r => r.sender

end DhtPacket

instance [WireBytes β] : Wire β (DhtPacket β) .toEnd :=
  ⟨.tagged .u8 DhtPacket.type fun tag =>
    if tag == PacketType.pingRequest then
      Wire.codec.case .pingRequest fun | .pingRequest e => some e | _ => none
    else if tag == PacketType.pingResponse then
      Wire.codec.case .pingResponse fun | .pingResponse e => some e | _ => none
    else if tag == PacketType.nodesRequest then
      Wire.codec.case .nodesRequest fun | .nodesRequest e => some e | _ => none
    else if tag == PacketType.nodesResponse then
      Wire.codec.case .nodesResponse fun | .nodesResponse e => some e | _ => none
    else if tag == PacketType.dhtRequest then
      Wire.codec.case .request fun | .request r => some r | _ => none
    else .fail⟩

/-- Wire format for a `0x21` local peer discovery broadcast carrying a DHT public key. -/
def localDiscoveryCodec [WireBytes β] : Codec β .toEnd (PublicKey β .node) :=
  (Codec.const PacketType.localDiscovery ×ᶜ Wire.codec).toEnd.map (·.2) ((), ·)

/-- Wire format for the 9-byte payload inside a NAT ping DHT request. -/
def natPingCodec [WireBytes β] : Codec β .toEnd (UInt8 × UInt64) :=
  (Codec.u8 ×ᶜ Codec.u64).toEnd

/-- Build a NAT ping request (kind 0) or response (kind 1) body. -/
def natPingBody [WireBytes β] (type : UInt8) (id : UInt64) : RequestBody β :=
  ⟨PacketType.innerNatPing, natPingCodec.encode (type, id)⟩

end Tox.Overlay
