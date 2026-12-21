import Tox.Crypto.Box
import Tox.Wire.Common
import Tox.Wire.Packet

/-!
Onion routing and announce wire formats shared by `OnionRouter` and `Rendezvous`.
-/

namespace Tox.Wire

open Crypto Net

/-- Fixed 19-byte address encoding. IPv4 and IPv6 share the same width. -/
def onionAddr [WireBytes β] : Codec β .bounded SocketAddr :=
  let v4 : Codec β .bounded (Bytes 4) :=
    (Codec.bytes 4 ×ᶜ Codec.fixed 12).map (·.1) (·, Fixed.zero 12)
  Codec.tagged .u8 (fun (a : SocketAddr) => match a.ip with | .v4 _ => 2 | .v6 _ => 10) fun
    | 2 => (v4 ×ᶜ Codec.u16).map (fun (a, p) => ⟨.v4 a, p⟩) fun
      | ⟨.v4 a, p⟩ => (a, p)
      | ⟨.v6 _, p⟩ => (default, p)
    | 10 => (Codec.bytes 16 ×ᶜ Codec.u16).map (fun (a, p) => ⟨.v6 a, p⟩) fun
      | ⟨.v6 a, p⟩ => (a, p)
      | ⟨.v4 _, p⟩ => (default, p)
    | _ => .fail

/-- Bytes added to the return path by each hop (nonce + 19B addr + MAC). -/
def returnSize : Nat := 24 + 19 + macSize

/-- Per-hop forward overhead (32B key + 19B addr + 16B MAC). -/
def onionSendBase : Nat := 32 + 19 + macSize

/-- Return path of a packet that passed `hops` nodes. -/
abbrev Return (β : Type) [WireBytes β] (hops : Nat) := Fixed β (returnSize * hops)

/-- Maximum onion datagram size in bytes (peer-enforced). -/
def maxOnionPacket : Nat := 1400

/-- Maximum received announce request size before decryption (peer-enforced). -/
def maxAnnounceRequestRecv : Nat := 490

/-- Maximum plaintext size of an onion data request (peer-enforced). -/
def maxOnionDataPlain : Nat := 1021

/-- Decrypted onion layer for one hop. -/
structure Hop (β : Type) where
  to : SocketAddr
  next : β
  deriving DecidableEq

instance [WireBytes β] : Wire β (Hop β) .toEnd :=
  ⟨(onionAddr ×ᶜ Codec.rest).map (fun (a, n) => ⟨a, n⟩) (fun h => (h.to, h.next))⟩

/-- Payload after the address in the first two onion layers. -/
structure Inner (β : Type) [WireBytes β] where
  key : PublicKey β .onion
  payload : Sealed β (Hop β)
  deriving DecidableEq

instance [WireBytes β] : Wire β (Inner β) .toEnd :=
  ⟨(Wire.codec ×ᶜ Wire.codec).map (fun (k, p) => ⟨k, p⟩) (fun i => (i.key, i.payload))⟩

/-- Forward onion request that has passed `hops` nodes. -/
structure OnionRequest (β : Type) [WireBytes β] (hops : Nat) where
  nonce : Nonce β
  key : PublicKey β .onion
  payload : Sealed β (Hop β)
  returnPath : Return β hops
  deriving DecidableEq

/-- Reverse onion response with `hops` nodes left to traverse. -/
structure OnionResponse (β : Type) [WireBytes β] (hops : Nat) where
  returnPath : Return β hops
  data : β
  deriving DecidableEq

/-- Origin of an onion request: UDP socket address or accepted TCP stream ID. -/
inductive ReturnTo where
  | addr (addr : SocketAddr)
  | client (acceptedNumber : UInt64)
  deriving DecidableEq, Repr

def ReturnTo.streamId (n : UInt64) : StreamId := ⟨true, n⟩

/-- Fixed 19-byte encoding matching `onionAddr` (local to the node that wrote it). -/
def returnTo [WireBytes β] : Codec β .bounded ReturnTo :=
  .dispatch (fun | .addr a => (match a.ip with | .v4 _ => 2 | .v6 _ => 10) | .client _ => 11) fun
    | 11 => (Codec.const 11 ×ᶜ Codec.u64 ×ᶜ Codec.fixed 10).case
      (fun (_, n, _) => .client n) fun
      | .client n => some ((), n, Fixed.zero 10)
      | .addr _ => none
    | _ => onionAddr.case .addr fun | .addr a => some a | .client _ => none

/-- Decrypted return path entry for one hop. -/
structure ReturnHop (β : Type) [WireBytes β] (hops : Nat) where
  to : ReturnTo
  rest : Return β hops
  deriving DecidableEq

instance [WireBytes β] : Wire β (ReturnHop β hops) .bounded :=
  ⟨(returnTo ×ᶜ Codec.fixed (returnSize * hops)).map
    (fun (a, r) => ⟨a, r⟩) (fun h => (h.to, h.rest))⟩

instance [WireBytes β] : Wire β (OnionRequest β hops) .toEnd :=
  ⟨(Codec.trailed (returnSize * hops)
      (Wire.codec ×ᶜ Wire.codec ×ᶜ Wire.codec)
      (Codec.fixed (returnSize * hops))).map
    (fun ((n, k, p), r) => ⟨n, k, p, r⟩) (fun q => ((q.nonce, q.key, q.payload), q.returnPath))⟩

instance [WireBytes β] : Wire β (OnionResponse β hops) .toEnd :=
  ⟨(Codec.fixed (returnSize * hops) ×ᶜ Codec.rest).map
    (fun (r, d) => ⟨r, d⟩) (fun q => (q.returnPath, q.data))⟩

inductive OnionPacket (β : Type) [WireBytes β] where
  | request0 (p : OnionRequest β 0)
  | request1 (p : OnionRequest β 1)
  | request2 (p : OnionRequest β 2)
  | response3 (p : OnionResponse β 3)
  | response2 (p : OnionResponse β 2)
  | response1 (p : OnionResponse β 1)
  deriving DecidableEq

def OnionPacket.kind [WireBytes β] : OnionPacket β → UInt8
  | .request0 _ => PacketType.onionSend0
  | .request1 _ => PacketType.onionSend1
  | .request2 _ => PacketType.onionSend2
  | .response3 _ => PacketType.onionRecv3
  | .response2 _ => PacketType.onionRecv2
  | .response1 _ => PacketType.onionRecv1

instance [WireBytes β] : Wire β (OnionPacket β) .toEnd :=
  ⟨.tagged .u8 OnionPacket.kind fun
    | 0x80 => Wire.codec.case .request0 fun | .request0 p => some p | _ => none
    | 0x81 => Wire.codec.case .request1 fun | .request1 p => some p | _ => none
    | 0x82 => Wire.codec.case .request2 fun | .request2 p => some p | _ => none
    | 0x8c => Wire.codec.case .response3 fun | .response3 p => some p | _ => none
    | 0x8d => Wire.codec.case .response2 fun | .response2 p => some p | _ => none
    | 0x8e => Wire.codec.case .response1 fun | .response1 p => some p | _ => none
    | _ => .fail⟩

/-- Announce wire version. `old` (`0x83`/`0x84`) omits the node count and extra
data; `current` (`0x87`/`0x88`) includes both. -/
inductive AnnounceVersion where
  | old
  | current
  deriving DecidableEq, Repr

/-- Announce query sent to the destination node at the end of a circuit. -/
structure AnnounceQuery (β : Type) [WireBytes β] where
  cookie : Tag32 β
  search : PublicKey β .identity
  dataKey : PublicKey β .data
  transactionId : UInt64
  extra : β := WireBytes.empty
  deriving DecidableEq

instance [WireBytes β] : Wire β (AnnounceQuery β) .toEnd :=
  ⟨(Wire.codec ×ᶜ Wire.codec ×ᶜ Wire.codec ×ᶜ Codec.u64 ×ᶜ Codec.rest).map
    (fun (p, s, d, b, e) => ⟨p, s, d, b, e⟩)
    (fun q => (q.cookie, q.search, q.dataKey, q.transactionId, q.extra))⟩

/-- Encrypted announce request. -/
structure AnnounceRequest (β : Type) [WireBytes β] where
  nonce : Nonce β
  key : PublicKey β .identity
  payload : Sealed β (AnnounceQuery β)
  deriving DecidableEq

/-- Status returned in an announce response. -/
inductive AnnounceStatus (β : Type) [WireBytes β] where
  | absent (cookie : Tag32 β)
  | found (dataKey : PublicKey β .data)
  | announced (cookie : Tag32 β)
  deriving DecidableEq, Repr

structure AnnounceAnswer (β : Type) [WireBytes β] (version : AnnounceVersion) where
  status : AnnounceStatus β
  nodes : BoundedArray maxSentNodes (NodeInfo β)
  extra : β := WireBytes.empty
  deriving DecidableEq

private def statusCodec [WireBytes β] : Codec β .bounded (AnnounceStatus β) :=
  .tagged .u8 (fun | .absent _ => 0 | .found _ => 1 | .announced _ => 2) fun
    | 0 => Wire.codec.case .absent fun | .absent p => some p | _ => none
    | 1 => Wire.codec.case .found fun | .found k => some k | _ => none
    | 2 => Wire.codec.case .announced fun | .announced p => some p | _ => none
    | _ => .fail

instance [WireBytes β] : Wire β (AnnounceAnswer β .current) .toEnd :=
  ⟨(statusCodec ×ᶜ Codec.bounded maxSentNodes (Codec.u8.map (·.toNat) (·.toUInt8)) Wire.codec
      ×ᶜ Codec.rest).map
    (fun (s, n, e) => ⟨s, n, e⟩) (fun a => (a.status, a.nodes, a.extra))⟩

instance [WireBytes β] : Wire β (AnnounceAnswer β .old) .toEnd :=
  ⟨(statusCodec ×ᶜ Codec.untilEndBounded maxSentNodes Wire.codec).map
    (fun (s, n) => ⟨s, n, WireBytes.empty⟩) (fun a => (a.status, a.nodes))⟩

structure AnnounceResponse (β : Type) [WireBytes β] (version : AnnounceVersion) where
  transactionId : UInt64
  nonce : Nonce β
  payload : Sealed β (AnnounceAnswer β version)
  deriving DecidableEq

/-- Request to forward data to a peer announced at the destination node. -/
structure DataRequest (β : Type) [WireBytes β] where
  dest : PublicKey β .identity
  nonce : Nonce β
  key : PublicKey β .onion
  payload : β
  deriving DecidableEq

/-- Forwarded `DataRequest` delivered to the announced node. -/
structure DataResponse (β : Type) [WireBytes β] where
  nonce : Nonce β
  key : PublicKey β .onion
  payload : β
  deriving DecidableEq

private def announceRequestCodec [WireBytes β] : Codec β .toEnd (AnnounceRequest β) :=
  (Wire.codec ×ᶜ Wire.codec ×ᶜ Wire.codec).map
    (fun (n, k, p) => ⟨n, k, p⟩) (fun r => (r.nonce, r.key, r.payload))

private def dataRequestCodec [WireBytes β] : Codec β .toEnd (DataRequest β) :=
  (Wire.codec ×ᶜ Wire.codec ×ᶜ Wire.codec ×ᶜ Codec.rest).map
    (fun (d, n, k, p) => ⟨d, n, k, p⟩) (fun r => (r.dest, r.nonce, r.key, r.payload))

instance [WireBytes β] : Wire β (AnnounceResponse β version) .toEnd :=
  ⟨(Codec.u64 ×ᶜ Wire.codec ×ᶜ Wire.codec).map
    (fun (b, n, p) => ⟨b, n, p⟩) (fun r => (r.transactionId, r.nonce, r.payload))⟩

instance [WireBytes β] : Wire β (DataResponse β) .toEnd :=
  ⟨(Wire.codec ×ᶜ Wire.codec ×ᶜ Codec.rest).map
    (fun (n, k, p) => ⟨n, k, p⟩) (fun r => (r.nonce, r.key, r.payload))⟩

/-- Request delivered to the node at the end of a circuit. -/
inductive OnionQuery (β : Type) [WireBytes β] where
  | announce (version : AnnounceVersion) (request : AnnounceRequest β)
  | data (request : DataRequest β)
  deriving DecidableEq

def OnionQuery.kind [WireBytes β] : OnionQuery β → UInt8
  | .announce .old _ => PacketType.announceRequestOld
  | .announce .current _ => PacketType.announceRequest
  | .data _ => PacketType.onionDataRequest

instance [WireBytes β] : Wire β (OnionQuery β) .toEnd :=
  let ann (version : AnnounceVersion) : Codec β .toEnd (OnionQuery β) :=
    announceRequestCodec.case (.announce version) fun
      | .announce v r => if v = version then some r else none
      | _ => none
  ⟨.tagged .u8 OnionQuery.kind fun
    | 0x83 => ann .old
    | 0x87 => ann .current
    | 0x85 => dataRequestCodec.case .data fun | .data r => some r | _ => none
    | _ => .fail⟩

/-- Packet arriving at the end of a circuit (query plus 3-hop return path). -/
structure OnionArrival (β : Type) [WireBytes β] where
  query : OnionQuery β
  returnPath : Return β 3
  deriving DecidableEq

instance [WireBytes β] : Wire β (OnionArrival β) .toEnd :=
  ⟨(Codec.trailed (returnSize * 3) Wire.codec (Codec.fixed (returnSize * 3))).map
    (fun (q, r) => ⟨q, r⟩) (fun a => (a.query, a.returnPath))⟩

/-- Response delivered back to the origin of a circuit. -/
inductive OnionDelivery (β : Type) [WireBytes β] where
  | announceOld (response : AnnounceResponse β .old)
  | announce (response : AnnounceResponse β .current)
  | data (response : DataResponse β)
  deriving DecidableEq

def OnionDelivery.kind [WireBytes β] : OnionDelivery β → UInt8
  | .announceOld _ => PacketType.announceResponseOld
  | .announce _ => PacketType.announceResponse
  | .data _ => PacketType.onionDataResponse

instance [WireBytes β] : Wire β (OnionDelivery β) .toEnd :=
  ⟨.tagged .u8 OnionDelivery.kind fun
    | 0x84 => Wire.codec.case .announceOld fun | .announceOld r => some r | _ => none
    | 0x88 => Wire.codec.case .announce fun | .announce r => some r | _ => none
    | 0x86 => Wire.codec.case .data fun | .data r => some r | _ => none
    | _ => .fail⟩

end Tox.Wire
