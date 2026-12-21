import Tox.Base.Pending
import Tox.Crypto.Key
import Tox.Net.Address

/-!
Common wire types shared across multiple layers and interfaces: DHT node addresses,
transport-tagged node entries, request bodies, and `RequestId` encoding.
-/

namespace Tox.Wire

open Crypto Net

/-- Maximum number of nodes in a DHT or onion nodes response (peer-enforced). -/
def maxSentNodes : Nat := 4

/-- Address and public key of a DHT node or TCP relay. -/
structure NodeInfo (β : Type) [WireBytes β] where
  addr : SocketAddr
  key : PublicKey β .node
  deriving DecidableEq, Ord, Hashable, Repr

instance [WireBytes β] : Wire β (NodeInfo β) .bounded :=
  ⟨(SocketAddr.packed .udp ×ᶜ Wire.codec).map (fun (a, k) => ⟨a, k⟩) (fun n => (n.addr, n.key))⟩

/-- A node entry tagged with its transport (UDP DHT node or TCP relay). -/
structure AnyNode (β : Type) [WireBytes β] where
  transport : Transport
  addr : SocketAddr
  key : PublicKey β .node
  deriving DecidableEq, Ord, Hashable, Repr

namespace AnyNode

variable {β : Type} [WireBytes β]

@[inline] def ofUdp (n : NodeInfo β) : AnyNode β := ⟨.udp, n.addr, n.key⟩
@[inline] def ofTcp (n : NodeInfo β) : AnyNode β := ⟨.tcp, n.addr, n.key⟩
@[inline] def toNodeInfo (n : AnyNode β) : NodeInfo β := ⟨n.addr, n.key⟩

end AnyNode

instance [WireBytes β] : Wire β (AnyNode β) .bounded :=
  let of (transport : Transport) : Codec β .bounded (AnyNode β) :=
    (SocketAddr.packed transport ×ᶜ Wire.codec).map
      (fun (a, k) => ⟨transport, a, k⟩) (fun n => (n.addr, n.key))
  ⟨.dispatch (fun n => SocketAddr.ipType n.transport n.addr) fun tag =>
    if tag < 128 then of .udp else of .tcp⟩

/-- Payload of a DHT `0x20` request or onion `0x85`/`0x86` contact-data box. -/
structure RequestBody (β : Type) where
  id : UInt8
  data : β
  deriving DecidableEq

instance [WireBytes β] : Repr (RequestBody β) :=
  ⟨fun b _ => s!"RequestBody({b.id}, {WireBytes.showHex b.data})"⟩

instance [WireBytes β] : Wire β (RequestBody β) .toEnd :=
  ⟨(Codec.u8 ×ᶜ Codec.rest).map (fun (i, d) => ⟨i, d⟩) (fun b => (b.id, b.data))⟩

instance [WireBytes β] : Wire β RequestId .bounded :=
  ⟨Codec.u64.map .mk (·.value)⟩

end Tox.Wire
