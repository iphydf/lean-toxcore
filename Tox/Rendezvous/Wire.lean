import Tox.Base.BoundedArray
import Tox.Base.Codec
import Tox.Base.WireBytes
import Tox.Crypto.Box
import Tox.Crypto.Key
import Tox.Crypto.Primitives
import Tox.Wire.Announce
import Tox.Wire.Common
import Tox.Wire.Onion
import Tox.Wire.Packet

/-!
Wire formats and size limits private to the `Rendezvous` layer: Node ID
announcements and encrypted contact-data envelopes carried in onion `0x85`/`0x86`
and DHT `0x20` packets.
-/

namespace Tox.Rendezvous

open Crypto Wire

/-- Packet ID for announcing our node ID to a contact (156, peer-enforced). -/
def nodeIdDataId : UInt8 := PacketType.innerNodeIdAnnounce

/-- Overhead of `ContactData` around the inner plaintext: sender identity key and
inner MAC (peer-enforced). -/
def dataInResponseMinSize : Nat := 32 + macSize

/-- Overhead of an `0x86` data response around `ContactData`: type byte, nonce,
ephemeral key, and outer MAC (peer-enforced). -/
def dataResponseMinSize : Nat := 1 + 24 + 32 + macSize

/-- Maximum `ContactData` size accepted in an `0x85` data request (1069 bytes,
peer-enforced). -/
def maxDataRequestSize : Nat := maxOnionDataPlain + dataInResponseMinSize

/-- Maximum `0x86` data response size carrying `maxOnionDataPlain` bytes (1142
bytes). Note that c-toxcore checks `length <= 1069` in `handle_data_response`
(a known bug noted in `onion_client.h`), so a c-toxcore peer drops inner
plaintexts larger than 948 bytes. Keeping 1142 here lets a full 1021-byte
payload, such as a 1016-byte contact request, round-trip. -/
def maxDataResponseSize : Nat := dataResponseMinSize + maxDataRequestSize

/-- Maximum encoded `OnionQuery` that fits inside a 3-hop `0x80` packet (1174
bytes, peer-enforced). -/
def maxOnionQuerySize : Nat := maxOnionPacket - (1 + 24 + onionSendBase * 3)

/-- Minimum `0x84` announce response size: type, transaction ID, nonce, status byte,
32-byte cookie or data key, and MAC (82 bytes, peer-enforced). -/
def announceResponseMinSize : Nat := 2 + 8 + 24 + 32 + macSize

/-- Maximum `0x84` announce response size accepted by c-toxcore (626 bytes,
peer-enforced). -/
def maxAnnounceResponseOldSize : Nat :=
  announceResponseMinSize + maxPublicAnnounceSize * maxSentNodes

/-- Maximum packed size of one IPv6 `NodeInfo` or `AnyNode` (51 bytes,
peer-enforced). -/
def maxPackedNodeSize : Nat := 1 + 16 + 2 + 32

/-- Maximum encoded size of one `GroupAnnounce` (104 bytes, peer-enforced). -/
def maxGroupAnnounceSize : Nat := maxPublicAnnounceSize - 32

/-- Maximum `0x88` announce response size including the node count, packed
nodes, and group announces (703 bytes, peer-enforced). -/
def maxAnnounceResponseSize : Nat :=
  announceResponseMinSize + 1
    + maxSentNodes * maxPackedNodeSize
    + maxSentAnnounces * maxGroupAnnounceSize

/-- Minimum encoded `NodeIdAnnounce` size (replay counter and node ID). -/
def minNodeIdAnnounceSize : Nat := 8 + 32

/-- Maximum encoded `NodeIdAnnounce` size (with four IPv6 nodes). -/
def maxNodeIdAnnounceSize : Nat := minNodeIdAnnounceSize + maxSentNodes * maxPackedNodeSize

/-- Minimum encoded `ContactDataRequest` carrying a `NodeIdAnnounce`. -/
def minContactDataRequestSize : Nat := 32 + 24 + 1 + minNodeIdAnnounceSize + macSize

/-- Maximum encoded `ContactDataRequest` carrying a `NodeIdAnnounce`. -/
def maxContactDataRequestSize : Nat := 32 + 24 + 1 + maxNodeIdAnnounceSize + macSize

/-- Node ID announcement for a contact, including nodes that help locate us. A
contact accepts the packet only when `noReplay` exceeds the last seen value. -/
structure NodeIdAnnounce (β : Type) [WireBytes β] where
  noReplay : UInt64
  key : PublicKey β .node
  nodes : BoundedArray maxSentNodes (AnyNode β)
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (NodeIdAnnounce β) .toEnd :=
  ⟨(Codec.u64 ×ᶜ Wire.codec ×ᶜ Codec.untilEndBounded maxSentNodes Wire.codec).map
    (fun (r, k, n) => ⟨r, k, n⟩) (fun a => (a.noReplay, a.key, a.nodes))⟩

/-- Encrypted data for a contact, forwarded by an announce node. It carries the
sender identity key and a payload sealed between both identity keys. -/
structure ContactData (β : Type) [WireBytes β] where
  sender : PublicKey β .identity
  payload : Sealed β (RequestBody β)
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (ContactData β) .toEnd :=
  ⟨(Wire.codec ×ᶜ Wire.codec).map (fun (s, p) => ⟨s, p⟩) (fun d => (d.sender, d.payload))⟩

/-- Same as `ContactData`, with an explicit nonce for sending inside a DHT `0x20`
request. -/
structure ContactDataRequest (β : Type) [WireBytes β] where
  sender : PublicKey β .identity
  nonce : Nonce β
  payload : Sealed β (RequestBody β)
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (ContactDataRequest β) .toEnd :=
  ⟨(Wire.codec ×ᶜ Wire.codec ×ᶜ Wire.codec).map
    (fun (s, n, p) => ⟨s, n, p⟩) (fun d => (d.sender, d.nonce, d.payload))⟩

end Tox.Rendezvous
