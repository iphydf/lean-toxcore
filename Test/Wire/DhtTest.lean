import Test.Check
import Test.FakeCrypto
import Tox.Overlay.Wire

open Tox Tox.Crypto Tox.Net Tox.Wire Tox.Overlay Test
open scoped Test.FakeCrypto

def hex (s : String) : ByteArray :=
  (ofHex? s).getD .empty

def bytes (s : String) : Bytes n :=
  (Bytes.ofHex? s).getD default

def fixed (s : String) : Fixed ByteArray n :=
  Fixed.ofConcrete (bytes s)

def keyHex : String :=
  "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"

def node4 : NodeInfo ByteArray :=
  ⟨⟨.v4 (bytes "7f000001"), 33445⟩, ⟨fixed keyHex⟩⟩

def node6 : NodeInfo ByteArray :=
  ⟨⟨.v6 (bytes "20010db8000000000000000000000001"), 443⟩, ⟨fixed keyHex⟩⟩

def node4Hex : String :=
  "027f00000182a5" ++ keyHex

def node6Hex : String :=
  "0a20010db800000000000000000000000101bb" ++ keyHex

def decodeHex (α : Type) {s : Span} [Wire ByteArray α s] (str : String) : Option α :=
  Wire.decode (α := α) (hex str)

def encodeHex {α : Type} {s : Span} [Wire ByteArray α s] (value : α) : String :=
  toHex (Wire.encode value)

def secret (byte : UInt8) : SecretKey FakeCrypto.Secret .node :=
  ⟨⟨⟨⟨Array.replicate 32 byte⟩, by simp [WireBytes.size, ByteArray.size]⟩⟩⟩

def response (nodes : Array (NodeInfo ByteArray)) : Option (NodesResponse ByteArray) :=
  (BoundedArray.ofArray? nodes).map (⟨·, ⟨7⟩⟩)

def setFirstByte (b : ByteArray) (v : UInt8) : ByteArray :=
  if b.isEmpty then b else (ByteArray.empty.push v) ++ b.extract 1 b.size

/-- Build a raw `0x20` packet with the requested total wire size (at least 89). -/
def rawRequest (totalSize : Nat) : ByteArray :=
  let cipherLen := totalSize - requestHeaderSize
  let header := ByteArray.empty.push PacketType.dhtRequest
    ++ ⟨Array.replicate 32 1⟩
    ++ ⟨Array.replicate 32 2⟩
    ++ ⟨Array.replicate 24 3⟩
  header ++ ⟨Array.replicate cipherLen 4⟩

def decodeRequest (totalSize : Nat) : Option (DhtRequest ByteArray) :=
  match Wire.decode (α := DhtPacket ByteArray) (rawRequest totalSize) with
  | some (.request r) => some r
  | _ => none

def packets : Option (List Check) := do
  let localSec := secret 1
  let remoteSec := secret 2
  let localPub : PublicKey ByteArray .node := localSec.publicKey
  let remotePub : PublicKey ByteArray .node := remoteSec.publicKey
  let shared ← localSec.shared remotePub
  let peerShared ← remoteSec.shared localPub
  let ent := FakeCrypto.entropyOfNat 1
  let request : NodesRequest ByteArray := ⟨remotePub, ⟨42⟩⟩
  let (nonce, reqBox, ent) := shared.sealFresh request ent
  let packet := DhtPacket.nodesRequest ⟨localPub, nonce, reqBox⟩
  let wire := Wire.encode packet
  let opened := match Wire.decode (α := DhtPacket ByteArray) wire with
    | some (.nodesRequest e) => e.open peerShared
    | _ => none
  let (pingNonce, pingBox, _) := shared.sealFresh (PingRequest.mk ⟨1⟩) ent
  let ping := DhtPacket.pingRequest ⟨localPub, pingNonce, pingBox⟩
  let asResponse : Option PingResponse :=
    (⟨localPub, pingNonce, ⟨pingBox.cipher⟩⟩ : Envelope ByteArray PingResponse).open peerShared
  return [
      equal "packet size" wire.size (1 + 32 + 24 + 16 + 32 + 8)
    , equal "packet type" wire[0]? (some 0x02)
    , equal "sender on the wire" (toHex (wire.extract 1 33)) (toHex localPub.bytes.data)
    , equal "nonce on the wire" (toHex (wire.extract 33 57)) (toHex nonce.bytes.data)
    , equal "packet decodes" (Wire.decode (α := DhtPacket ByteArray) wire) (some packet)
    , equal "packet sender" packet.sender localPub
    , equal "payload opens" opened (some request)
    , equal "ping kind" (Wire.encode (β := ByteArray) ping)[0]? (some 0x00)
    , equal "ping request is not a response" asResponse none
    , equal "unknown kind"
        (Wire.decode (α := DhtPacket ByteArray) (setFirstByte wire 0x03)) none ]

def main : IO UInt32 :=
  let lanWire := (localDiscoveryCodec (β := ByteArray)).encode node4.key
  let natBody := natPingBody (β := ByteArray) 1 0x0102030405060708
  run <|
    [ equal "IPv4 node encodes" (encodeHex node4) node4Hex
    , equal "IPv4 node decodes" (decodeHex (NodeInfo ByteArray) node4Hex) (some node4)
    , equal "IPv6 node encodes" (encodeHex node6) node6Hex
    , equal "IPv6 node decodes" (decodeHex (NodeInfo ByteArray) node6Hex) (some node6)
    , equal "TCP relay is not a DHT node"
        (decodeHex (NodeInfo ByteArray) ("82" ++ (node4Hex.drop 2).toString)) none
    , equal "unknown address family"
        (decodeHex (NodeInfo ByteArray) ("03" ++ (node4Hex.drop 2).toString)) none
    , equal "TCP address"
        ((SocketAddr.packed (β := ByteArray) .tcp).decode (hex "827f00000182a5")) (some node4.addr)
    , equal "TCP address encodes"
        (toHex ((SocketAddr.packed (β := ByteArray) .tcp).encode node6.addr))
        ("8a" ++ ((node6Hex.drop 2).take 36).toString)
    , equal "ping request" (encodeHex (⟨⟨0x0102030405060708⟩⟩ : PingRequest)) "000102030405060708"
    , equal "ping response" (encodeHex (⟨⟨0x0102030405060708⟩⟩ : PingResponse)) "010102030405060708"
    , equal "ping response decodes" (decodeHex PingResponse "010000000000000009") (some ⟨⟨9⟩⟩)
    , equal "ping request flag" (decodeHex PingRequest "010000000000000009") none
    , equal "nodes request" (encodeHex (⟨node4.key, ⟨9⟩⟩ : NodesRequest ByteArray))
        (keyHex ++ "0000000000000009")
    , equal "nodes response" ((response #[node4, node6]).map encodeHex)
        (some ("02" ++ node4Hex ++ node6Hex ++ "0000000000000007"))
    , equal "nodes response decodes"
        (decodeHex (NodesResponse ByteArray) ("02" ++ node4Hex ++ node6Hex ++ "0000000000000007"))
        (response #[node4, node6])
    , equal "empty nodes response" (decodeHex (NodesResponse ByteArray) "000000000000000007") none
    , equal "four nodes"
        (decodeHex (NodesResponse ByteArray)
          ("04" ++ node4Hex ++ node4Hex ++ node4Hex ++ node4Hex ++ "0000000000000007"))
        (response #[node4, node4, node4, node4])
    , equal "five nodes"
        (decodeHex (NodesResponse ByteArray)
          ("05" ++ node4Hex ++ node4Hex ++ node4Hex ++ node4Hex ++ node4Hex ++ "0000000000000007"))
        none
    , equal "fewer nodes than counted"
        (decodeHex (NodesResponse ByteArray) ("02" ++ node4Hex ++ "0000000000000007")) none
    , equal "more nodes than counted"
        (decodeHex (NodesResponse ByteArray) ("01" ++ node4Hex ++ node4Hex ++ "0000000000000007")) none
    , equal "too many nodes to build" (response #[node4, node4, node4, node4, node4]) none
    , equal "request size 105 rejected" (decodeRequest 105).isSome false
    , equal "request size 106 accepted" ((decodeRequest 106).map (·.totalSize)) (some 106)
    , equal "request size 1024 local" ((decodeRequest 1024).map (·.canDeliverLocal)) (some true)
    , equal "request size 1025 forward only"
        ((decodeRequest 1025).map fun r => (r.canDeliverLocal, r.canForward)) (some (false, true))
    , equal "request size 1040 forwarded" ((decodeRequest 1040).map (·.canForward)) (some true)
    , equal "request size 1041 rejected" (decodeRequest 1041).isSome false
    , holds "empty request body rejected"
        (!DhtRequest.canSendBody (β := ByteArray) ⟨156, .empty⟩)
    , holds "max request body accepted"
        (DhtRequest.canSendBody (β := ByteArray) ⟨156, ⟨Array.replicate 918 0⟩⟩)
    , holds "oversized request body rejected"
        (!DhtRequest.canSendBody (β := ByteArray) ⟨156, ⟨Array.replicate 919 0⟩⟩)
    , equal "Local peer discovery size" lanWire.size 33
    , equal "Local peer discovery roundtrip"
        ((localDiscoveryCodec (β := ByteArray)).decode lanWire) (some node4.key)
    , equal "Local peer discovery wrong tag"
        ((localDiscoveryCodec (β := ByteArray)).decode (setFirstByte lanWire 0x20)) none
    , equal "Local peer discovery trailing byte"
        ((localDiscoveryCodec (β := ByteArray)).decode (lanWire.push 0)) none
    , equal "NAT ping body roundtrip"
        ((natPingCodec (β := ByteArray)).decode natBody.data) (some (1, 0x0102030405060708))
    , equal "NAT ping body short rejected"
        ((natPingCodec (β := ByteArray)).decode (natBody.data.extract 0 8)) none
    , equal "NAT ping body long rejected"
        ((natPingCodec (β := ByteArray)).decode (natBody.data.push 0)) none
    , holds "packets" packets.isSome ]
    ++ packets.getD []
