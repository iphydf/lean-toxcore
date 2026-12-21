import Test.Check
import Test.FakeCrypto
import Tox.OnionRouter.Layer

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Tox.OnionRouter Test
open scoped Test.FakeCrypto

abbrev Sec := Test.FakeCrypto.Secret
abbrev RelayState := OnionRouter.State ByteArray Sec
abbrev RelayBelow := OnionRouter.Below ByteArray

def relayLayer := OnionRouter.layer ByteArray Sec

def addr (n : UInt8) : SocketAddr :=
  ⟨.v4 ((Bytes.ofByteArray? (.mk #[1, 2, 3, n])).getD default), 33445⟩

def addr6 : SocketAddr :=
  ⟨.v6 ((Bytes.ofHex? "20010db8000000000000000000000001").getD default), 443⟩

def clockAt (now : Time) : Clock :=
  { now, unix := UnixTime.ofSeconds 1_700_000_000 }

inductive Sent where
  | udp (to : SocketAddr) (data : ByteArray)
  | tcp (stream : StreamId) (data : ByteArray)
  deriving DecidableEq, Repr

def stubLower (nodeId : PublicKey ByteArray .node) :
    {γ : Type} → RelayBelow.Op γ → Array Sent → StepCtx ByteArray Sec →
      γ × Array Sent × StepCtx ByteArray Sec
  | _, .inl (.sendDatagram to data), out, ctx => (true, out.push (.udp to data), ctx)
  | _, .inl (.closest _ _), out, ctx => (.empty, out, ctx)
  | _, .inl .nodeId, out, ctx => (nodeId, out, ctx)
  | _, .inl (.addSharedRelay _), out, ctx => ((), out, ctx)
  | _, .inl .sharedRelays, out, ctx => (#[], out, ctx)
  | _, .inl .selfAddr, out, ctx => (none, out, ctx)
  | _, .inl .dhtReach, out, ctx => ({}, out, ctx)
  | _, .inl (.closeNodes _), out, ctx => (#[], out, ctx)
  | _, .inl .randomNodes, out, ctx => (#[], out, ctx)
  | _, .inl .lanAddrs, out, ctx => (#[], out, ctx)
  | _, .inl (.askNode _ _), out, ctx => ((), out, ctx)
  | _, .inl (.routeDhtRequest _ _), out, ctx => (0, out, ctx)
  | _, .inl (.setOnionRelaysWanted _), out, ctx => (#[], out, ctx)
  | _, .inl (.sendOnion _ _ _), out, ctx => (false, out, ctx)
  | _, .inr (.deliverOnion stream data), out, ctx => (true, out.push (.tcp stream data), ctx)

/-- Test node running the `OnionRouter` layer with its own key ring. -/
structure Relay where
  pub : PublicKey ByteArray .node
  keys : KeyRing ByteArray Sec
  state : RelayState
  entropy : Entropy ByteArray Sec

def mkRelay (n : Nat) (now : Time) (cfg : Config := {}) : Relay :=
  let e := FakeCrypto.entropyOfNat n
  let (secret, e) := e.secretKey (role := .node)
  let (handle, pub, keys) := (KeyRing.empty (β := ByteArray)).insertBox .node secret
  let ctx : StepCtx ByteArray Sec := { clock := clockAt now, entropy := e, keys }
  let (state, _, _, ctx', _) := Handler.run (stubLower pub) (OnionRouter.init cfg handle) () #[] ctx
  { pub, keys := ctx'.keys, state, entropy := ctx'.entropy }

def stepEvent (r : Relay) (now : Time) (ev : RelayBelow.Event) : Relay × Array Sent :=
  let ctx : StepCtx ByteArray Sec := { clock := clockAt now, entropy := r.entropy, keys := r.keys }
  let (_, state, out, ctx', _) :=
    Handler.run (stubLower r.pub) (relayLayer.handleEvent ev) r.state #[] ctx
  ({ r with state, keys := ctx'.keys, entropy := ctx'.entropy }, out)

def sendDatagram (r : Relay) (now : Time) (source : SocketAddr) (data : ByteArray) :
    Relay × Array Sent :=
  let kind := data[0]?.getD 0
  stepEvent r now (.inl (.datagram .onionRouter kind source none data))

def sendPacket (r : Relay) (now : Time) (source : SocketAddr) (p : OnionPacket ByteArray) :
    Relay × Array Sent :=
  sendDatagram r now source (Wire.encode p)

def sendTcp (r : Relay) (now : Time) (stream : StreamId) (nonce : Nonce ByteArray)
    (hop : ByteArray) : Relay × Array Sent :=
  stepEvent r now (.inr (.onionRequest stream nonce hop))

def udpTo (out : Array Sent) (to : SocketAddr) : Option ByteArray :=
  match out with
  | #[.udp dest data] => if dest == to then some data else none
  | _ => none

def tcpTo (out : Array Sent) (stream : StreamId) : Option ByteArray :=
  match out with
  | #[.tcp s data] => if s == stream then some data else none
  | _ => none

def hopKey (seed : Nat) (r : Relay) : Option (PublicKey ByteArray .onion × SharedKey Sec) :=
  let (sk, _) := (FakeCrypto.entropyOfNat seed).secretKey (role := .onion)
  (sk.shared r.pub).map (sk.publicKey, ·)

/-- Build a 3-hop UDP `0x80` packet carrying arbitrary raw `payload` bytes. -/
def wrapRaw3 (a b c : Relay) (dest : SocketAddr) (payload : ByteArray) :
    Option (OnionRequest ByteArray 0) := do
  let (pk1, k1) ← hopKey 101 a
  let (pk2, k2) ← hopKey 102 b
  let (pk3, k3) ← hopKey 103 c
  let step3 : ByteArray := Wire.encode (Hop.mk dest payload)
  let wrap2 (c3 : ByteArray) : ByteArray :=
    Wire.encode (Hop.mk (addr 3) (Wire.encode (β := ByteArray) (Inner.mk pk3 ⟨c3⟩)))
  let wrap1 (c2 : ByteArray) : ByteArray :=
    Wire.encode (Hop.mk (addr 2) (Wire.encode (β := ByteArray) (Inner.mk pk2 ⟨c2⟩)))
  let (nonce, c1, _) := Crypto.sealOnion3 k1 k2 k3 step3 wrap2 wrap1 (FakeCrypto.entropyOfNat 9)
  return ⟨nonce, pk1, ⟨c1⟩, Fixed.zero (returnSize * 0)⟩

/-- Build a 2-hop TCP client `Hop` payload carrying arbitrary raw `payload` bytes. -/
def wrapRawTcp (b c : Relay) (dest : SocketAddr) (payload : ByteArray) :
    Option (Nonce ByteArray × ByteArray) := do
  let (pk2, k2) ← hopKey 102 b
  let (pk3, k3) ← hopKey 103 c
  let step3 : ByteArray := Wire.encode (Hop.mk dest payload)
  let wrap2 (c3 : ByteArray) : ByteArray :=
    Wire.encode (Hop.mk (addr 3) (Wire.encode (β := ByteArray) (Inner.mk pk3 ⟨c3⟩)))
  let (nonce, c2, _) := Crypto.sealOnion2 k2 k3 step3 wrap2 (FakeCrypto.entropyOfNat 19)
  let hop : ByteArray :=
    Wire.encode (Hop.mk (addr 2) (Wire.encode (β := ByteArray) (Inner.mk pk2 ⟨c2⟩)))
  return (nonce, hop)

/-- Build a single-layer `OnionRequest` of exact `hops` with `next` inside `Hop`. -/
def wrapSingle (hops : Nat) (r : Relay) (to : SocketAddr) (next : ByteArray) :
    Option (OnionRequest ByteArray hops) := do
  let (pk, k) ← hopKey 200 r
  let (nonce, sealed, _) := k.sealFresh (Hop.mk to next) (FakeCrypto.entropyOfNat 201)
  return ⟨nonce, pk, sealed, Fixed.zero (returnSize * hops)⟩

def start : Time := Time.ofSeconds 1000
def justBefore : Time := start + Duration.seconds 7199
def atRotation : Time := start + Duration.seconds 7200
def later : Time := start + Duration.hours 3

def mkQuery (size : Nat) : OnionQuery ByteArray :=
  let (dest, _) := (FakeCrypto.entropyOfNat 30).secretKey (role := .identity)
  let (nonce, _) := (FakeCrypto.entropyOfNat 31).nonce
  let (eph, _) := (FakeCrypto.entropyOfNat 32).secretKey (role := .onion)
  .data ⟨dest.publicKey, nonce, eph.publicKey, .mk (Array.replicate size 5)⟩

def sampleRequest : ByteArray := Wire.encode (mkQuery 20)
def sampleResponse : ByteArray := .mk #[PacketType.announceResponse, 9, 8, 7]

def forwardUdp (a b c : Relay) (atTime : Time) (payload : ByteArray) :
    Option (Relay × Relay × Relay × ByteArray × Return ByteArray 3) := do
  let first ← wrapRaw3 a b c (addr 4) payload
  let (a, out1) := sendPacket a atTime (addr 100) (.request0 first)
  let w1 ← udpTo out1 (addr 2)
  guard (w1[0]? == some PacketType.onionSend1)
  let (b, out2) := sendDatagram b atTime (addr 1) w1
  let w2 ← udpTo out2 (addr 3)
  guard (w2[0]? == some PacketType.onionSend2)
  let (c, out3) := sendDatagram c atTime (addr 2) w2
  let arrived ← udpTo out3 (addr 4)
  guard (arrived.size == payload.size + returnSize * 3)
  let body := arrived.extract 0 payload.size
  let returnPath ← Fixed.of? (arrived.extract payload.size arrived.size)
  return (a, b, c, body, returnPath)

def returnUdp (a b c : Relay) (backAt : Time) (returnPath : Return ByteArray 3) (reply : ByteArray) :
    Option (Relay × Relay × Relay × ByteArray) := do
  let (c, out3) := sendPacket c backAt (addr 4) (.response3 ⟨returnPath, reply⟩)
  let w2 ← udpTo out3 (addr 2)
  guard (w2[0]? == some PacketType.onionRecv2)
  let (b, out2) := sendDatagram b backAt (addr 3) w2
  let w1 ← udpTo out2 (addr 1)
  guard (w1[0]? == some PacketType.onionRecv1)
  let (a, out1) := sendDatagram a backAt (addr 2) w1
  let home ← udpTo out1 (addr 100)
  return (a, b, c, home)

def trip (reply : ByteArray) (backAt : Time) : Option (ByteArray × ByteArray) := do
  let (a, b, c, body, returnPath) ←
    forwardUdp (mkRelay 1 start) (mkRelay 2 start) (mkRelay 3 start) start sampleRequest
  let (_, _, _, home) ← returnUdp a b c backAt returnPath reply
  return (body, home)

def tcpTrip (sendAt backAt : Time) (reply : ByteArray) (stream : StreamId := ⟨true, 42⟩) :
    Option (ByteArray × ByteArray) := do
  let a := mkRelay 1 start
  let b := mkRelay 2 start
  let c := mkRelay 3 start
  let (nonce, hop) ← wrapRawTcp b c (addr 4) sampleRequest
  let (a, out1) := sendTcp a sendAt stream nonce hop
  let w1 ← udpTo out1 (addr 2)
  guard (w1[0]? == some PacketType.onionSend1)
  let (b, out2) := sendDatagram b sendAt (addr 1) w1
  let w2 ← udpTo out2 (addr 3)
  let (c, out3) := sendDatagram c sendAt (addr 2) w2
  let arrived ← udpTo out3 (addr 4)
  let body := arrived.extract 0 sampleRequest.size
  let returnPath ← Fixed.of? (arrived.extract sampleRequest.size arrived.size)
  let (_, back3) := sendPacket c backAt (addr 4) (.response3 ⟨returnPath, reply⟩)
  let r2 ← udpTo back3 (addr 2)
  let (_, back2) := sendDatagram b backAt (addr 3) r2
  let r1 ← udpTo back2 (addr 1)
  let (_, back1) := sendDatagram a backAt (addr 2) r1
  let home ← tcpTo back1 stream
  return (body, home)

def sealReturn (r : Relay) (hops : Nat) (to : ReturnTo) : Option (Return ByteArray (hops + 1)) :=
  let entry : ReturnHop ByteArray hops := ⟨to, Fixed.zero (returnSize * hops)⟩
  let (nonce, sealed, _) := r.state.forward.key.sealFresh entry (FakeCrypto.entropyOfNat 77)
  Fixed.of? (nonce.bytes.data ++ sealed.cipher)

def main : IO UInt32 :=
  let a := mkRelay 1 start
  let b := mkRelay 2 start
  let c := mkRelay 3 start
  let first := wrapRaw3 a b c (addr 4) sampleRequest
  let wrongNode := first.map fun p => (sendPacket b start (addr 100) (.request0 p)).2.size
  -- After lazy key rotation at 7200 s, a fresh path works and the old one dies.
  let rotatedFresh := do
    let (a1, b1, c1, _, oldRet) ← forwardUdp a b c start sampleRequest
    let (a2, b2, c2, body, newRet) ← forwardUdp a1 b1 c1 atRotation sampleRequest
    let oldDead := (returnUdp a2 b2 c2 atRotation oldRet sampleResponse).isNone
    let (_, _, _, home) ← returnUdp a2 b2 c2 (atRotation + Duration.seconds 7199) newRet sampleResponse
    return (oldDead, body == sampleRequest, home == sampleResponse)
  -- Check exact SEND_1 (226), SEND_2 (218), and SEND_3 (210) boundaries.
  let req0Check (nextLen : Nat) : Option (Nat × Nat × Nat) := do
    let p ← wrapSingle 0 a (addr 2) (.mk (Array.replicate nextLen 0x85))
    let wire : ByteArray := Wire.encode (OnionPacket.request0 p)
    let (a', out) := sendDatagram a start (addr 100) wire
    return (wire.size, out.size, a'.keys.cacheSize)
  let req1Check (nextLen : Nat) : Option (Nat × Nat × Nat) := do
    let p ← wrapSingle 1 b (addr 3) (.mk (Array.replicate nextLen 0x85))
    let wire : ByteArray := Wire.encode (OnionPacket.request1 p)
    let (b', out) := sendDatagram b start (addr 1) wire
    return (wire.size, out.size, b'.keys.cacheSize)
  let req2Check (nextLen : Nat) : Option (Nat × Nat × Nat) := do
    let p ← wrapSingle 2 c (addr 4) (.mk (Array.replicate nextLen PacketType.onionDataRequest))
    let wire : ByteArray := Wire.encode (OnionPacket.request2 p)
    let (c', out) := sendDatagram c start (addr 2) wire
    return (wire.size, out.size, c'.keys.cacheSize)
  let tcpCheck (nextLen : Nat) : Nat × Nat :=
    let (nonce, _) := (FakeCrypto.entropyOfNat 55).nonce
    let hop : ByteArray := Wire.encode (Hop.mk (addr 2) (ByteArray.mk (Array.replicate nextLen 7)))
    let (_, out) := sendTcp a start ⟨true, 9⟩ nonce hop
    (hop.size, out.size)
  -- Check 0x82 inner kind filtering.
  let req2Kind (k : UInt8) : Bool :=
    (forwardUdp a b c start (.mk #[k, 1, 2])).isSome
  -- Check 0x8e direct kind filtering and 0x8c/0x8d rejection of client return blobs.
  let ret1Udp := sealReturn a 0 (.addr (addr 100))
  let ret1Tcp := sealReturn a 0 (.client 42)
  let ret2Tcp := sealReturn b 1 (.client 42)
  let ret3Tcp := sealReturn c 2 (.client 42)
  let ret3Udp := sealReturn c 2 (.addr (addr 2))
  let recv1 (ret? : Option (Return ByteArray 1)) (data : ByteArray) : Option (Nat × Nat) := do
    let returnPath ← ret?
    let wire : ByteArray := Wire.encode (OnionPacket.response1 ⟨returnPath, data⟩)
    return (wire.size, (sendDatagram a start (addr 2) wire).2.size)
  let recv3 (ret? : Option (Return ByteArray 3)) (data : ByteArray) : Option (Nat × Nat) := do
    let returnPath ← ret?
    let wire : ByteArray := Wire.encode (OnionPacket.response3 ⟨returnPath, data⟩)
    return (wire.size, (sendDatagram c start (addr 4) wire).2.size)
  let recv2Tcp := ret2Tcp.map fun returnPath =>
    (sendPacket b start (addr 3) (.response2 ⟨returnPath, sampleResponse⟩)).2.size
  -- Ignored overlay events and mismatched type byte.
  let ignored := first.map fun p =>
    let wire : ByteArray := Wire.encode (OnionPacket.request0 p)
    let wrongOwner := (stepEvent a start (.inl (.datagram .session 0x80 (addr 100) none wire))).2.size
    let otherEv := (stepEvent a start (.inl (.onionResponse sampleResponse))).2.size
    let mismatch := (stepEvent a start (.inl (.datagram .onionRouter 0x81 (addr 100) none wire))).2.size
    (wrongOwner, otherEv, mismatch)
  let enc4 : ByteArray := onionAddr.encode (addr 1)
  let badFamily : ByteArray := ByteArray.mk #[3] ++ enc4.extract 1 enc4.size
  let (dummyNonce, _) := (FakeCrypto.entropyOfNat 66).nonce
  let udpCounts := do
    let req0 ← first
    let w0 : ByteArray := Wire.encode (OnionPacket.request0 req0)
    let (a1, b1, c1, _, returnPath) ← forwardUdp a b c start sampleRequest
    let (a2, b2, c2, _) ← returnUdp a1 b1 c1 start returnPath sampleResponse
    let ca := relayLayer.counts a2.state
    let cb := relayLayer.counts b2.state
    let cc := relayLayer.counts c2.state
    let w1Sz := 1 + sendOverhead 1 + sampleRequest.size
    let w2Sz := 1 + sendOverhead 2 + sampleRequest.size
    let r3Sz := 1 + returnSize * 3 + sampleResponse.size
    let r2Sz := 1 + returnSize * 2 + sampleResponse.size
    let r1Sz := 1 + returnSize * 1 + sampleResponse.size
    return (
      ca.size == 2 && ca[PacketType.onionSend0]? == some ⟨1, w0.size⟩
        && ca[PacketType.onionRecv1]? == some ⟨1, r1Sz⟩,
      cb.size == 2 && cb[PacketType.onionSend1]? == some ⟨1, w1Sz⟩
        && cb[PacketType.onionRecv2]? == some ⟨1, r2Sz⟩,
      cc.size == 2 && cc[PacketType.onionSend2]? == some ⟨1, w2Sz⟩
        && cc[PacketType.onionRecv3]? == some ⟨1, r3Sz⟩)
  let tcpCounts := do
    let (nonce, hop) ← wrapRawTcp b c (addr 4) sampleRequest
    let (aOk, _) := sendTcp a start ⟨true, 42⟩ nonce hop
    let (aOut, _) := sendTcp a start ⟨false, 42⟩ nonce hop
    let (aBad, _) := sendTcp a start ⟨true, 5⟩ dummyNonce (.mk (Array.replicate 200 99))
    let ca := relayLayer.counts aOk.state
    return (ca.size, ca[PacketType.onionSend0]? == some ⟨1, 24 + hop.size⟩,
      (relayLayer.counts aOut.state).isEmpty, (relayLayer.counts aBad.state).isEmpty)
  let droppedCounts := do
    let req0 ← first
    let (bWrong, _) := sendPacket b start (addr 100) (.request0 req0)
    let returnPath ← ret3Tcp
    let (cDrop, _) := sendPacket c start (addr 4) (.response3 ⟨returnPath, sampleResponse⟩)
    return ((relayLayer.counts bWrong.state).isEmpty, (relayLayer.counts cDrop.state).isEmpty)
  -- SSRF guards: public senders cannot forward to non-public/non-routable addresses;
  -- LAN UDP senders can forward to LAN unicast but still not unspecified/broadcast/multicast/port-0.
  let mkV4 (x y z w : UInt8) (p : UInt16 := 33445) : SocketAddr :=
    ⟨.v4 ((Bytes.ofByteArray? (.mk #[x, y, z, w])).getD default), p⟩
  let v6Multicast : SocketAddr :=
    ⟨.v6 ((Bytes.ofHex? "ff020000000000000000000000000001").getD default), 33445⟩
  let lanSrc := mkV4 192 168 1 9
  let lanDst := mkV4 192 168 1 20
  let ssrfTargets : List SocketAddr :=
    [ mkV4 127 0 0 1, mkV4 169 254 169 254, mkV4 10 0 0 1
    , mkV4 0 0 0 0, mkV4 255 255 255 255, v6Multicast, mkV4 1 2 3 4 0 ]
  let badAlways : List SocketAddr :=
    [ mkV4 0 0 0 0, mkV4 255 255 255 255, v6Multicast, mkV4 192 168 1 20 0 ]
  let inner200 : ByteArray := .mk (Array.replicate 200 0x85)
  let udpHopAllowed (src dst : SocketAddr) (hops : Nat) : Option Bool := do
    let (sk, _) := (FakeCrypto.entropyOfNat 209).secretKey (role := .onion)
    let innerWire : ByteArray := Wire.encode (Inner.mk sk.publicKey ⟨inner200⟩)
    let pkt ← match hops with
      | 0 => (wrapSingle 0 a dst innerWire).map OnionPacket.request0
      | 1 => (wrapSingle 1 a dst innerWire).map OnionPacket.request1
      | _ => (wrapSingle 2 a dst (.mk #[PacketType.onionDataRequest, 1, 2])).map OnionPacket.request2
    let (_, out) := sendPacket a start src pkt
    return !out.isEmpty
  let tcpHopAllowed (r : Relay) (dst : SocketAddr) : Bool :=
    let (nonce, _) := (FakeCrypto.entropyOfNat 55).nonce
    let (sk, _) := (FakeCrypto.entropyOfNat 210).secretKey (role := .onion)
    let hop : ByteArray := Wire.encode (Hop.mk dst (Wire.encode (β := ByteArray) (Inner.mk sk.publicKey ⟨inner200⟩)))
    !(sendTcp r start ⟨true, 11⟩ nonce hop).2.isEmpty
  let pubBlocked0 := ssrfTargets.all fun dst => udpHopAllowed (addr 100) dst 0 == some false
  let pubBlocked1 := ssrfTargets.all fun dst => udpHopAllowed (addr 100) dst 1 == some false
  let pubBlocked2 := ssrfTargets.all fun dst => udpHopAllowed (addr 100) dst 2 == some false
  let lanAllowsUnicast :=
    udpHopAllowed lanSrc lanDst 0 == some true && udpHopAllowed lanSrc lanDst 2 == some true
  let lanBlocksBad :=
    badAlways.all fun dst => udpHopAllowed lanSrc dst 0 == some false && udpHopAllowed lanSrc dst 2 == some false
  let tcpBlockedDefault := ssrfTargets.all fun dst => !tcpHopAllowed a dst
  let aLan := mkRelay 1 start { lan := true }
  let tcpLanAllowsUnicast := tcpHopAllowed aLan lanDst && tcpHopAllowed aLan (mkV4 127 0 0 1)
  let tcpLanBlocksBad := badAlways.all fun dst => !tcpHopAllowed aLan dst
  run
    [ equal "there and back" (trip sampleResponse start |>.map fun (d, r) => (toHex d, toHex r))
        (some (toHex sampleRequest, toHex sampleResponse))
    , equal "return path valid before 2 h" (trip sampleResponse justBefore |>.isSome) true
    , equal "return path expires at 2 h" (trip sampleResponse atRotation |>.isSome) false
    , equal "return path dies after 2 h" (trip sampleResponse later |>.isSome) false
    , equal "fresh path works after rotation" rotatedFresh (some (true, true, true))
    , equal "TCP client round trip"
        (tcpTrip start start sampleResponse |>.map fun (d, r) => (d == sampleRequest, r == sampleResponse))
        (some (true, true))
    , equal "TCP request rotates expired key lazily"
        (tcpTrip atRotation (atRotation + Duration.seconds 1) sampleResponse |>.isSome) true
    , equal "TCP return path expires at 2 h" (tcpTrip start atRotation sampleResponse |>.isSome) false
    , equal "TCP rejects outgoing stream ID"
        (tcpTrip start start sampleResponse ⟨false, 42⟩ |>.isSome) false
    , equal "TCP rejects malformed hop"
        (sendTcp a start ⟨true, 5⟩ dummyNonce (.mk (Array.replicate 200 99))).2.size 0
    , equal "response kind checked at 0x8c" (trip (.mk #[0x00, 1]) start |>.isSome) false
    , equal "empty response rejected" (trip .empty start |>.isSome) false
    , equal "0x8e accepts 0x84" (recv1 ret1Udp (.mk #[0x84])) (some (61, 1))
    , equal "0x8e accepts 0x86" (recv1 ret1Udp (.mk #[0x86])) (some (61, 1))
    , equal "0x8e accepts 0x88" (recv1 ret1Udp (.mk #[0x88])) (some (61, 1))
    , equal "0x8e rejects non-response UDP" (recv1 ret1Udp (.mk #[0x83, 1])) (some (62, 0))
    , equal "0x8e rejects non-response TCP" (recv1 ret1Tcp (.mk #[0x00, 1])) (some (62, 0))
    , equal "0x8e rejects empty" (recv1 ret1Udp .empty) (some (60, 0))
    , equal "0x8e max size 1400" (recv1 ret1Udp (.mk (Array.replicate 1340 0x88))) (some (1400, 1))
    , equal "0x8e over 1400 rejected" (recv1 ret1Udp (.mk (Array.replicate 1341 0x88))) (some (1401, 0))
    , equal "0x8c max size 1400" (recv3 ret3Udp (.mk (Array.replicate 1222 0x86))) (some (1400, 1))
    , equal "0x8c over 1400 rejected" (recv3 ret3Udp (.mk (Array.replicate 1223 0x86))) (some (1401, 0))
    , equal "0x8c rejects client return blob" (recv3 ret3Tcp sampleResponse |>.map (·.2)) (some 0)
    , equal "0x8d rejects client return blob" recv2Tcp (some 0)
    , equal "0x82 allows 0x83, 0x85, 0x87"
        (req2Kind 0x83, req2Kind 0x85, req2Kind 0x87) (true, true, true)
    , equal "0x82 rejects non-request kinds"
        (req2Kind 0x00, req2Kind 0x84, req2Kind 0x88, req2Kind 0x80) (false, false, false, false)
    , equal "0x80 min rejected pre-decrypt" (req0Check 134) (some (226, 0, 0))
    , equal "0x80 min accepted" (req0Check 135) (some (227, 1, 1))
    , equal "0x80 max accepted" (req0Check 1308) (some (1400, 1, 1))
    , equal "0x80 over max rejected pre-decrypt" (req0Check 1309) (some (1401, 0, 0))
    , equal "0x81 min rejected pre-decrypt" (req1Check 67) (some (218, 0, 0))
    , equal "0x81 min accepted" (req1Check 68) (some (219, 1, 1))
    , equal "0x81 max accepted" (req1Check 1249) (some (1400, 1, 1))
    , equal "0x81 over max rejected pre-decrypt" (req1Check 1250) (some (1401, 0, 0))
    , equal "0x82 min rejected pre-decrypt" (req2Check 0) (some (210, 0, 0))
    , equal "0x82 min accepted" (req2Check 1) (some (211, 1, 1))
    , equal "0x82 max accepted" (req2Check 1190) (some (1400, 1, 1))
    , equal "0x82 over max rejected pre-decrypt" (req2Check 1191) (some (1401, 0, 0))
    , equal "TCP hop min rejected" (tcpCheck 134) (153, 0)
    , equal "TCP hop min accepted" (tcpCheck 135) (154, 1)
    , equal "TCP hop max accepted" (tcpCheck 1316) (1335, 1)
    , equal "TCP hop over max rejected" (tcpCheck 1317) (1336, 0)
    , equal "layer for another node" wrongNode (some 0)
    , equal "unrelated events ignored" ignored (some (0, 0, 0))
    , equal "filter matches handled events"
        (relayLayer.filter (.inl (.datagram .onionRouter 0x80 (addr 100) none .empty)),
          relayLayer.filter (.inl (.datagram .session 0x80 (addr 100) none .empty)),
          relayLayer.filter (.inl (.datagram .rendezvous 0x88 (addr 100) none .empty)),
          relayLayer.filter (.inl (.datagram .group 0x5a (addr 100) none .empty)),
          relayLayer.filter (.inl (.onionResponse sampleResponse)),
          relayLayer.filter (.inl (.dhtReach {})),
          relayLayer.filter (.inr (.onionRequest ⟨true, 1⟩ dummyNonce .empty)))
        (true, false, false, false, false, false, true)
    , equal "no idle wake-up" (relayLayer.latest a.state, relayLayer.earliest a.state) (none, none)
    , equal "IPv4 address size" enc4.size 19
    , equal "IPv6 address size" (onionAddr.encode (β := ByteArray) addr6).size 19
    , equal "IPv4 address" (toHex enc4) "020102030100000000000000000000000082a5"
    , equal "IPv6 address round trip"
        (onionAddr.decode (onionAddr.encode (β := ByteArray) addr6)) (some addr6)
    , equal "IPv4 address round trip"
        (onionAddr.decode (onionAddr.encode (β := ByteArray) (addr 7))) (some (addr 7))
    , equal "unknown family" (onionAddr.decode badFamily) none
    , equal "kind of the first request"
        (first.bind fun p => (Wire.encode (β := ByteArray) (OnionPacket.request0 p))[0]?) (some 0x80)
    , equal "counts record forwarded UDP 0x80..0x82 and 0x8c..0x8e" udpCounts
        (some (true, true, true))
    , equal "counts record forwarded TCP onion under 0x80" tcpCounts
        (some (1, true, true, true))
    , equal "counts skip dropped forwarding packets" droppedCounts
        (some (true, true))
    , holds "SSRF: public UDP 0x80/0x81/0x82 reject non-public and port-0 hops"
        (pubBlocked0 && pubBlocked1 && pubBlocked2)
    , holds "SSRF: LAN UDP allows LAN unicast and still rejects broadcast/zero/multicast/port-0"
        (lanAllowsUnicast && lanBlocksBad)
    , holds "SSRF: TCP fromClient rejects non-public and port-0 hops when lan=false"
        tcpBlockedDefault
    , holds "SSRF: TCP fromClient with lan=true allows LAN unicast and rejects broadcast/zero/multicast/port-0"
        (tcpLanAllowsUnicast && tcpLanBlocksBad) ]
