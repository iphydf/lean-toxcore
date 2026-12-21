import Test.Check
import Tox.Base.BoundedArray
import Tox.Base.Codec
import Tox.Wire.Announce
import Tox.Wire.Onion
import Tox.Wire.Packet

/-! Unit tests for `Codec`, `BoundedArray`, `BoundedMap`, and shared wire formats. -/

open Tox Tox.Crypto Tox.Net Tox.Wire Test

inductive Shape where
  | dot
  | line (length : UInt16)
  | box (width height : UInt8)
  deriving BEq, Repr

def Shape.tag : Shape → UInt8
  | .dot => 0
  | .line _ => 1
  | .box .. => 2

def Shape.codec : Codec ByteArray .bounded Shape :=
  .tagged .u8 Shape.tag fun
    | 0 => .unit .dot
    | 1 => Codec.u16.case .line fun | .line l => some l | _ => none
    | 2 => (Codec.u8 ×ᶜ Codec.u8).case (fun (w, h) => .box w h) fun
      | .box w h => some (w, h)
      | _ => none
    | _ => .fail

def count : Codec ByteArray .bounded Nat :=
  Codec.u8.map (·.toNat) (·.toUInt8)

def count32 : Codec ByteArray .bounded Nat :=
  Codec.u32.map (·.toNat) (·.toUInt32)

def count64 : Codec ByteArray .bounded Nat :=
  Codec.u64.map (·.toNat) (·.toUInt64)

def hex (s : String) : ByteArray :=
  (ofHex? s).getD .empty

def bytesOf (s : String) : Bytes n :=
  (Bytes.ofHex? s).getD default

def fixedFill (n : Nat) (b : UInt8) : Fixed ByteArray n :=
  ⟨⟨Array.replicate n b⟩, by simp [WireBytes.size, ByteArray.size]⟩

def roundTrip [BEq α] [Repr α] (name : String) (c : Codec ByteArray s α) (value : α)
    (raw : String) : List Check :=
  [ equal s!"{name} encode" (toHex (c.encode value)) raw
  , equal s!"{name} decode" (c.decode (hex raw)) (some value) ]

def wireRoundTrip [BEq α] [Repr α] [Wire ByteArray α s] (name : String) (value : α) : Check :=
  equal s!"{name} round-trip" (Wire.decode (Wire.encode (β := ByteArray) value)) (some value)

def codecChecks : List Check :=
  let b3 : Bytes 3 := bytesOf "010203"
  let f3 : Fixed ByteArray 3 := Fixed.ofConcrete (bytesOf "aabbcc")
  let f0 : Fixed ByteArray 0 := Fixed.zero 0
  let lp := Codec.lenPrefixed count 4
  let rawMid := Codec.u8 ×ᶜ Codec.withRaw Codec.u16 ×ᶜ Codec.u8
  let trail := Codec.trailed 2 (Codec.rest (β := ByteArray)) Codec.u16
  let boundedU16 := Codec.untilEndBounded (β := ByteArray) 2 Codec.u16
  let c2 : BoundedArray 2 UInt16 := BoundedArray.truncate #[0x0102, 0x0304]
  let c0 : BoundedArray 2 UInt16 := .empty
  let prefixData := hex "0102030405060708"
  roundTrip "u8" .u8 0xab "ab"
  ++ roundTrip "u16" .u16 0x0102 "0102"
  ++ roundTrip "u32" .u32 0x01020304 "01020304"
  ++ roundTrip "u64" .u64 0x0102030405060708 "0102030405060708"
  ++ roundTrip "u16le" .u16le 0x0102 "0201"
  ++ roundTrip "u32le" .u32le 0x01020304 "04030201"
  ++ roundTrip "u64le" .u64le 0x0102030405060708 "0807060504030201"
  ++ roundTrip "pair" (Codec.u8 ×ᶜ Codec.u16 ×ᶜ Codec.u8) (1, 0x0203, 4) "01020304"
  ++ roundTrip "dot" Shape.codec .dot "00"
  ++ roundTrip "line" Shape.codec (.line 0x1234) "011234"
  ++ roundTrip "box" Shape.codec (.box 3 4) "020304"
  ++ roundTrip "array" (.array count Shape.codec) #[.dot, .box 1 2, .line 5] "0300020102010005"
  ++ roundTrip "empty array" (.array count Codec.u8) #[] "00"
  ++ roundTrip "const" (Codec.const 7 ×ᶜ Codec.u8) ((), 9) "0709"
  ++ roundTrip "fixed" (Codec.fixed 3 ×ᶜ Codec.u8) (f3, 0xdd) "aabbccdd"
  ++ roundTrip "empty fixed" (Codec.fixed 0) f0 ""
  ++ roundTrip "bytes codec" (Codec.bytes 3 ×ᶜ Codec.u8) (b3, 4) "01020304"
  ++ roundTrip "litRest" (Codec.u8 ×ᶜ Codec.litRest) (1, hex "0203") "010203"
  ++ roundTrip "empty litRest" (Codec.u8 ×ᶜ Codec.litRest) (1, .empty) "01"
  ++ roundTrip "lenPrefixed" (lp ×ᶜ Codec.u8) (hex "deadbeef", 0x99) "04deadbeef99"
  ++ roundTrip "empty lenPrefixed" lp .empty "00"
  ++ roundTrip "trailed" trail (hex "010203", 0x0405) "0102030405"
  ++ roundTrip "trailed empty body" trail (.empty, 0x0405) "0405"
  ++ roundTrip "untilEndBounded" boundedU16 c2 "01020304"
  ++ roundTrip "untilEndBounded empty" boundedU16 c0 ""
  ++ [ equal "bytes" ((Codec.bytes 3 ×ᶜ Codec.u8).decode (hex "01020304") |>.map
         fun (b, x) => (toHex b.data, x)) (some ("010203", 4))
     , equal "rest" ((Codec.u8 ×ᶜ Codec.rest).decode (hex "010203") |>.map
         fun (x, r) => (x, toHex r)) (some (1, "0203"))
     , equal "empty rest" ((Codec.u8 ×ᶜ Codec.rest).decode (hex "01") |>.map
         fun (x, r) => (x, toHex r)) (some (1, ""))
     , equal "short input" (Codec.u32.decode (hex "010203")) none
     , equal "short u64le" (Codec.u64le.decode (hex "01020304050607")) none
     , equal "short bytes" ((Codec.bytes 3).decode (hex "0102") |>.map (toHex ·.data)) none
     , equal "short fixed" ((Codec.fixed 3).decode (hex "0102")) none
     , equal "fixed respects stop" ((Codec.fixed 3).get (hex "01020304") 0 2) none
     , equal "bytes respects stop" ((Codec.bytes 3).get (hex "01020304") 0 2) none
     , equal "litRest respects stop" (Codec.litRest.get (hex "01020304") 1 3) (some (hex "0203", 3))
     , equal "litRest rejects stop past end" (Codec.litRest.get (hex "0102") 0 3) none
     , equal "bytes left over" (Codec.u16.decode (hex "010203")) none
     , equal "unknown tag" (Shape.codec.decode (hex "03")) none
     , equal "wrong const" ((Codec.const 7).decode (hex "08")) none
     , equal "short array" ((Codec.array count Codec.u8).decode (hex "0301")) none
     , equal "lenPrefixed over maxLen" (lp.decode (hex "050102030405")) none
     , equal "lenPrefixed truncated" (lp.decode (hex "030102")) none
     , equal "lenPrefixed huge u32"
         ((Codec.lenPrefixed count32 0xffff_ffff).decode (hex "ffffffff")) none
     , equal "withRaw decode slice"
         (rawMid.decode (hex "aa1234bb")) (some (0xaa, (0x1234, hex "1234"), 0xbb))
     , equal "withRaw encode writes raw slice"
         (toHex ((Codec.withRaw Codec.u16).encode (0x0001, hex "cafe"))) "cafe"
     , equal "withRaw failure" ((Codec.withRaw Codec.u16).decode (hex "12")) none
     , equal "trailed with prefix"
         ((Codec.u8 ×ᶜ Codec.trailed 2 Codec.litRest Codec.u16).decode (hex "ff01020304"))
         (some (0xff, hex "0102", 0x0304))
     , equal "trailed short input" (trail.decode (hex "01")) none
     , equal "trailed body stops early"
         ((Codec.trailed 2 Codec.u8 Codec.u16).decode (hex "01020304")) none
     , equal "trailed trailer stops early"
         ((Codec.trailed 2 Codec.u8 Codec.u8).decode (hex "010203")) none
     , equal "untilEndBounded under cap"
         ((boundedU16.decode (hex "0102")).map (·.items)) (some #[0x0102])
     , equal "untilEndBounded over cap" (boundedU16.decode (hex "010203040506")) none
     , equal "untilEndBounded partial element" (boundedU16.decode (hex "010203")) none
     , equal "decodePrefix truncates over cap"
         (Codec.decodePrefix 2 Codec.u16 prefixData).items #[0x0102, 0x0304]
     , equal "decodePrefix under cap"
         (Codec.decodePrefix 4 Codec.u16 (hex "0102")).items #[0x0102]
     , equal "decodePrefix stops on partial element"
         (Codec.decodePrefix 4 Codec.u16 (hex "0102030405")).items #[0x0102, 0x0304]
     , equal "decodePrefix zero cap"
         (Codec.decodePrefix 0 Codec.u16 prefixData).items #[]
     , equal "decodePrefix stops on zero-width element"
         (Codec.decodePrefix 4 (Codec.unit ()) (hex "0102")).items #[]
     , equal "array rejects huge u32 count"
         ((Codec.array count32 Codec.u8).decode (hex "ffffffff")) none
     , equal "array rejects huge u64 count"
         ((Codec.array count64 Codec.u8).decode (hex "ffffffffffffffff")) none
     , equal "array rejects huge count of unit"
         ((Codec.array count32 (Codec.unit ())).decode (hex "ffffffff")) none
     , equal "bounded rejects over cap"
         ((Codec.bounded 2 count Codec.u8).decode (hex "03010203")) none
     , equal "upper-case hex" (ofHex? "AbCd" |>.map toHex) (some "abcd")
     , equal "odd hex" (ofHex? "abc" |>.map toHex) none
     , equal "not hex" (ofHex? "zz" |>.map toHex) none
     , equal "compare" (compare (Bytes.zero 4) (Bytes.zero 4)) .eq
     , equal "compare big endian"
         ((Bytes.ofHex? (n := 2) "0100").bind fun a =>
           (Bytes.ofHex? (n := 2) "00ff").map (compare a ·)) (some .gt) ]

def boundedChecks : List Check :=
  let (c1, o1) := (BoundedArray.empty (cap := 2) (α := Nat)).push 10
  let (c2, o2) := c1.push 20
  let (c3, o3) := c2.push 30
  let (c4, e4) := c2.pushEvictOldest 30
  let (z1, zo) := (BoundedArray.empty (cap := 0) (α := Nat)).push 7
  let (z2, ze) := (BoundedArray.empty (cap := 0) (α := Nat)).pushEvictOldest 7
  let (m1, mo1) := (BoundedMap.empty (cap := 2) (k := Nat) (v := String)).insert 2 "two"
  let (m2, mo2) := m1.insert 1 "one"
  let (m3, mo3) := m2.insert 3 "three"
  let (m4, mo4) := m2.insert 1 "ONE"
  let (mz, moz) := (BoundedMap.empty (cap := 0) (k := Nat) (v := String)).insert 1 "x"
  [ equal "Bounded push 1" (c1.items, o1) (#[10], none)
  , equal "Bounded push 2" (c2.items, o2, c2.isFull) (#[10, 20], none, true)
  , equal "Bounded push overflow" (c3.items, o3) (#[10, 20], some 30)
  , equal "Bounded pushEvictOldest" (c4.items, e4) (#[20, 30], some 10)
  , equal "Bounded zero push" (z1.items, zo) (#[], some 7)
  , equal "Bounded zero evict" (z2.items, ze) (#[], some 7)
  , equal "Bounded ofArray? rejects excess" (BoundedArray.ofArray? (cap := 2) #[1, 2, 3]) none
  , equal "Bounded truncate" (BoundedArray.truncate (cap := 2) #[1, 2, 3]).items #[1, 2]
  , equal "BoundedMap insert 1" (m1.size, mo1) (1, none)
  , equal "BoundedMap insert 2" (m2.toList, mo2, m2.isFull) ([(1, "one"), (2, "two")], none, true)
  , equal "BoundedMap insert overflow" (m3.toList, mo3) ([(1, "one"), (2, "two")], some (3, "three"))
  , equal "BoundedMap replace when full" (m4.toList, mo4) ([(1, "ONE"), (2, "two")], none)
  , equal "BoundedMap modify and erase"
      ((m4.modify 1 (· ++ "!") |>.erase 2).toList) [(1, "ONE!")]
  , equal "BoundedMap zero insert" (mz.toList, moz) ([], some (1, "x")) ]

def wireChecks : List Check :=
  let v4 : SocketAddr := ⟨.v4 (bytesOf "c0000201"), 33445⟩
  let v6 : SocketAddr := ⟨.v6 (bytesOf "20010db8000000000000000000000001"), 443⟩
  let memberKey : PublicKey ByteArray .member := ⟨fixedFill 32 0x11⟩
  let relayKey : PublicKey ByteArray .node := ⟨fixedFill 32 0x22⟩
  let chatId : SignPublicKey ByteArray .group := ⟨fixedFill 32 0x33⟩
  let tcpV4 : AnyNode ByteArray := ⟨.tcp, v4, relayKey⟩
  let tcpV6 : AnyNode ByteArray := ⟨.tcp, v6, relayKey⟩
  let gaEmpty : GroupAnnounce ByteArray := { key := memberKey }
  let gaAddr : GroupAnnounce ByteArray := { key := memberKey, addr := some v4 }
  let gaRelay : GroupAnnounce ByteArray := { key := memberKey, relay := some tcpV4 }
  let gaFull : GroupAnnounce ByteArray := { key := memberKey, addr := some v6, relay := some tcpV6 }
  let paFull : PublicAnnounce ByteArray := ⟨chatId, gaFull⟩
  let paAddr : PublicAnnounce ByteArray := ⟨chatId, gaAddr⟩
  let badRelayCount := memberKey.bytes.data ++ hex "0002"
  let nonCanonAddr := (Wire.encode (β := ByteArray) gaAddr).set! 32 2
  let four : BoundedArray maxSentAnnounces (GroupAnnounce ByteArray) :=
    BoundedArray.truncate #[gaEmpty, gaAddr, gaRelay, gaFull]
  let fiveBytes := GroupAnnounce.listCodec.encode four ++ Wire.encode gaEmpty
  let rtV4 : ReturnTo := .addr v4
  let rtV6 : ReturnTo := .addr v6
  let rtClient : ReturnTo := .client 0x0102030405060708
  let rtCodec := returnTo (β := ByteArray)
  let badRt := hex "0c" ++ (Bytes.zero 18).data
  [ wireRoundTrip "GroupAnnounce empty" gaEmpty
  , wireRoundTrip "GroupAnnounce addr" gaAddr
  , wireRoundTrip "GroupAnnounce relay" gaRelay
  , wireRoundTrip "GroupAnnounce full v6" gaFull
  , holds "GroupAnnounce empty invalid" (!gaEmpty.valid)
  , holds "GroupAnnounce addr valid" gaAddr.valid
  , holds "GroupAnnounce relay valid" gaRelay.valid
  , equal "GroupAnnounce rejects two relays"
      (GroupAnnounce.codec.decode badRelayCount) none
  , equal "GroupAnnounce non-zero hasAddr withRaw"
      ((Codec.withRaw GroupAnnounce.codec).decode nonCanonAddr) (some (gaAddr, nonCanonAddr))
  , equal "GroupAnnounce listCodec round-trip"
      (GroupAnnounce.listCodec.decode (GroupAnnounce.listCodec.encode four)) (some four)
  , equal "GroupAnnounce listCodec rejects five"
      (GroupAnnounce.listCodec.decode fiveBytes) none
  , wireRoundTrip "PublicAnnounce addr" paAddr
  , wireRoundTrip "PublicAnnounce full v6" paFull
  , equal "PublicAnnounce max size" (Wire.encode (β := ByteArray) paFull).size maxPublicAnnounceSize
  , equal "ReturnTo v4 size" (rtCodec.encode rtV4).size 19
  , equal "ReturnTo v6 size" (rtCodec.encode rtV6).size 19
  , equal "ReturnTo client size" (rtCodec.encode rtClient).size 19
  , equal "ReturnTo v4 round-trip" (rtCodec.decode (rtCodec.encode rtV4)) (some rtV4)
  , equal "ReturnTo v6 round-trip" (rtCodec.decode (rtCodec.encode rtV6)) (some rtV6)
  , equal "ReturnTo client round-trip" (rtCodec.decode (rtCodec.encode rtClient)) (some rtClient)
  , equal "ReturnTo streamId" (ReturnTo.streamId 42) ⟨true, 42⟩
  , equal "ReturnTo unknown tag" (rtCodec.decode badRt) none
  , equal "ReturnTo short" (rtCodec.decode (hex "0b0001")) none ]

def packetOwnerChecks : List Check :=
  let cases : List (String × UInt8 × PacketType.Owner) :=
    [ ("pingRequest", PacketType.pingRequest, .dht)
    , ("pingResponse", PacketType.pingResponse, .dht)
    , ("nodesRequest", PacketType.nodesRequest, .dht)
    , ("nodesResponse", PacketType.nodesResponse, .dht)
    , ("dhtRequest", PacketType.dhtRequest, .dht)
    , ("localDiscovery", PacketType.localDiscovery, .lan)
    , ("cookieRequest", PacketType.cookieRequest, .session)
    , ("cookieResponse", PacketType.cookieResponse, .session)
    , ("cryptoHandshake", PacketType.cryptoHandshake, .session)
    , ("cryptoData", PacketType.cryptoData, .session)
    , ("noiseHandshake", PacketType.noiseHandshake, .session)
    , ("groupHandshake", PacketType.groupHandshake, .group)
    , ("groupReliable", PacketType.groupReliable, .group)
    , ("groupUnreliable", PacketType.groupUnreliable, .group)
    , ("onionSend0", PacketType.onionSend0, .onionRouter)
    , ("onionSend1", PacketType.onionSend1, .onionRouter)
    , ("onionSend2", PacketType.onionSend2, .onionRouter)
    , ("onionRecv3", PacketType.onionRecv3, .onionRouter)
    , ("onionRecv2", PacketType.onionRecv2, .onionRouter)
    , ("onionRecv1", PacketType.onionRecv1, .onionRouter)
    , ("announceRequestOld", PacketType.announceRequestOld, .onionRouter)
    , ("onionDataRequest", PacketType.onionDataRequest, .onionRouter)
    , ("announceRequest", PacketType.announceRequest, .onionRouter)
    , ("announceResponseOld", PacketType.announceResponseOld, .rendezvous)
    , ("onionDataResponse", PacketType.onionDataResponse, .rendezvous)
    , ("announceResponse", PacketType.announceResponse, .rendezvous)
    , ("bootstrapInfo", PacketType.bootstrapInfo, .unknown)
    , ("gap 0x03", 0x03, .unknown)
    , ("gap 0x89", 0x89, .unknown)
    , ("0xff", 0xff, .unknown) ]
  cases.map fun (name, kind, want) => equal s!"owner {name}" (PacketType.owner kind) want

def main : IO UInt32 :=
  run (codecChecks ++ boundedChecks ++ wireChecks ++ packetOwnerChecks)
