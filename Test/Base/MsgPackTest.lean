import Test.Check
import Tox.Base.Bytes
import Tox.Base.MsgPack

/-! Unit tests for `Tox.MsgPack` encoding, decoding, skipping, and bounds. -/

open Tox Tox.MsgPack Test

def hex (s : String) : ByteArray :=
  (ofHex? s).getD .empty

def fill (n : Nat) (b : UInt8) : ByteArray :=
  ⟨Array.replicate n b⟩

def uintCase (name : String) (n : Nat) (wantHex : String) : List Check :=
  let encoded := MsgPack.uint .empty n
  [ equal s!"uint encode {name}" (toHex encoded) wantHex
  , equal s!"uint decode {name}" (MsgPack.uint? encoded 0) (some (n, encoded.size)) ]

def scalarChecks : List Check :=
  let stream :=
    MsgPack.nil .empty
      |> (MsgPack.bool · false)
      |> (MsgPack.bool · true)
      |> (MsgPack.uint · 300)
  let decodedStream : Option (Bool × Bool × Nat × Nat) := do
    let p ← MsgPack.nil? stream 0
    let (b0, p) ← MsgPack.bool? stream p
    let (b1, p) ← MsgPack.bool? stream p
    let (n, p) ← MsgPack.uint? stream p
    some (b0, b1, n, p)
  [ equal "nil encode" (toHex (MsgPack.nil .empty)) "c0"
  , equal "nil decode" (MsgPack.nil? (hex "c0") 0) (some 1)
  , equal "nil rejects bool" (MsgPack.nil? (hex "c2") 0) none
  , equal "nil rejects empty" (MsgPack.nil? .empty 0) none
  , equal "bool false encode" (toHex (MsgPack.bool .empty false)) "c2"
  , equal "bool true encode" (toHex (MsgPack.bool .empty true)) "c3"
  , equal "bool false decode" (MsgPack.bool? (hex "c2") 0) (some (false, 1))
  , equal "bool true decode" (MsgPack.bool? (hex "c3") 0) (some (true, 1))
  , equal "bool rejects nil" (MsgPack.bool? (hex "c0") 0) none
  , equal "sequential stream" decodedStream (some (false, true, 300, stream.size)) ]
  ++ uintCase "0" 0 "00"
  ++ uintCase "127" 127 "7f"
  ++ uintCase "128" 128 "cc80"
  ++ uintCase "255" 255 "ccff"
  ++ uintCase "256" 256 "cd0100"
  ++ uintCase "65535" 65535 "cdffff"
  ++ uintCase "65536" 65536 "ce00010000"
  ++ uintCase "u32 max" 0xffff_ffff "ceffffffff"
  ++ uintCase "2^32" 0x1_0000_0000 "cf0000000100000000"
  ++ uintCase "u64 max" 0xffff_ffff_ffff_ffff "cfffffffffffffffff"
  ++ [ equal "uint wraps at 2^64"
         (toHex (MsgPack.uint .empty (2 ^ 64))) "cf0000000000000000"
     , equal "int8 zero" (MsgPack.uint? (hex "d000") 0) (some (0, 2))
     , equal "int8 max" (MsgPack.uint? (hex "d07f") 0) (some (0x7f, 2))
     , equal "int8 negative" (MsgPack.uint? (hex "d080") 0) none
     , equal "int16 max" (MsgPack.uint? (hex "d17fff") 0) (some (0x7fff, 3))
     , equal "int16 negative" (MsgPack.uint? (hex "d18000") 0) none
     , equal "int32 max" (MsgPack.uint? (hex "d27fffffff") 0) (some (0x7fff_ffff, 5))
     , equal "int32 negative" (MsgPack.uint? (hex "d280000000") 0) none
     , equal "int64 max"
         (MsgPack.uint? (hex "d37fffffffffffffff") 0) (some (0x7fff_ffff_ffff_ffff, 9))
     , equal "int64 negative" (MsgPack.uint? (hex "d38000000000000000") 0) none
     , equal "negative fixint -32" (MsgPack.uint? (hex "e0") 0) none
     , equal "negative fixint -1" (MsgPack.uint? (hex "ff") 0) none
     , equal "uint truncated" (MsgPack.uint? (hex "cd01") 0) none
     , equal "u8 max" (MsgPack.u8? (hex "ccff") 0) (some (255, 2))
     , equal "u8 wide fit" (MsgPack.u8? (hex "cd00ff") 0) (some (255, 3))
     , equal "u8 overflow 256" (MsgPack.u8? (hex "cd0100") 0) none
     , equal "u8 overflow u32" (MsgPack.u8? (hex "ce00000100") 0) none
     , equal "u8 rejects negative" (MsgPack.u8? (hex "d0ff") 0) none
     , equal "u16 max" (MsgPack.u16? (hex "cdffff") 0) (some (0xffff, 3))
     , equal "u16 signed fit" (MsgPack.u16? (hex "d17fff") 0) (some (0x7fff, 3))
     , equal "u16 overflow 65536" (MsgPack.u16? (hex "ce00010000") 0) none
     , equal "u16 rejects negative" (MsgPack.u16? (hex "d18000") 0) none
     , equal "u32 max" (MsgPack.u32? (hex "ceffffffff") 0) (some (0xffff_ffff, 5))
     , equal "u32 signed fit" (MsgPack.u32? (hex "d27fffffff") 0) (some (0x7fff_ffff, 5))
     , equal "u32 overflow 2^32" (MsgPack.u32? (hex "cf0000000100000000") 0) none
     , equal "u32 rejects negative" (MsgPack.u32? (hex "d280000000") 0) none
     -- MessagePack has no integer tag wider than 64 bits. We check the upper
     -- boundary, negative signed values, and truncation for u64?.
     , equal "u64 max"
         (MsgPack.u64? (hex "cfffffffffffffffff") 0) (some (0xffff_ffff_ffff_ffff, 9))
     , equal "u64 signed fit"
         (MsgPack.u64? (hex "d37fffffffffffffff") 0) (some (0x7fff_ffff_ffff_ffff, 9))
     , equal "u64 rejects int64 min" (MsgPack.u64? (hex "d38000000000000000") 0) none
     , equal "u64 rejects int64 -1" (MsgPack.u64? (hex "d3ffffffffffffffff") 0) none
     , equal "u64 rejects neg fixint" (MsgPack.u64? (hex "ff") 0) none
     , equal "u64 rejects truncated" (MsgPack.u64? (hex "cf01020304") 0) none ]

def containerChecks : List Check :=
  let b255 := fill 255 0x5a
  let b256 := fill 256 0xa5
  let b65536 := fill 65536 0x3c
  let enc255 := MsgPack.bin .empty b255
  let enc256 := MsgPack.bin .empty b256
  let enc65536 := MsgPack.bin .empty b65536
  let arr16 := MsgPack.array .empty 16 ++ fill 16 0xc0
  [ equal "bin empty encode" (toHex (MsgPack.bin .empty .empty)) "c400"
  , equal "bin empty decode" (MsgPack.bin? (hex "c400") 0) (some (.empty, 2))
  , equal "bin8 tag" enc255[0]? (some 0xc4)
  , holds "bin8 round-trip" (MsgPack.bin? enc255 0 == some (b255, 257))
  , equal "bin16 header" (toHex (enc256.extract 0 3)) "c50100"
  , holds "bin16 round-trip" (MsgPack.bin? enc256 0 == some (b256, 259))
  , equal "bin32 header" (toHex (enc65536.extract 0 5)) "c600010000"
  , holds "bin32 round-trip" (MsgPack.bin? enc65536 0 == some (b65536, 65541))
  , equal "bin32 short payload" (MsgPack.bin? (hex "c600000002aabb") 0) (some (hex "aabb", 7))
  , equal "bin truncated" (MsgPack.bin? (hex "c4030102") 0) none
  , equal "bin32 OOM guard" (MsgPack.bin? (hex "c6ffffffff") 0) none
  , equal "array 0 encode" (toHex (MsgPack.array .empty 0)) "90"
  , equal "array 15 encode" (toHex (MsgPack.array .empty 15)) "9f"
  , equal "array 16 encode" (toHex (MsgPack.array .empty 16)) "dc0010"
  , equal "array 65535 encode" (toHex (MsgPack.array .empty 65535)) "dcffff"
  , equal "array 65536 encode" (toHex (MsgPack.array .empty 65536)) "dd00010000"
  , equal "array? empty" (MsgPack.array? (hex "90") 0) (some (0, 1))
  , equal "array? fixarray" (MsgPack.array? (hex "920102") 0) (some (2, 1))
  , equal "array? array16" (MsgPack.array? arr16 0) (some (16, 3))
  , equal "array? array32" (MsgPack.array? (hex "dd000000020102") 0) (some (2, 5))
  , equal "arrayOf? match" (MsgPack.arrayOf? (hex "920102") 0 2) (some 1)
  , equal "arrayOf? mismatch" (MsgPack.arrayOf? (hex "920102") 0 3) none
  , equal "array? fewer bytes than count" (MsgPack.array? (hex "930102") 0) none
  , equal "array? 0xdd ffffffff OOM guard" (MsgPack.array? (hex "ddffffffff") 0) none
  , equal "array? 0xdc ffff OOM guard" (MsgPack.array? (hex "dcffff") 0) none
  , equal "skip? 0xdd ffffffff OOM guard" (MsgPack.skip? (hex "ddffffffff") 0 8) none
  , equal "skip? 0xdf ffffffff OOM guard" (MsgPack.skip? (hex "dfffffffff") 0 8) none
  , equal "skip? 0xde ffff OOM guard" (MsgPack.skip? (hex "deffff") 0 8) none
  , equal "skip? 0xdb ffffffff OOM guard" (MsgPack.skip? (hex "dbffffffff") 0 8) none
  , equal "skip? 0xc9 ffffffff OOM guard" (MsgPack.skip? (hex "c9ffffffff") 0 8) none ]

def skipExact (name : String) (raw : ByteArray) (depth : Nat := 8) : Check :=
  -- Place a sentinel byte before and after to verify cursor handling.
  let padded := hex "7e" ++ raw ++ hex "7f"
  equal s!"skip {name}" (MsgPack.skip? padded 1 depth) (some (1 + raw.size))

def skipChecks : List Check :=
  [ skipExact "nil" (hex "c0")
  , skipExact "false" (hex "c2")
  , skipExact "true" (hex "c3")
  , skipExact "pos fixint" (hex "7f")
  , skipExact "neg fixint min" (hex "e0")
  , skipExact "neg fixint max" (hex "ff")
  , skipExact "uint8" (hex "ccff")
  , skipExact "uint16" (hex "cd0102")
  , skipExact "uint32" (hex "ce01020304")
  , skipExact "uint64" (hex "cf0102030405060708")
  , skipExact "int8" (hex "d080")
  , skipExact "int16" (hex "d18000")
  , skipExact "int32" (hex "d280000000")
  , skipExact "int64" (hex "d38000000000000000")
  , skipExact "float32" (hex "ca3f800000")
  , skipExact "float64" (hex "cb3ff0000000000000")
  , skipExact "fixstr empty" (hex "a0")
  , skipExact "fixstr" (hex "a3616263")
  , skipExact "str8" (hex "d9026869")
  , skipExact "str16" (hex "da00026869")
  , skipExact "str32" (hex "db000000026869")
  , skipExact "bin8" (hex "c402aabb")
  , skipExact "bin16" (hex "c50001aa")
  , skipExact "bin32" (hex "c600000001aa")
  , skipExact "fixext1" (hex "d401aa")
  , skipExact "fixext2" (hex "d501aabb")
  , skipExact "fixext4" (hex "d601" ++ fill 4 0xaa)
  , skipExact "fixext8" (hex "d701" ++ fill 8 0xaa)
  , skipExact "fixext16" (hex "d801" ++ fill 16 0xaa)
  , skipExact "ext8 empty" (hex "c70001")
  , skipExact "ext8" (hex "c70201aabb")
  , skipExact "ext16" (hex "c8000201aabb")
  , skipExact "ext32" (hex "c90000000201aabb")
  , skipExact "fixarray" (hex "9201a26f6b")
  , skipExact "array16" (hex "dc0002c0c3")
  , skipExact "array32" (hex "dd00000001ff")
  , skipExact "fixmap empty" (hex "80")
  , skipExact "fixmap" (hex "82a16101a162c3")
  , skipExact "map16" (hex "de00010102")
  , skipExact "map32" (hex "df000000010102")
  , equal "skip truncated str" (MsgPack.skip? (hex "a36162") 0 4) none
  , equal "skip truncated float32" (MsgPack.skip? (hex "ca010203") 0 4) none
  , equal "skip truncated ext8 missing type" (MsgPack.skip? (hex "c700") 0 4) none
  , equal "skip truncated map value" (MsgPack.skip? (hex "8101") 0 4) none
  , equal "skip rejects 0xc1" (MsgPack.skip? (hex "c1") 0 4) none
  , equal "skip rejects nested 0xc1" (MsgPack.skip? (hex "91c1") 0 4) none
  , equal "nil? rejects 0xc1" (MsgPack.nil? (hex "c1") 0) none
  , equal "bool? rejects 0xc1" (MsgPack.bool? (hex "c1") 0) none
  , equal "uint? rejects 0xc1" (MsgPack.uint? (hex "c1") 0) none
  , equal "bin? rejects 0xc1" (MsgPack.bin? (hex "c1") 0) none
  , equal "array? rejects 0xc1" (MsgPack.array? (hex "c1") 0) none
  , equal "depth 0 rejects nil" (MsgPack.skip? (hex "c0") 0 0) none
  , equal "depth 1 accepts nil" (MsgPack.skip? (hex "c0") 0 1) (some 1)
  , equal "depth 1 accepts empty array" (MsgPack.skip? (hex "90") 0 1) (some 1)
  , equal "depth 1 accepts empty map" (MsgPack.skip? (hex "80") 0 1) (some 1)
  , equal "depth 1 rejects [nil]" (MsgPack.skip? (hex "91c0") 0 1) none
  , equal "depth 2 accepts [nil]" (MsgPack.skip? (hex "91c0") 0 2) (some 2)
  , equal "depth 2 rejects [[nil]]" (MsgPack.skip? (hex "9191c0") 0 2) none
  , equal "depth 3 accepts [[nil]]" (MsgPack.skip? (hex "9191c0") 0 3) (some 3)
  , equal "depth 2 rejects {1: [2]}" (MsgPack.skip? (hex "81019102") 0 2) none
  , equal "depth 3 accepts {1: [2]}" (MsgPack.skip? (hex "81019102") 0 3) (some 4)
  , equal "depth 3 rejects [[[nil]]]" (MsgPack.skip? (hex "919191c0") 0 3) none ]

def main : IO UInt32 :=
  run (scalarChecks ++ containerChecks ++ skipChecks)
