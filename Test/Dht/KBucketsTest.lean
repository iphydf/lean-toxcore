import Test.Check
import Test.FakeCrypto
import Tox.Overlay.KBuckets

open Tox Tox.Crypto Tox.Overlay Test
open scoped Test.FakeCrypto

/-- A key with the specified first and last bytes and zeros in between. -/
def key (first last : UInt8) : PublicKey ByteArray .node :=
  let arr := Array.ofFn (n := 32) fun i =>
    if i.val == 0 then first else if i.val == 31 then last else 0
  ⟨⟨⟨arr⟩, by simp [WireBytes.size, ByteArray.size, arr]⟩⟩

def small (n : UInt8) : PublicKey ByteArray .node :=
  key 0 n

def keys (l : ClientList ByteArray Nat) : List UInt8 :=
  l.entries.toList.map fun (k, _) => k.bytes.getConcrete 31

def list (base : UInt8) (capacity : Nat) (nodes : List UInt8) : ClientList ByteArray Nat :=
  nodes.foldl (fun l n => l.insert (small n) n.toNat) (.empty (small base) capacity)

/-- Add nodes in this order. A bucket keeps the two that are closest to the base key. -/
def buckets (nodes : List (PublicKey ByteArray .node)) : KBuckets ByteArray Nat :=
  nodes.foldl (fun b k => b.update k (·.insert k 0)) (.empty (key 0x80 0) 2)

def main : IO UInt32 :=
  run
    -- Example from the spec: 6 is closer to 2 than 5.
    [ equal "6 is closer to 2 than 5" (PublicKey.compareDistance (small 2) (small 6) (small 5)) .lt
    , equal "5 is further from 2 than 6" (PublicKey.compareDistance (small 2) (small 5) (small 6)) .gt
    , equal "5 is closer to 6 than 2" (PublicKey.compareDistance (small 6) (small 5) (small 2)) .lt
    , holds "the fast distance is the same" <|
        let keyOf (i : Nat) := ((FakeCrypto.entropyOfNat i).secretKey (role := .node)).1.publicKey.bytes
        let ks := [(small 2).bytes, (small 5).bytes, (key 0 0xff).bytes, keyOf 1, keyOf 2, keyOf 3]
        ks.all fun x => ks.all fun y => ks.all fun z =>
          BitOps.byteArrayXorDistance x y z == BitOps.xorDistanceBy
            (BitOps.byteArrayKeyByte x) (BitOps.byteArrayKeyByte y) (BitOps.byteArrayKeyByte z)
    , equal "same distance" (PublicKey.compareDistance (small 2) (small 5) (small 5)) .eq
    , equal "first byte decides" (PublicKey.compareDistance (key 0 0) (key 1 0) (key 0 0xff)) .gt
    , equal "first bit differs" (PublicKey.bucketIndex? (key 0x80 0) (key 0x40 0)) (some 0)
    , equal "second bit differs" (PublicKey.bucketIndex? (key 0x80 0) (key 0xc0 0)) (some 1)
    , equal "eighth bit differs" (PublicKey.bucketIndex? (key 0x80 0) (key 0x81 0)) (some 7)
    , equal "last bit differs" (PublicKey.bucketIndex? (key 0x80 0) (key 0x80 1)) (some 255)
    , equal "no bucket for the base key" (PublicKey.bucketIndex? (key 0x80 0) (key 0x80 0)) none
    , equal "256 buckets" (buckets []).buckets.size 256
    , equal "sorted by distance" (keys (list 2 8 [5, 6, 3, 10])) [3, 6, 5, 10]
    , equal "furthest node dropped" (keys (list 2 2 [5, 6, 3])) [3, 6]
    , equal "further node not added" (keys (list 2 2 [3, 6, 5])) [3, 6]
    , equal "base key comes first" (keys (list 2 2 [5, 6, 2])) [2, 6]
    , equal "no capacity" (keys (list 2 0 [3])) []
    , equal "value replaced" (((list 2 2 [3, 6]).insert (small 6) 60).find? (small 6)) (some 60)
    , equal "replacing keeps the others" (keys ((list 2 2 [3, 6]).insert (small 6) 60)) [3, 6]
    , equal "value modified" (((list 2 2 [3, 6]).modify (small 3) (· + 1)).find? (small 3)) (some 4)
    , equal "removed" (keys ((list 2 4 [3, 6, 5]).remove (small 6))) [3, 5]
    , equal "removing an unknown key" (keys ((list 2 4 [3]).remove (small 9))) [3]
    , equal "not found" ((list 2 4 [3]).find? (small 9)) none
    , holds "viable with room" ((list 2 2 [3]).viable (small 5))
    , holds "viable when closer" ((list 2 2 [6, 5]).viable (small 3))
    , holds "not viable when further" (!(list 2 2 [3, 6]).viable (small 5))
    , holds "not viable when known" (!(list 2 2 [3]).viable (small 3))
    , holds "base key viable" ((list 2 2 [6, 5]).viable (small 2))
    , equal "values mapped" (((list 2 2 [3, 6]).map fun _ v => v * 2).find? (small 6)) (some 12)
    , holds "full" (list 2 2 [3, 6]).isFull
    , holds "not full" (!(list 2 2 [3]).isFull)
    , equal "bucket size" (buckets [key 0x40 1, key 0x40 2, key 0x40 3]).size 2
    , equal "full bucket keeps its nodes"
        ([key 0x40 2, key 0x40 3].map (buckets [key 0x40 1, key 0x40 2, key 0x40 3]).find?) [some 0, none]
    , equal "other bucket has room" (buckets [key 0x40 1, key 0x40 2, key 0xc0 0]).size 3
    , equal "base key not added" (buckets [key 0x80 0]).size 0
    , equal "bucket value modified"
        (((buckets [key 0x40 1]).modify (key 0x40 1) (· + 5)).find? (key 0x40 1)) (some 5)
    , equal "bucket removed" ((buckets [key 0x40 1, key 0xc0 0]).remove (key 0x40 1)).size 1
    , equal "nearest bucket first"
        ((buckets [key 0x40 1, key 0x80 1, key 0xc0 0]).entries.toList.map
          fun (k, _) => k.bytes.getConcrete 0)
        [0x80, 0xc0, 0x40] ]
