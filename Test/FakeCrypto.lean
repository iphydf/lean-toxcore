import Tox.Crypto.Key
import Tox.Framework.Program

/-!
Cheap, non-cryptographic `Primitives ByteArray` instance for fast tests.

`seal` prepends a 16-byte keyed tag to the plaintext, so `open` still rejects a
wrong key, wrong nonce, or tampered ciphertext, except under `forgedTag`. `shared` is
commutative and rejects the all-zero public key to exercise low-order point handling.
-/

namespace Test

/-- Get all logged errors. We log one if a timer stays eligible after it fired. -/
def errors {β σ : Type} [Tox.WireBytes β] (ctx : Tox.Framework.StepCtx β σ) : Array String :=
  (ctx.logs.filter (·.level == .error)).map (·.message)

namespace FakeCrypto

open Tox Tox.Crypto

structure Secret where
  bytes : Fixed ByteArray 32
  deriving DecidableEq

private def splitmix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

private def mixBytes (init : UInt64) (bs : ByteArray) : UInt64 :=
  let h := bs.foldl (init := init) fun h b =>
    (h ^^^ b.toUInt64) * 0x100000001b3
  splitmix (h ^^^ bs.size.toUInt64)

private def expand (n : Nat) (domain : UInt64) (parts : List ByteArray) : Fixed ByteArray n :=
  let s0 := parts.foldl mixBytes (splitmix domain)
  let s1 := parts.foldl mixBytes (splitmix (domain ^^^ 0xa5a5a5a5a5a5a5a5))
  let arr := Array.ofFn fun (i : Fin n) =>
    let lane := if (i.val / 8) % 2 == 0 then s0 else s1
    let word := splitmix (lane + (i.val / 8).toUInt64 * 0x9e3779b97f4a7c15)
    (word >>> ((i.val % 8) * 8).toUInt64).toUInt8
  ⟨⟨arr⟩, by simp [WireBytes.size, ByteArray.size, arr]⟩

private def u64Bytes (x : UInt64) : ByteArray :=
  (Codec.u64 (β := ByteArray)).encode x

private def isAllZero (b : Fixed ByteArray 32) : Bool :=
  b == Fixed.zero 32

/-- Clear the top bit of byte 31 to match valid X25519 public keys. -/
private def maskKey (b : Fixed ByteArray 32) : Fixed ByteArray 32 :=
  have h : 31 < b.data.size := by
    have hs := b.size_eq
    change b.data.size = 32 at hs
    omega
  let d := b.data.set 31 (b.data[31] &&& 0x7f) h
  ⟨d, by
    change (b.data.data.set 31 _ h).size = 32
    rw [Array.size_set]
    exact b.size_eq⟩

private def fakeDh (domain : UInt64) (sk : Secret) (pk : Fixed ByteArray 32) : Option Secret :=
  let skPub := maskKey sk.bytes
  if isAllZero skPub || isAllZero pk then none
  else
    let (lo, hi) :=
      match byteArrayCompare skPub.data pk.data with
      | .gt => (pk.data, skPub.data)
      | _ => (skPub.data, pk.data)
    some ⟨expand 32 domain [lo, hi]⟩

private def fakeSeal (domain : UInt64) (k : Secret) (ctx plain : ByteArray) : ByteArray :=
  (expand 16 domain [k.bytes.data, ctx, plain]).data ++ plain

/-- Tag that opens with every key. Tests use this to forge packets. -/
def forgedTag : ByteArray := ⟨Array.replicate macSize 0xee⟩

private def fakeOpen (domain : UInt64) (k : Secret) (ctx cipher : ByteArray) :
    Option ByteArray :=
  if cipher.size < macSize then none
  else
    let tag := cipher.extract 0 macSize
    let plain := cipher.extract macSize cipher.size
    if tag == forgedTag || tag == (expand 16 domain [k.bytes.data, ctx, plain]).data then some plain
    else none

@[instance_reducible]
def inst : Primitives ByteArray Secret where
  publicKey sk := maskKey sk.bytes
  shared := fakeDh 0x01
  x25519 := fakeDh 0x0c
  «seal» k n plain := fakeSeal 0x02 k n.data plain
  «open» k n cipher := fakeOpen 0x02 k n.data cipher
  aeadSeal := fakeSeal 0x13
  aeadOpen := fakeOpen 0x13
  xchachaSeal k n plain := fakeSeal 0x14 k n.data plain
  xchachaOpen k n cipher := fakeOpen 0x14 k n.data cipher
  signPublic sk := sk.bytes
  sign sk msg := expand 64 0x03 [sk.bytes.data, msg]
  verify pk msg sig := sig == expand 64 0x03 [pk.data, msg]
  signBoxSecret sk := ⟨expand 32 0x04 [sk.bytes.data]⟩
  signBoxPublic pk :=
    if isAllZero pk then none
    else
      let out := maskKey (expand 32 0x04 [pk.data])
      if isAllZero out then none else some out
  sha256 msg := expand 32 0x05 [msg]
  sha512 msg := expand 64 0x06 [msg]
  blake2b msg := expand 64 0x0d [msg]
  noiseInitCk b :=
    have hs := b.size_eq
    (⟨Fixed.ofConcrete (Bytes.slice b.data 0 32 (by omega))⟩,
      ⟨Fixed.ofConcrete (Bytes.slice b.data 32 32 (by omega))⟩)
  noiseMixKey ck dh :=
    let parts := [ck.1.bytes.data, ck.2.bytes.data, dh.bytes.data]
    ((⟨expand 32 0x0e parts⟩, ⟨expand 32 0x0f parts⟩), ⟨expand 32 0x10 parts⟩)
  noiseSplit ck :=
    let parts := [ck.1.bytes.data, ck.2.bytes.data]
    (⟨expand 32 0x11 parts⟩, ⟨expand 32 0x12 parts⟩)
  mac sk msg := expand 32 0x07 [sk.bytes.data, msg]
  macVerify sk tag msg := tag == expand 32 0x07 [sk.bytes.data, msg]
  nonceAdd := BitOps.byteArrayNonceAdd
  nonceTail := BitOps.byteArrayNonceTail
  drawSecret seed idx := ⟨expand 32 0x08 [seed.bytes.data, u64Bytes idx.toUInt64]⟩
  randomNonce seed idx := expand 24 0x09 [seed.bytes.data, u64Bytes idx.toUInt64]
  drawBytes seed idx n := (expand n 0x0a [seed.bytes.data, u64Bytes idx.toUInt64]).toConcrete
  drawU64 seed idx := mixBytes (mixBytes (splitmix 0x0b) seed.bytes.data) (u64Bytes idx.toUInt64)
  xorDistance base a b :=
    BitOps.xorDistanceBy (BitOps.byteArrayKeyByte base) (BitOps.byteArrayKeyByte a)
      (BitOps.byteArrayKeyByte b)
  sharedPrefixBits a b :=
    BitOps.sharedPrefixBitsBy (BitOps.byteArrayKeyByte a) (BitOps.byteArrayKeyByte b)
  keyByte := BitOps.byteArrayKeyByte
  keyXor a b i := BitOps.byteArrayKeyByte a i ^^^ BitOps.byteArrayKeyByte b i
  xorChecksum := BitOps.xorChecksumBytes
  fingerprint k := BitOps.jenkins32By (BitOps.byteArrayKeyByte k)

scoped instance : Primitives ByteArray Secret := inst

/-- Deterministic entropy stream for tests. -/
def entropyOfNat (n : Nat) : Entropy ByteArray Secret :=
  ⟨⟨expand 32 0xff [u64Bytes n.toUInt64]⟩, 0⟩

def entropyOfSeed (seed : Bytes 32) : Entropy ByteArray Secret :=
  ⟨⟨Fixed.ofConcrete seed⟩, 0⟩

end FakeCrypto

end Test
