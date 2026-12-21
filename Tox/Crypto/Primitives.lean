import Tox.Base.WireBytes

/-!
Abstract cryptographic primitives (operations only).

`Primitives β σ` takes `σ` as an `outParam` for the opaque secret-key type, so
`Primitives β σ` and every key, state, and interface type stay in `Type`. Wire and interface
types mention only `β`. Secret serialisation is omitted here so the core cannot
turn a secret into wire bytes.

Algebraic laws live in `Proof/Laws.lean` so the engine never imports axioms
about libsodium.
-/

namespace Tox.Crypto

/-- Authentication tag size in bytes for `crypto_box` (XSalsa20-Poly1305). -/
def macSize : Nat := 16

/-- Cryptographic primitives over wire bytes `β` and secret type `σ`. -/
class Primitives (β : Type) (σ : outParam Type) [WireBytes β] where
  publicKey : σ → Fixed β 32
  /-- X25519 + HSalsa20 key agreement. Returns `none` on low-order or invalid keys. -/
  shared : σ → Fixed β 32 → Option σ
  /-- Raw X25519 key agreement. Returns `none` on low-order or invalid keys. -/
  x25519 : σ → Fixed β 32 → Option σ
  /-- Untyped authenticated encryption, appending a 16-byte MAC. -/
  «seal» : σ → Fixed β 24 → β → β
  /-- Untyped authenticated decryption. -/
  «open» : σ → Fixed β 24 → β → Option β
  /-- IETF ChaCha20-Poly1305 with a 12-byte zero nonce (key, AD, plaintext). -/
  aeadSeal : σ → β → β → β
  /-- IETF ChaCha20-Poly1305 decryption with a 12-byte zero nonce (key, AD, ciphertext). -/
  aeadOpen : σ → β → β → Option β
  /-- XChaCha20-Poly1305-IETF with a 24-byte nonce and empty AD. -/
  xchachaSeal : σ → Fixed β 24 → β → β
  /-- XChaCha20-Poly1305-IETF decryption with a 24-byte nonce and empty AD. -/
  xchachaOpen : σ → Fixed β 24 → β → Option β
  signPublic : σ → Fixed β 32
  sign : σ → β → Fixed β 64
  verify : Fixed β 32 → β → Fixed β 64 → Bool
  /-- Convert an Ed25519 seed to the matching X25519 secret key. -/
  signBoxSecret : σ → σ
  /-- Convert an Ed25519 public key to the matching X25519 public key. -/
  signBoxPublic : Fixed β 32 → Option (Fixed β 32)
  sha256 : β → Fixed β 32
  sha512 : β → Fixed β 64
  /-- Unkeyed BLAKE2b-512 hash. -/
  blake2b : β → Fixed β 64
  /-- Load a public 64-byte initial Noise chaining key as two 32-byte secrets. -/
  noiseInitCk : Bytes 64 → σ × σ
  /-- Noise HKDF-BLAKE2b-512 for MixKey. Returns the new 64-byte chaining key and
  the first 32 bytes of the second output. -/
  noiseMixKey : σ × σ → σ → (σ × σ) × σ
  /-- Noise HKDF-BLAKE2b-512 for Split with empty input. Returns the first 32
  bytes of each output. -/
  noiseSplit : σ × σ → σ × σ
  /-- 32-byte symmetric authentication tag (HMAC-SHA512-256). -/
  mac : σ → β → Fixed β 32
  /-- Constant-time verification of a 32-byte authentication tag. -/
  macVerify : σ → Fixed β 32 → β → Bool
  /-- Add `k` to a 24-byte nonce as a big-endian integer modulo 2^192. -/
  nonceAdd : Fixed β 24 → Nat → Fixed β 24
  /-- Last two bytes of a 24-byte nonce as a big-endian `UInt16`. -/
  nonceTail : Fixed β 24 → UInt16
  /-- Draw a fresh secret from a deterministic stream (a fresh name in proofs). -/
  drawSecret : σ → Nat → σ
  /-- Draw a fresh 24-byte nonce from a deterministic stream. -/
  randomNonce : σ → Nat → Fixed β 24
  /-- Draw `n` plain concrete random bytes (for example nospam or probe salts). -/
  drawBytes : σ → Nat → (n : Nat) → Bytes n
  /-- Draw a plain concrete random `UInt64` (for example request IDs). -/
  drawU64 : σ → Nat → UInt64
  /-- Compare big-endian XOR distances of `a` and `b` from `base`. -/
  xorDistance : Fixed β 32 → Fixed β 32 → Fixed β 32 → Ordering
  /-- Number of leading bits shared by two 32-byte keys, or `none` if equal. -/
  sharedPrefixBits : Fixed β 32 → Fixed β 32 → Option Nat
  /-- Read byte `i` of a 32-byte public key or hash. -/
  keyByte : Fixed β 32 → Fin 32 → UInt8
  /-- XOR of byte `i` of two 32-byte public keys or hashes. -/
  keyXor : Fixed β 32 → Fixed β 32 → Fin 32 → UInt8
  /-- 2-byte XOR checksum of even (low byte) and odd (high byte) positions. -/
  xorChecksum : β → UInt16
  /-- 32-bit Jenkins one-at-a-time fingerprint of a 32-byte public key. -/
  fingerprint : Fixed β 32 → UInt32

namespace BitOps

/-- Number of leading zero bits in a non-zero byte. -/
def leadingZeros (x : UInt8) : Nat :=
  if x ≥ 128 then 0 else if x ≥ 64 then 1 else if x ≥ 32 then 2 else if x ≥ 16 then 3
  else if x ≥ 8 then 4 else if x ≥ 4 then 5 else if x ≥ 2 then 6 else 7

/-- Compare big-endian XOR distances from three byte-projection functions. -/
def xorDistanceBy (getBase getA getB : Fin 32 → UInt8) : Ordering :=
  go 0
where
  go (i : Nat) : Ordering :=
    if h : i < 32 then
      let idx : Fin 32 := ⟨i, h⟩
      let x := getBase idx
      match compare (x ^^^ getA idx) (x ^^^ getB idx) with
      | .eq => go (i + 1)
      | o => o
    else .eq
  termination_by 32 - i

/-- Count leading shared bits from two byte-projection functions. -/
def sharedPrefixBitsBy (getA getB : Fin 32 → UInt8) : Option Nat :=
  go 0
where
  go (i : Nat) : Option Nat :=
    if h : i < 32 then
      let idx : Fin 32 := ⟨i, h⟩
      let x := getA idx ^^^ getB idx
      if x = 0 then go (i + 1) else some (8 * i + leadingZeros x)
    else none
  termination_by 32 - i

/-- Jenkins one-at-a-time 32-bit hash over 32 projected bytes. -/
def jenkins32By (get : Fin 32 → UInt8) : UInt32 :=
  let h := go 0 0
  let h := h + (h <<< 3)
  let h := h ^^^ (h >>> 11)
  h + (h <<< 15)
where
  go (i : Nat) (h : UInt32) : UInt32 :=
    if hi : i < 32 then
      let h := h + (get ⟨i, hi⟩).toUInt32
      let h := h + (h <<< 10)
      go (i + 1) (h ^^^ (h >>> 6))
    else h
  termination_by 32 - i

/-- 2-byte XOR checksum over a concrete `ByteArray` (even byte low, odd high). -/
def xorChecksumBytes (data : ByteArray) : UInt16 :=
  let (even, odd, _) := data.foldl (init := ((0 : UInt8), (0 : UInt8), false))
    fun (e, o, isOdd) x =>
      if isOdd then (e, o ^^^ x, false) else (e ^^^ x, o, true)
  even.toUInt16 ||| odd.toUInt16 <<< 8

/-- Add `k` to a 24-byte `ByteArray` nonce (big-endian, modulo 2^192). -/
def byteArrayNonceAdd (n : Fixed ByteArray 24) (k : Nat) : Fixed ByteArray 24 :=
  go 24 n.data n.size_eq k
where
  go : (rem : Nat) → (b : ByteArray) → b.size = 24 → Nat → Fixed ByteArray 24
    | 0, b, hs, _ => ⟨b, hs⟩
    | r + 1, b, hs, carry =>
      if carry == 0 then ⟨b, hs⟩
      else if hr : r < b.size then
        let sum := b[r].toNat + carry
        let b' := b.set r (sum % 256).toUInt8 hr
        have hs' : b'.size = 24 := by
          change (b.data.set r (sum % 256).toUInt8 hr).size = 24
          rw [Array.size_set]
          exact hs
        go r b' hs' (sum / 256)
      else ⟨b, hs⟩

/-- Last two bytes of a 24-byte `ByteArray` nonce as a big-endian `UInt16`. -/
@[inline] def byteArrayNonceTail (n : Fixed ByteArray 24) : UInt16 :=
  (n.getConcrete 22).toUInt16 <<< 8 ||| (n.getConcrete 23).toUInt16

@[inline] def byteArrayKeyByte (b : Fixed ByteArray 32) (i : Fin 32) : UInt8 :=
  b.getConcrete i.val i.isLt

/-- `xorDistanceBy` for concrete keys. The DHT does this for all nodes that it knows, and this loop
is about 3 times faster without functions for the bytes. -/
def byteArrayXorDistance (base a b : Fixed ByteArray 32) : Ordering :=
  go 0
where
  go (i : Nat) : Ordering :=
    if h : i < 32 then
      let x := byteArrayKeyByte base ⟨i, h⟩
      let y := byteArrayKeyByte a ⟨i, h⟩
      let z := byteArrayKeyByte b ⟨i, h⟩
      if y == z then go (i + 1)
      else if x ^^^ y < x ^^^ z then .lt else .gt
    else .eq
  termination_by 32 - i

end BitOps

end Tox.Crypto
