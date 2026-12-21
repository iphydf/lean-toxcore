import Tox.Crypto.Box

/-!
Noise IK symmetric state and transport channels for
`Noise_IK_25519_ChaChaPoly_BLAKE2b`.

Each `mixKey` call produces a single-use key, so handshake AEAD always uses a
12-byte zero nonce. After `split`, transport packets use XChaCha20-Poly1305 with
empty associated data and a 24-byte nonce starting at 0 in each direction.
Callers never pick a transport nonce.
-/

namespace Tox.Crypto

namespace Noise

/-- 64-byte Noise chaining key held as two opaque 32-byte secrets. -/
structure ChainKey (σ : Type) where
  private mk ::
  parts : σ × σ

@[ext]
theorem ChainKey.ext {a b : ChainKey σ} (h : a.parts = b.parts) : a = b := by
  cases a; cases b; cases h; rfl

/-- 32-byte ChaCha20-Poly1305 key derived by `mixKey` or `split`. -/
structure CipherKey (σ : Type) where
  private mk ::
  secret : σ

@[ext]
theorem CipherKey.ext {a b : CipherKey σ} (h : a.secret = b.secret) : a = b := by
  cases a; cases b; cases h; rfl

/-- Noise handshake hash and chaining key, 64 bytes each. -/
structure Symmetric (β σ : Type) [WireBytes β] where
  hash : Fixed β 64
  ck : ChainKey σ

/-- Protocol name for the Tox Noise IK handshake. -/
def protocolName : String := "Noise_IK_25519_ChaChaPoly_BLAKE2b"

private def padZero (n : Nat) (raw : ByteArray) : Bytes n :=
  ⟨⟨Array.ofFn fun (i : Fin n) => if h : i.val < raw.size then raw[i.val] else 0⟩,
    by rw [ByteArray.size, Array.size_ofFn]⟩

/-- `protocolName` padded with zero bytes to the 64-byte BLAKE2b-512 length. -/
def protocolNameBytes : Bytes 64 :=
  padZero 64 protocolName.toUTF8

section Ops

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Mix `data` into the handshake hash. -/
@[inline] def mixHash (data : β) (s : Symmetric β σ) : Symmetric β σ :=
  { s with hash := Primitives.blake2b (s.hash.data ++ data) }

/-- Run InitializeSymmetric, then mix in `prologue` and the responder static
key pre-message. -/
def «initialize» (prologue : β) (responderStatic : PublicKey β .identity) : Symmetric β σ :=
  let start : Symmetric β σ :=
    { hash := Fixed.ofLit protocolNameBytes
      ck := ⟨Primitives.noiseInitCk (β := β) protocolNameBytes⟩ }
  mixHash responderStatic.bytes.data (mixHash prologue start)

/-- Mix the raw X25519 output of `sk` and `pk` into `ck`. Returns `none` on a
low-order point. -/
def mixKeyWith (sk : SecretKey σ r) (pk : PublicKey β r') (ck : ChainKey σ) :
    Option (ChainKey σ × CipherKey σ) := do
  let dh ← Primitives.x25519 sk.secret pk.bytes
  let (ck', k) := Primitives.noiseMixKey (β := β) ck.parts dh
  some (⟨ck'⟩, ⟨k⟩)

/-- Mix the raw X25519 output of `sk` and `pk` into `s`. Returns `none` on a
low-order point. -/
@[inline] def mixKey (sk : SecretKey σ r) (pk : PublicKey β r') (s : Symmetric β σ) :
    Option (Symmetric β σ × CipherKey σ) :=
  (mixKeyWith sk pk s.ck).map fun (ck, k) => ({ s with ck }, k)

/-- Encrypt `plain` with the handshake hash as AD, then mix the ciphertext into
the hash. -/
def encryptAndHash (key : CipherKey σ) (plain : β) (s : Symmetric β σ) :
    β × Symmetric β σ :=
  let cipher := Primitives.aeadSeal key.secret s.hash.data plain
  (cipher, mixHash cipher s)

/-- Decrypt `cipher` with the handshake hash as AD, then mix the ciphertext into
the hash. -/
def decryptAndHash (key : CipherKey σ) (cipher : β) (s : Symmetric β σ) :
    Option (β × Symmetric β σ) := do
  let plain ← Primitives.aeadOpen key.secret s.hash.data cipher
  some (plain, mixHash cipher s)

/-- Derive the initiator send key, then the responder send key. -/
@[inline] def split (s : Symmetric β σ) : CipherKey σ × CipherKey σ :=
  let (k1, k2) := Primitives.noiseSplit (β := β) s.ck.parts
  (⟨k1⟩, ⟨k2⟩)

end Ops

end Noise

/-- Outgoing Noise transport channel. Sealing starts at nonce 0 and advances
`next` by 1 each time. -/
structure NoiseSender (β σ : Type) [WireBytes β] where
  private mk ::
  private key : Noise.CipherKey σ
  next : Nonce β

/-- Incoming windowed Noise transport channel starting at nonce 0. -/
structure NoiseReceiver (β σ : Type) [WireBytes β] where
  private mk ::
  private key : Noise.CipherKey σ
  base : Nonce β

section Transport

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Start an outgoing Noise transport channel at nonce 0. -/
@[inline] def NoiseSender.start (key : Noise.CipherKey σ) : NoiseSender β σ :=
  ⟨key, Nonce.zero⟩

/-- Seal raw bytes with the next nonce and advance the counter. -/
@[inline] def NoiseSender.sealRaw (c : NoiseSender β σ) (plain : β) :
    Nonce β × β × NoiseSender β σ :=
  let nonce := c.next
  let cipher := Primitives.xchachaSeal c.key.secret nonce.bytes plain
  (nonce, cipher, ⟨c.key, nonce.add 1⟩)

/-- Seal a `Wire` value with the next nonce and advance the counter. -/
@[inline] def NoiseSender.sealWire [Wire β α s] (c : NoiseSender β σ) (value : α) :
    Nonce β × Sealed β α × NoiseSender β σ :=
  let (nonce, cipher, c') := c.sealRaw (Wire.encode value)
  (nonce, ⟨cipher⟩, c')

/-- Start an incoming Noise transport channel at nonce 0. -/
@[inline] def NoiseReceiver.start (key : Noise.CipherKey σ) : NoiseReceiver β σ :=
  ⟨key, Nonce.zero⟩

/-- Decrypt a `0x1b` ciphertext using the 2-byte nonce tail. Advances the window
base by `nonceWindowStep` when `diff > 2 * nonceWindowStep`. -/
def NoiseReceiver.openRaw (c : NoiseReceiver β σ) (tail : UInt16) (cipher : β) :
    Option (β × NoiseReceiver β σ) := do
  let (nonce, diff) := reconstructNonce c.base tail
  let plain ← Primitives.xchachaOpen c.key.secret nonce.bytes cipher
  let base' := if diff > nonceWindowStep * 2 then c.base.add nonceWindowStep.toNat else c.base
  some (plain, ⟨c.key, base'⟩)

/-- Decrypt and decode a `0x1b` payload using the 2-byte nonce tail. -/
def NoiseReceiver.openWire [Wire β α s] (c : NoiseReceiver β σ) (tail : UInt16)
    (cipher : β) : Option (α × NoiseReceiver β σ) := do
  let (plain, c') ← c.openRaw tail cipher
  let value ← Wire.decode plain
  some (value, c')

end Transport

section Spec

variable {β σ : Type} [WireBytes β]

/-- `c` seals under `key`. -/
def NoiseSender.HoldsKey (c : NoiseSender β σ) (key : Noise.CipherKey σ) : Prop :=
  c.key = key

/-- `c` opens under `key`. -/
def NoiseReceiver.HoldsKey (c : NoiseReceiver β σ) (key : Noise.CipherKey σ) : Prop :=
  c.key = key

theorem NoiseSender.holdsKey_start (key : Noise.CipherKey σ) :
    (NoiseSender.start (β := β) key).HoldsKey key := rfl

theorem NoiseReceiver.holdsKey_start (key : Noise.CipherKey σ) :
    (NoiseReceiver.start (β := β) key).HoldsKey key := rfl

theorem NoiseSender.sealRaw_of_holds [Primitives β σ] {c : NoiseSender β σ}
    {key : Noise.CipherKey σ} (h : c.HoldsKey key) (plain : β) :
    (c.sealRaw plain).1 = c.next
      ∧ (c.sealRaw plain).2.1 = Primitives.xchachaSeal key.secret c.next.bytes plain
      ∧ (c.sealRaw plain).2.2.next = c.next.add 1
      ∧ (c.sealRaw plain).2.2.HoldsKey key := by
  cases c; cases h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem NoiseReceiver.openRaw_of_holds [Primitives β σ] {c : NoiseReceiver β σ}
    {key : Noise.CipherKey σ} (h : c.HoldsKey key) (tail : UInt16) (cipher : β) :
    let (nonce, diff) := reconstructNonce c.base tail
    match Primitives.xchachaOpen key.secret nonce.bytes cipher with
    | none => c.openRaw tail cipher = none
    | some plain =>
      ∃ c', c.openRaw tail cipher = some (plain, c')
        ∧ c'.HoldsKey key
        ∧ c'.base =
            if diff > nonceWindowStep * 2 then c.base.add nonceWindowStep.toNat else c.base := by
  rcases c with ⟨k, base⟩
  cases h
  dsimp only [NoiseReceiver.openRaw, bind, Option.bind]
  cases Primitives.xchachaOpen k.secret (reconstructNonce base tail).1.bytes cipher with
  | none => rfl
  | some plain => exact ⟨_, rfl, rfl, rfl⟩

end Spec

end Tox.Crypto
