import Tox.Crypto.Key

/-!
libsodium implementation of `Primitives ByteArray`. Secret bytes live outside the
Lean heap in `Tox/Crypto/sodium.c` and are zeroed when freed. Only the engine,
client, apps, and tests import this module; the pure core never does.
-/

namespace Tox.Crypto.Sodium

private opaque SecretPointed : NonemptyType

/-- 32 secret bytes stored in C memory and zeroed on finalisation. -/
def Secret : Type := SecretPointed.type

instance : Nonempty Secret := SecretPointed.property

namespace Secret

@[extern "tox_secret_of_bytes"]
opaque ofBytes (bytes : @& Bytes 32) : Secret

@[extern "tox_secret_to_bytes"]
opaque toBytes (secret : @& Secret) : Bytes 32

/-- Read 32 random bytes from the operating system. -/
@[extern "tox_secret_random"]
opaque random : IO Secret

@[extern "tox_secret_public"]
private opaque publicBytes (secret : @& Secret) : Bytes 32

@[extern "tox_secret_shared"]
private opaque shared (secret : @& Secret) (pub : @& Bytes 32) : Option Secret

@[extern "tox_secret_x25519"]
private opaque x25519 (secret : @& Secret) (pub : @& Bytes 32) : Option Secret

@[extern "tox_sign_public"]
private opaque signPublic (seed : @& Secret) : Bytes 32

@[extern "tox_sign"]
private opaque sign (seed : @& Secret) (message : @& ByteArray) : Bytes 64

@[extern "tox_sign_verify"]
private opaque signVerify (pub : @& Bytes 32) (message : @& ByteArray)
    (signature : @& Bytes 64) : Bool

@[extern "tox_sign_box_secret"]
private opaque signBoxSecret (seed : @& Secret) : Secret

@[extern "tox_sign_box_public"]
private opaque signBoxPublic (pub : @& Bytes 32) : Option (Bytes 32)

@[extern "tox_stream_bytes"]
private opaque streamBytes (seed : @& Secret) (index : UInt64) (size : @& Nat) : Bytes size

@[extern "tox_stream_secret"]
private opaque streamSecret (seed : @& Secret) (index : UInt64) : Secret

@[extern "tox_box_seal"]
private opaque boxSeal (key : @& Secret) (nonce : @& Bytes 24) (plain : @& ByteArray) : ByteArray

@[extern "tox_box_open"]
private opaque boxOpen (key : @& Secret) (nonce : @& Bytes 24) (cipher : @& ByteArray) :
    Option ByteArray

@[extern "tox_aead_seal"]
private opaque aeadSeal (key : @& Secret) (ad : @& ByteArray) (plain : @& ByteArray) : ByteArray

@[extern "tox_aead_open"]
private opaque aeadOpen (key : @& Secret) (ad : @& ByteArray) (cipher : @& ByteArray) :
    Option ByteArray

@[extern "tox_xchacha_seal"]
private opaque xchachaSeal (key : @& Secret) (nonce : @& Bytes 24) (plain : @& ByteArray) :
    ByteArray

@[extern "tox_xchacha_open"]
private opaque xchachaOpen (key : @& Secret) (nonce : @& Bytes 24) (cipher : @& ByteArray) :
    Option ByteArray

@[extern "tox_auth"]
private opaque auth (key : @& Secret) (data : @& ByteArray) : Bytes 32

@[extern "tox_auth_verify"]
private opaque authVerify (key : @& Secret) (tag : @& Bytes 32) (data : @& ByteArray) : Bool

@[extern "tox_sha512"]
private opaque sha512 (data : @& ByteArray) : Bytes 64

@[extern "tox_sha256"]
private opaque sha256 (data : @& ByteArray) : Bytes 32

@[extern "tox_blake2b"]
private opaque blake2b (data : @& ByteArray) : Bytes 64

@[extern "tox_noise_mix_key"]
private opaque noiseMixKey (ck0 ck1 dh : @& Secret) : (Secret × Secret) × Secret

@[extern "tox_noise_split"]
private opaque noiseSplit (ck0 ck1 : @& Secret) : Secret × Secret

end Secret

@[instance_reducible]
def inst : Primitives ByteArray Secret where
  publicKey sk := Fixed.ofConcrete (Secret.publicBytes sk)
  shared sk pk := Secret.shared sk pk.toConcrete
  x25519 sk pk := Secret.x25519 sk pk.toConcrete
  «seal» sk n plain := Secret.boxSeal sk n.toConcrete plain
  «open» sk n cipher := Secret.boxOpen sk n.toConcrete cipher
  aeadSeal := Secret.aeadSeal
  aeadOpen := Secret.aeadOpen
  xchachaSeal sk n plain := Secret.xchachaSeal sk n.toConcrete plain
  xchachaOpen sk n cipher := Secret.xchachaOpen sk n.toConcrete cipher
  signPublic seed := Fixed.ofConcrete (Secret.signPublic seed)
  sign seed msg := Fixed.ofConcrete (Secret.sign seed msg)
  verify pk msg sig := Secret.signVerify pk.toConcrete msg sig.toConcrete
  signBoxSecret := Secret.signBoxSecret
  signBoxPublic pk := (Secret.signBoxPublic pk.toConcrete).map Fixed.ofConcrete
  sha256 msg := Fixed.ofConcrete (Secret.sha256 msg)
  sha512 msg := Fixed.ofConcrete (Secret.sha512 msg)
  blake2b msg := Fixed.ofConcrete (Secret.blake2b msg)
  noiseInitCk b :=
    have hs := b.size_eq
    (Secret.ofBytes (Bytes.slice b.data 0 32 (by omega)),
      Secret.ofBytes (Bytes.slice b.data 32 32 (by omega)))
  noiseMixKey ck dh := Secret.noiseMixKey ck.1 ck.2 dh
  noiseSplit ck := Secret.noiseSplit ck.1 ck.2
  mac sk msg := Fixed.ofConcrete (Secret.auth sk msg)
  macVerify sk tag msg := Secret.authVerify sk tag.toConcrete msg
  nonceAdd := BitOps.byteArrayNonceAdd
  nonceTail := BitOps.byteArrayNonceTail
  drawSecret seed idx := Secret.streamSecret seed idx.toUInt64
  randomNonce seed idx := Fixed.ofConcrete (Secret.streamBytes seed idx.toUInt64 24)
  drawBytes seed idx n := Secret.streamBytes seed idx.toUInt64 n
  drawU64 seed idx :=
    let b := Secret.streamBytes seed idx.toUInt64 8
    b.data.foldl (fun acc x => acc <<< 8 ||| x.toUInt64) 0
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

/-- Create a fresh entropy stream from the operating system RNG. -/
def freshEntropy : IO (Entropy ByteArray Secret) :=
  return ⟨← Secret.random, 0⟩

/-- Create a deterministic entropy stream from a 32-byte seed. -/
def entropyOfSeed (seed : Bytes 32) : Entropy ByteArray Secret :=
  ⟨Secret.ofBytes seed, 0⟩

/-- Load a saved X25519 secret key at the edge. -/
@[inline] def secretOfBytes (b : Bytes 32) : SecretKey Secret role :=
  ⟨Secret.ofBytes b⟩

/-- Export an X25519 secret key to 32 bytes for saving. -/
@[inline] def secretToBytes (k : SecretKey Secret role) : Bytes 32 :=
  Secret.toBytes k.secret

end Tox.Crypto.Sodium
