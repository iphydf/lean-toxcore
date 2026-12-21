import Tox.Base.Codec
import Tox.Crypto.Primitives

/-!
Role-typed cryptographic keys, hashes, signatures, nonces, and entropy streams.
Each key carries its role in the type so keys for different purposes cannot be
mixed. Secret wrappers have no `Repr`, `BEq`, or `Wire` instances.
-/

namespace Tox.Crypto

/-- Purpose of an X25519 key pair. -/
inductive KeyRole where
  | identity
  | node
  | onion
  | data
  | session
  | relaySession
  | group
  | member
  deriving DecidableEq, Ord, Hashable, Repr

/-- Purpose of an Ed25519 signing key pair. -/
inductive SignRole where
  | group
  | member
  deriving DecidableEq, Ord, Hashable, Repr

def SignRole.toKeyRole : SignRole → KeyRole
  | .group => .group
  | .member => .member

structure PublicKey (β : Type) [WireBytes β] (role : KeyRole) where
  bytes : Fixed β 32
  deriving DecidableEq, Hashable, Repr

instance [WireBytes β] : Ord (PublicKey β role) := ⟨fun a b => compare a.bytes b.bytes⟩
instance [WireBytes β] : Wire β (PublicKey β role) .bounded :=
  ⟨(Codec.fixed 32).map .mk (·.bytes)⟩

structure SignPublicKey (β : Type) [WireBytes β] (role : SignRole) where
  bytes : Fixed β 32
  deriving DecidableEq, Hashable, Repr

instance [WireBytes β] : Ord (SignPublicKey β role) := ⟨fun a b => compare a.bytes b.bytes⟩
instance [WireBytes β] : Wire β (SignPublicKey β role) .bounded :=
  ⟨(Codec.fixed 32).map .mk (·.bytes)⟩

structure Signature (β : Type) [WireBytes β] where
  bytes : Fixed β 64
  deriving DecidableEq, Hashable, Repr

instance [WireBytes β] : Ord (Signature β) := ⟨fun a b => compare a.bytes b.bytes⟩
instance [WireBytes β] : Wire β (Signature β) .bounded :=
  ⟨(Codec.fixed 64).map .mk (·.bytes)⟩

structure Nonce (β : Type) [WireBytes β] where
  bytes : Fixed β 24
  deriving DecidableEq, Hashable, Repr

instance [WireBytes β] : Ord (Nonce β) := ⟨fun a b => compare a.bytes b.bytes⟩
instance [WireBytes β] : Wire β (Nonce β) .bounded :=
  ⟨(Codec.fixed 24).map .mk (·.bytes)⟩

structure Hash32 (β : Type) [WireBytes β] where
  bytes : Fixed β 32
  deriving DecidableEq, Hashable, Repr

instance [WireBytes β] : Ord (Hash32 β) := ⟨fun a b => compare a.bytes b.bytes⟩
instance [WireBytes β] : Wire β (Hash32 β) .bounded :=
  ⟨(Codec.fixed 32).map .mk (·.bytes)⟩

structure Hash64 (β : Type) [WireBytes β] where
  bytes : Fixed β 64
  deriving DecidableEq, Hashable, Repr

instance [WireBytes β] : Ord (Hash64 β) := ⟨fun a b => compare a.bytes b.bytes⟩
instance [WireBytes β] : Wire β (Hash64 β) .bounded :=
  ⟨(Codec.fixed 64).map .mk (·.bytes)⟩

structure Tag32 (β : Type) [WireBytes β] where
  bytes : Fixed β 32
  deriving DecidableEq, Hashable, Repr

instance [WireBytes β] : Ord (Tag32 β) := ⟨fun a b => compare a.bytes b.bytes⟩
instance [WireBytes β] : Wire β (Tag32 β) .bounded :=
  ⟨(Codec.fixed 32).map .mk (·.bytes)⟩

structure SecretKey (σ : Type) (role : KeyRole) where
  secret : σ

structure SignSecretKey (σ : Type) (role : SignRole) where
  secret : σ

structure SharedKey (σ : Type) where
  secret : σ

structure AuthKey (σ : Type) where
  secret : σ

/-- Replayable entropy stream. `index` is a `Nat` so symbolic freshness proofs
never wrap. -/
structure Entropy (β σ : Type) where
  seed : σ
  index : Nat := 0

section WireHelpers

variable {β : Type} [WireBytes β]

@[inline] def Nonce.zero : Nonce β := ⟨Fixed.zero 24⟩
@[inline] def Hash32.zero : Hash32 β := ⟨Fixed.zero 32⟩
@[inline] def Tag32.zero : Tag32 β := ⟨Fixed.zero 32⟩
@[inline] def PublicKey.zero (role : KeyRole) : PublicKey β role := ⟨Fixed.zero 32⟩

/-- Explicit view of a DHT public key as the first-hop onion sender key. -/
@[inline] def PublicKey.asOnion (k : PublicKey β .node) : PublicKey β .onion := ⟨k.bytes⟩

/-- First 8 hex characters of a public key, for status logs. -/
def PublicKey.shortHex (k : PublicKey β role) : String :=
  ((WireBytes.showHex k.bytes.data).take 8).toString

/-- First 8 hex characters of a signing public key, for status logs. -/
def SignPublicKey.shortHex (k : SignPublicKey β role) : String :=
  ((WireBytes.showHex k.bytes.data).take 8).toString

@[inline] def PublicKey.ofBytes? (raw : ByteArray) : Option (PublicKey ByteArray role) :=
  (Bytes.ofByteArray? raw).map fun b => ⟨Fixed.ofConcrete b⟩

@[inline] def SignPublicKey.ofBytes? (raw : ByteArray) : Option (SignPublicKey ByteArray role) :=
  (Bytes.ofByteArray? raw).map fun b => ⟨Fixed.ofConcrete b⟩

end WireHelpers

section CryptoHelpers

variable {β σ : Type} [WireBytes β] [Primitives β σ]

@[inline] def SecretKey.publicKey (k : SecretKey σ role) : PublicKey β role :=
  ⟨Primitives.publicKey k.secret⟩

@[inline] def SecretKey.shared (k : SecretKey σ ours) (peer : PublicKey β theirs) :
    Option (SharedKey σ) :=
  SharedKey.mk <$> Primitives.shared k.secret peer.bytes

@[inline] def SignSecretKey.publicKey (k : SignSecretKey σ role) : SignPublicKey β role :=
  ⟨Primitives.signPublic k.secret⟩

@[inline] def SignSecretKey.sign (k : SignSecretKey σ role) (msg : β) : Signature β :=
  ⟨Primitives.sign k.secret msg⟩

@[inline] def SignSecretKey.boxKey (k : SignSecretKey σ role) : SecretKey σ role.toKeyRole :=
  ⟨Primitives.signBoxSecret (β := β) k.secret⟩

@[inline] def SignPublicKey.verify (pk : SignPublicKey β role) (msg : β) (sig : Signature β) : Bool :=
  Primitives.verify pk.bytes msg sig.bytes

@[inline] def SignPublicKey.boxKey (pk : SignPublicKey β role) :
    Option (PublicKey β role.toKeyRole) :=
  PublicKey.mk <$> Primitives.signBoxPublic pk.bytes

@[inline] def sha256 (data : β) : Hash32 β := ⟨Primitives.sha256 data⟩
@[inline] def sha512 (data : β) : Hash64 β := ⟨Primitives.sha512 data⟩
@[inline] def blake2b (data : β) : Hash64 β := ⟨Primitives.blake2b data⟩
@[inline] def xorChecksum (data : β) : UInt16 := Primitives.xorChecksum data

@[inline] def Hash32.checksum (h : Hash32 β) : UInt16 :=
  Primitives.xorChecksum h.bytes.data

@[inline] def Nonce.add (n : Nonce β) (k : Nat) : Nonce β :=
  ⟨Primitives.nonceAdd n.bytes k⟩

@[inline] def Nonce.tail (n : Nonce β) : UInt16 :=
  Primitives.nonceTail n.bytes

@[inline] def compareDistance (base a b : Fixed β 32) : Ordering :=
  Primitives.xorDistance base a b

@[inline] def PublicKey.compareDistance (base : PublicKey β r) (a b : PublicKey β s) : Ordering :=
  Primitives.xorDistance base.bytes a.bytes b.bytes

@[inline] def SignPublicKey.compareDistance (base : SignPublicKey β r)
    (a b : PublicKey β s) : Ordering :=
  Primitives.xorDistance base.bytes a.bytes b.bytes

@[inline] def PublicKey.bucketIndex? (base key : PublicKey β .node) : Option Nat :=
  Primitives.sharedPrefixBits base.bytes key.bytes

@[inline] def PublicKey.firstByte (k : PublicKey β role) : UInt8 :=
  Primitives.keyByte k.bytes ⟨0, by decide⟩

@[inline] def PublicKey.fingerprint (k : PublicKey β role) : UInt32 :=
  Primitives.fingerprint k.bytes

/-- First 8 bytes of a public key as a big-endian `UInt64` (conference ring). -/
def PublicKey.prefix64 (k : PublicKey β role) : UInt64 :=
  go 0 0
where
  go (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < 8 then
      let b := Primitives.keyByte k.bytes ⟨i, by omega⟩
      go (i + 1) (acc <<< 8 ||| b.toUInt64)
    else acc
  termination_by 8 - i

/-- Ring distance from `b` to `a` modulo 2^64 (used by conferences). -/
@[inline] def PublicKey.ringDistance (a b : PublicKey β .identity) : UInt64 :=
  a.prefix64 - b.prefix64

@[inline] def Entropy.secretKey (e : Entropy β σ) : SecretKey σ role × Entropy β σ :=
  (⟨Primitives.drawSecret (β := β) e.seed e.index⟩, { e with index := e.index + 1 })

@[inline] def Entropy.sharedKey (e : Entropy β σ) : SharedKey σ × Entropy β σ :=
  (⟨Primitives.drawSecret (β := β) e.seed e.index⟩, { e with index := e.index + 1 })

@[inline] def Entropy.signSecretKey (e : Entropy β σ) : SignSecretKey σ role × Entropy β σ :=
  (⟨Primitives.drawSecret (β := β) e.seed e.index⟩, { e with index := e.index + 1 })

@[inline] def Entropy.authKey (e : Entropy β σ) : AuthKey σ × Entropy β σ :=
  (⟨Primitives.drawSecret (β := β) e.seed e.index⟩, { e with index := e.index + 1 })

@[inline] def Entropy.nonce (e : Entropy β σ) : Nonce β × Entropy β σ :=
  (⟨Primitives.randomNonce e.seed e.index⟩, { e with index := e.index + 1 })

@[inline] def Entropy.bytes (n : Nat) (e : Entropy β σ) : Bytes n × Entropy β σ :=
  (Primitives.drawBytes (β := β) e.seed e.index n, { e with index := e.index + 1 })

@[inline] def Entropy.u64 (e : Entropy β σ) : UInt64 × Entropy β σ :=
  (Primitives.drawU64 (β := β) e.seed e.index, { e with index := e.index + 1 })

@[inline] def Entropy.below (n : Nat) (e : Entropy β σ) : Nat × Entropy β σ :=
  let (r, e) := e.u64
  (if n = 0 then 0 else r.toNat % n, e)

end CryptoHelpers

end Tox.Crypto
