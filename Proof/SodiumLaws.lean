import Proof.Laws
import Tox.Crypto.Sodium

/-!
Functional correctness axioms for the opaque libsodium primitives.

This is the single file in the repository that introduces axioms. The engine,
`Proof/Codec.lean`, `Proof/Symbolic.lean`, and `Proof/Handshake.lean` never
import it. Only the eleven opaque C-backed laws are axiomatised; the pure Lean
nonce laws come from `Proof/Laws.lean`.
-/

namespace Proof.SodiumLaws

open Tox Tox.Crypto
open scoped Tox.Crypto.Sodium

axiom seal_size (k : Sodium.Secret) (n : Fixed ByteArray 24) (p : ByteArray) :
  WireBytes.size (Primitives.seal k n p) = WireBytes.size p + macSize

axiom open_seal (k : Sodium.Secret) (n : Fixed ByteArray 24) (p : ByteArray) :
  Primitives.open k n (Primitives.seal k n p) = some p

axiom aeadSeal_size (k : Sodium.Secret) (ad p : ByteArray) :
  WireBytes.size (Primitives.aeadSeal k ad p) = WireBytes.size p + macSize

axiom aeadOpen_seal (k : Sodium.Secret) (ad p : ByteArray) :
  Primitives.aeadOpen k ad (Primitives.aeadSeal k ad p) = some p

axiom xchachaSeal_size (k : Sodium.Secret) (n : Fixed ByteArray 24) (p : ByteArray) :
  WireBytes.size (Primitives.xchachaSeal k n p) = WireBytes.size p + macSize

axiom xchachaOpen_seal (k : Sodium.Secret) (n : Fixed ByteArray 24) (p : ByteArray) :
  Primitives.xchachaOpen k n (Primitives.xchachaSeal k n p) = some p

axiom shared_comm (a b : Sodium.Secret) :
  Primitives.shared a (Primitives.publicKey (β := ByteArray) b) =
    Primitives.shared b (Primitives.publicKey (β := ByteArray) a)

axiom x25519_comm (a b : Sodium.Secret) :
  Primitives.x25519 a (Primitives.publicKey (β := ByteArray) b) =
    Primitives.x25519 b (Primitives.publicKey (β := ByteArray) a)

axiom verify_sign (k : Sodium.Secret) (m : ByteArray) :
  Primitives.verify (Primitives.signPublic k) m (Primitives.sign k m) = true

axiom signBoxPublic_signPublic (k : Sodium.Secret) :
  Primitives.signBoxPublic (Primitives.signPublic (β := ByteArray) k) =
    some (Primitives.publicKey (Primitives.signBoxSecret (β := ByteArray) k))

axiom macVerify_mac (k : Sodium.Secret) (m : ByteArray) :
  Primitives.macVerify k (Primitives.mac k m) m = true

instance : LawfulPrimitives ByteArray Sodium.Secret where
  seal_size := seal_size
  open_seal := open_seal
  aeadSeal_size := aeadSeal_size
  aeadOpen_seal := aeadOpen_seal
  xchachaSeal_size := xchachaSeal_size
  xchachaOpen_seal := xchachaOpen_seal
  shared_comm := shared_comm
  x25519_comm := x25519_comm
  verify_sign := verify_sign
  signBoxPublic_signPublic := signBoxPublic_signPublic
  macVerify_mac := macVerify_mac
  nonceAdd_zero := byteArrayNonceAdd_zero
  nonceAdd_add := byteArrayNonceAdd_add
  nonceTail_add := byteArrayNonceTail_add
  nonceAdd_inj := byteArrayNonceAdd_inj

end Proof.SodiumLaws
