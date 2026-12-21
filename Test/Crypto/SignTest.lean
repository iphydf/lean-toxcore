import Test.Check
import Tox.Crypto.Box
import Tox.Crypto.Sodium

/-! Unit tests for Ed25519 signing, Curve25519 conversion, SHA-256, and SHA-512. -/

open Tox Tox.Crypto Test
open scoped Tox.Crypto.Sodium

def bytes (s : String) : Bytes n :=
  (Bytes.ofHex? s).getD default

def fixed (s : String) : Fixed ByteArray n :=
  Fixed.ofConcrete (bytes s)

-- RFC 8032 section 7.1, test 1.
def testSeed : Bytes 32 :=
  bytes "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"

def secret : SignSecretKey Sodium.Secret .member :=
  ⟨Sodium.Secret.ofBytes testSeed⟩

def publicKey : SignPublicKey ByteArray .member :=
  ⟨fixed "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"⟩

def signature : Signature ByteArray :=
  ⟨fixed ("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
    ++ "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b")⟩

def testEntropy : Entropy ByteArray Sodium.Secret :=
  Sodium.entropyOfSeed ⟨⟨Array.replicate 32 7⟩, by simp [ByteArray.size]⟩

def hello : ByteArray := "hello".toUTF8

def main : IO UInt32 :=
  let (other, e) := testEntropy.signSecretKey (role := .member)
  let (groupKey, e) := e.signSecretKey (role := .group)
  let otherPub : SignPublicKey ByteArray .member := other.publicKey
  let groupPub : SignPublicKey ByteArray .group := groupKey.publicKey
  let secretBox := secret.boxKey (β := ByteArray)
  let otherBox := other.boxKey (β := ByteArray)
  let groupBox := groupKey.boxKey (β := ByteArray)
  let signed := other.sign hello
  let changed : Signature ByteArray :=
    ⟨(Fixed.of? (signed.bytes.data.set! 3 (signed.bytes.data.get! 3 ^^^ 1))).getD default⟩
  -- Seal and open a box using the encryption keys derived from two signing keys.
  let boxed : Option UInt32 := do
    let firstShared ← secretBox.shared (← otherPub.boxKey)
    let secondShared ← otherBox.shared (← publicKey.boxKey)
    let (nonce, box, _) := firstShared.sealFresh (42 : UInt32) e
    box.open secondShared nonce
  run
    [ equal "public key of the test secret" secret.publicKey publicKey
    , equal "signature of the empty message" (secret.sign .empty) signature
    , holds "it verifies" (publicKey.verify .empty signature)
    , holds "not for another message" (!publicKey.verify hello signature)
    , holds "not under another key" (!otherPub.verify .empty signature)
    , holds "fresh signature verifies" (otherPub.verify hello signed)
    , holds "changed signature fails" (!otherPub.verify hello changed)
    , equal "the seed comes back" (Sodium.Secret.toBytes secret.secret) testSeed
    , equal "member box key matches public conversion"
        (some (secretBox.publicKey : PublicKey ByteArray .member)) publicKey.boxKey
    , equal "group box key matches public conversion"
        (some (groupBox.publicKey : PublicKey ByteArray .group)) groupPub.boxKey
    , equal "two signing keys share a box" boxed (some 42)
    , equal "sha256 of empty" (sha256 ByteArray.empty)
        ⟨fixed "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"⟩
    , equal "sha256 of abc" (sha256 "abc".toUTF8)
        ⟨fixed "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"⟩
    , equal "sha512 of empty" (sha512 ByteArray.empty)
        ⟨fixed ("cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce"
          ++ "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e")⟩
    , equal "sha512 of abc" (sha512 "abc".toUTF8)
        ⟨fixed ("ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
          ++ "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f")⟩ ]
