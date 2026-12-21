import Tox.Base.Time
import Tox.Crypto.Key

/-!
Authenticated encryption, counter-nonce channels, shared-nonce onion helpers,
and timed authentication tags.

Callers never pick a nonce when sealing. Every sealing function either draws a
fresh nonce from `Entropy` or advances a `CounterSender` before returning the
ciphertext. The two wire constructions that reuse one random nonce across
distinct keys (onion hops and onion data) each live in one function here.
-/

namespace Tox.Crypto

/-- An encrypted and authenticated payload expected to decode as `α`. -/
structure Sealed (β : Type) (α : Type) where
  cipher : β
  deriving DecidableEq

instance [WireBytes β] : Repr (Sealed β α) :=
  ⟨fun s _ => WireBytes.showHex s.cipher⟩

/-- A sealed value extending to the end of the current packet window. -/
instance [WireBytes β] : Wire β (Sealed β α) .toEnd :=
  ⟨Codec.rest.map .mk (·.cipher)⟩

/-- A sealed value of exact ciphertext length `cipherLen` (including MAC). -/
def Sealed.fixedCodec [WireBytes β] (cipherLen : Nat) : Codec β .bounded (Sealed β α) :=
  (Codec.fixed cipherLen).filterMap
    (fun f => some ⟨f.data⟩)
    (fun s => (Fixed.of? s.cipher).getD (Fixed.zero cipherLen))

/-- A freshly drawn base nonce waiting to be bound to a `SharedKey` once a
handshake finishes. -/
structure NonceSeed (β : Type) [WireBytes β] where
  private mk ::
  base : Nonce β
  deriving DecidableEq, Repr

/-- Outgoing counter-nonce channel. Sealing always advances `next` by 1. -/
structure CounterSender (β σ : Type) [WireBytes β] where
  private mk ::
  private key : SharedKey σ
  next : Nonce β

/-- Incoming strictly sequential counter-nonce channel (used for TCP relays). -/
structure CounterReceiver (β σ : Type) [WireBytes β] where
  private mk ::
  private key : SharedKey σ
  next : Nonce β

/-- Incoming windowed counter-nonce channel (used for UDP/relayed `0x1b`). -/
structure WindowedReceiver (β σ : Type) [WireBytes β] where
  private mk ::
  private key : SharedKey σ
  base : Nonce β

/-- Step size (floor of 65536 / 3) for advancing the `0x1b` receive nonce. -/
def nonceWindowStep : UInt16 := 21845

section Ops

variable {β σ : Type} [WireBytes β] [Primitives β σ]

@[inline] def SharedKey.openRaw (k : SharedKey σ) (nonce : Nonce β) (cipher : β) : Option β :=
  Primitives.open k.secret nonce.bytes cipher

@[inline] def SharedKey.openWire [Wire β α s] (k : SharedKey σ) (nonce : Nonce β)
    (cipher : β) : Option α :=
  k.openRaw nonce cipher >>= Wire.decode

@[inline] def Sealed.open [Wire β α s] (k : SharedKey σ) (nonce : Nonce β)
    (box : Sealed β α) : Option α :=
  k.openWire nonce box.cipher

/-- Draw a fresh nonce and seal raw bytes. -/
@[inline] def SharedKey.sealFreshRaw (k : SharedKey σ) (plain : β) (e : Entropy β σ) :
    Nonce β × β × Entropy β σ :=
  let (nonce, e) := e.nonce
  (nonce, Primitives.seal k.secret nonce.bytes plain, e)

/-- Draw a fresh nonce and seal a `Wire` value. -/
@[inline] def SharedKey.sealFresh [Wire β α s] (k : SharedKey σ) (value : α) (e : Entropy β σ) :
    Nonce β × Sealed β α × Entropy β σ :=
  let (nonce, cipher, e) := k.sealFreshRaw (Wire.encode value) e
  (nonce, ⟨cipher⟩, e)

/-- Build a 24-byte nonce from 16 random bytes and an 8-byte tag under `k`. -/
def AuthKey.tagNonce (k : AuthKey σ) (prefix16 : Fixed β 16) : Nonce β :=
  let tag := WireBytes.slice (Primitives.mac k.secret prefix16.data).data 0 8
  let combined := WireBytes.append prefix16.data tag
  ⟨(Fixed.of? combined).getD (Fixed.zero 24)⟩

/-- True when the last 8 bytes of `nonce` match the tag of its first 16 bytes under `k`. -/
def AuthKey.isTaggedNonce (k : AuthKey σ) (nonce : Nonce β) : Bool :=
  let prefix16 := WireBytes.slice nonce.bytes.data 0 16
  let tag := WireBytes.slice nonce.bytes.data 16 24
  tag == WireBytes.slice (Primitives.mac k.secret prefix16).data 0 8

/-- Draw 16 random bytes, tag them under `tagKey` to form a 24-byte nonce, and seal raw bytes. -/
def SharedKey.sealTaggedRaw (k : SharedKey σ) (tagKey : AuthKey σ) (plain : β)
    (e : Entropy β σ) : Nonce β × β × Entropy β σ :=
  let (r, e) := e.bytes 16
  let nonce := tagKey.tagNonce (Fixed.ofLit r)
  (nonce, Primitives.seal k.secret nonce.bytes plain, e)

/-- Open raw bytes and reject nonces tagged under `tagKey` (reflected own packets). -/
def SharedKey.openUntaggedRaw (k : SharedKey σ) (tagKey : AuthKey σ) (nonce : Nonce β)
    (cipher : β) : Option β := do
  let plain ← k.openRaw nonce cipher
  guard (!tagKey.isTaggedNonce nonce)
  some plain

/-- Draw a fresh base nonce for a future counter-nonce channel. -/
@[inline] def Entropy.nonceSeed (e : Entropy β σ) : NonceSeed β × Entropy β σ :=
  let (n, e) := e.nonce
  (⟨n⟩, e)

/-- Bind a `NonceSeed` to a derived `SharedKey` to start sending. -/
@[inline] def CounterSender.start (key : SharedKey σ) (seed : NonceSeed β) : CounterSender β σ :=
  ⟨key, seed.base⟩

/-- Switch the key of a counter-nonce sender while keeping the outgoing nonce counter.
Switching back to an earlier key therefore never reuses a nonce. -/
@[inline] def CounterSender.rekey (c : CounterSender β σ) (key : SharedKey σ) :
    CounterSender β σ :=
  ⟨key, c.next⟩

/-- Seal raw bytes with the next nonce and advance the counter. -/
@[inline] def CounterSender.sealRaw (c : CounterSender β σ) (plain : β) :
    Nonce β × β × CounterSender β σ :=
  let nonce := c.next
  let cipher := Primitives.seal c.key.secret nonce.bytes plain
  (nonce, cipher, ⟨c.key, nonce.add 1⟩)

/-- Seal a `Wire` value with the next nonce and advance the counter. -/
@[inline] def CounterSender.sealWire [Wire β α s] (c : CounterSender β σ) (value : α) :
    Nonce β × Sealed β α × CounterSender β σ :=
  let (nonce, cipher, c') := c.sealRaw (Wire.encode value)
  (nonce, ⟨cipher⟩, c')

@[inline] def CounterReceiver.start (key : SharedKey σ) (base : Nonce β) : CounterReceiver β σ :=
  ⟨key, base⟩

@[inline] def CounterReceiver.openRaw (c : CounterReceiver β σ) (cipher : β) :
    Option (β × CounterReceiver β σ) :=
  (c.key.openRaw c.next cipher).map fun plain => (plain, ⟨c.key, c.next.add 1⟩)

@[inline] def CounterReceiver.openWire [Wire β α s] (c : CounterReceiver β σ) (cipher : β) :
    Option (α × CounterReceiver β σ) := do
  let (plain, c') ← c.openRaw cipher
  let value ← Wire.decode plain
  some (value, c')

/-- Reconstruct a full nonce from the receiver base nonce and a 2-byte tail. -/
@[inline] def reconstructNonce (base : Nonce β) (tail : UInt16) : Nonce β × UInt16 :=
  let diff : UInt16 := tail - base.tail
  (base.add diff.toNat, diff)

@[inline] def WindowedReceiver.start (key : SharedKey σ) (base : Nonce β) : WindowedReceiver β σ :=
  ⟨key, base⟩

/-- Decrypt a `0x1b` ciphertext using its 2-byte nonce tail. Advances the window
base by `nonceWindowStep` when `diff > 2 * nonceWindowStep`. -/
def WindowedReceiver.openRaw (c : WindowedReceiver β σ) (tail : UInt16) (cipher : β) :
    Option (β × WindowedReceiver β σ) := do
  let (nonce, diff) := reconstructNonce c.base tail
  let plain ← c.key.openRaw nonce cipher
  let base' := if diff > nonceWindowStep * 2 then c.base.add nonceWindowStep.toNat else c.base
  some (plain, ⟨c.key, base'⟩)

def WindowedReceiver.openWire [Wire β α s] (c : WindowedReceiver β σ) (tail : UInt16)
    (cipher : β) : Option (α × WindowedReceiver β σ) := do
  let (plain, c') ← c.openRaw tail cipher
  let value ← Wire.decode plain
  some (value, c')

/-- Seal a 2-hop TCP onion packet using one freshly random nonce across hops 3
and 2, as required by the wire format. -/
def sealOnion2 (k2 k3 : SharedKey σ) (step3 : β) (wrap2 : β → β) (e : Entropy β σ) :
    Nonce β × β × Entropy β σ :=
  let (nonce, e) := e.nonce
  let c3 := Primitives.seal k3.secret nonce.bytes step3
  let c2 := Primitives.seal k2.secret nonce.bytes (wrap2 c3)
  (nonce, c2, e)

/-- Seal a 3-hop UDP onion packet using one freshly random nonce across hops 3,
2, and 1, as required by the wire format. -/
def sealOnion3 (k1 k2 k3 : SharedKey σ) (step3 : β) (wrap2 wrap1 : β → β) (e : Entropy β σ) :
    Nonce β × β × Entropy β σ :=
  let (nonce, c2, e) := sealOnion2 k2 k3 step3 wrap2 e
  let c1 := Primitives.seal k1.secret nonce.bytes (wrap1 c2)
  (nonce, c1, e)

/-- Seal an onion data request using one freshly random nonce for the inner box
(under `innerKey`) and each outer box (under a fresh ephemeral key paired with
each target `dataKey`), as required by the wire format. -/
def sealOnionData (innerKey : SharedKey σ) (innerPlain : β) (wrapOuter : β → β)
    (targets : Array (PublicKey β .data)) (e : Entropy β σ) :
    Nonce β × Array (Option (PublicKey β .onion × β)) × Entropy β σ :=
  let (nonce, e) := e.nonce
  let innerCipher := Primitives.seal innerKey.secret nonce.bytes innerPlain
  let outerPlain := wrapOuter innerCipher
  let (boxes, e) := targets.foldl (init := (#[], e)) fun (acc, e) dataKey =>
    let (eph, e) := e.secretKey (role := .onion)
    match eph.shared dataKey with
    | none => (acc.push none, e)
    | some outerKey =>
      let outerCipher := Primitives.seal outerKey.secret nonce.bytes outerPlain
      (acc.push (some (eph.publicKey, outerCipher)), e)
  (nonce, boxes, e)

@[inline] def AuthKey.sign (k : AuthKey σ) (data : β) : Tag32 β :=
  ⟨Primitives.mac k.secret data⟩

@[inline] def AuthKey.verify (k : AuthKey σ) (tag : Tag32 β) (data : β) : Bool :=
  Primitives.macVerify k.secret tag.bytes data

private def periodBytes (lifetime : Duration) (now : Time) (previous : Bool) : β :=
  let n := now.us / lifetime.us - (if previous then 1 else 0)
  (Codec.u64le (β := β)).encode n.toUInt64

/-- Produce a tag for `data` valid for one to two `lifetime` periods. -/
def AuthKey.signTimed (k : AuthKey σ) (lifetime : Duration) (now : Time) (data : β) : Tag32 β :=
  k.sign (periodBytes lifetime now false ++ data)

/-- Verify a tag created by `signTimed` in the current or previous period. -/
def AuthKey.verifyTimed (k : AuthKey σ) (lifetime : Duration) (now : Time)
    (tag : Tag32 β) (data : β) : Bool :=
  k.verify tag (periodBytes lifetime now false ++ data)
    || (lifetime.us ≤ now.us && k.verify tag (periodBytes lifetime now true ++ data))

end Ops

end Tox.Crypto
