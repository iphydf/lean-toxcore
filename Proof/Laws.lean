import Tox.Crypto.KeyRing
import Tox.Crypto.Noise

/-!
Algebraic laws for `WireBytes` and `Primitives`, plus generic theorems derived
from them.

The engine never imports this module. `LawfulWireBytes ByteArray` and the
big-endian `BitOps.byteArrayNonceAdd` and `BitOps.byteArrayNonceTail` laws are
proved directly here.
-/

namespace Proof

open Tox Tox.Crypto

/-- Modulus for 24-byte big-endian nonces (2^192). -/
def nonceMod : Nat := 2 ^ 192

theorem nonceMod_pos : 0 < nonceMod := Nat.pow_pos (by decide : 0 < 2)

theorem pow256_24_eq_nonceMod : 256 ^ 24 = nonceMod := by
  change (2 ^ 8) ^ 24 = 2 ^ 192
  rw [← Nat.pow_mul]

theorem mod_nonceMod_mod_65536 (x : Nat) : (x % nonceMod) % 65536 = x % 65536 := by
  have hdvd : 65536 ∣ nonceMod := by
    refine ⟨2 ^ 176, ?_⟩
    change 2 ^ 192 = 2 ^ 16 * 2 ^ 176
    rw [← Nat.pow_add]
  exact Nat.mod_mod_of_dvd x hdvd

theorem uint16_ofNat_mod_nonceMod (x : Nat) :
    UInt16.ofNat (x % nonceMod) = UInt16.ofNat x := by
  apply UInt16.toNat_inj.mp
  simp only [UInt16.toNat_ofNat']
  exact mod_nonceMod_mod_65536 x

theorem uint16_ofNat_add (x y : Nat) :
    UInt16.ofNat (x + y) = UInt16.ofNat x + UInt16.ofNat y := by
  apply UInt16.toNat_inj.mp
  simp [UInt16.toNat_ofNat', UInt16.toNat_add]

theorem add_mod_cancel_left {m v j k : Nat} (hj : j < m) (hk : k < m)
    (h : (v + j) % m = (v + k) % m) : j = k := by
  have hv : v % m < m := Nat.mod_lt v (by omega)
  have h1 : (v % m + j) % m = (v % m + k) % m := by
    rwa [Nat.mod_add_mod, Nat.mod_add_mod]
  by_cases hlj : v % m + j < m <;> by_cases hlk : v % m + k < m
  · rw [Nat.mod_eq_of_lt hlj, Nat.mod_eq_of_lt hlk] at h1; omega
  · have hk' : (v % m + k) % m = v % m + k - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hlj, hk'] at h1; omega
  · have hj' : (v % m + j) % m = v % m + j - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hj', Nat.mod_eq_of_lt hlk] at h1; omega
  · have hj' : (v % m + j) % m = v % m + j - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hk' : (v % m + k) % m = v % m + k - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hj', hk'] at h1; omega

/-- Algebraic laws for `WireBytes`. -/
class LawfulWireBytes (β : Type) [WireBytes β] extends LawfulBEq β where
  emptyWithCapacity_eq (n : Nat) :
    WireBytes.emptyWithCapacity (β := β) n = WireBytes.empty
  size_empty : WireBytes.size (WireBytes.empty (β := β)) = 0
  size_push (a : β) (b : UInt8) :
    WireBytes.size (WireBytes.push a b) = WireBytes.size a + 1
  size_append (a b : β) :
    WireBytes.size (WireBytes.append a b) = WireBytes.size a + WireBytes.size b
  size_slice (a : β) (lo hi : Nat) :
    WireBytes.size (WireBytes.slice a lo hi) = min hi (WireBytes.size a) - lo
  append_empty (a : β) : WireBytes.append a WireBytes.empty = a
  empty_append (a : β) : WireBytes.append WireBytes.empty a = a
  append_assoc (a b c : β) :
    WireBytes.append (WireBytes.append a b) c = WireBytes.append a (WireBytes.append b c)
  push_eq_append (a : β) (b : UInt8) :
    WireBytes.push a b = WireBytes.append a (WireBytes.ofBytes (ByteArray.empty.push b))
  ofBytes_append (a b : ByteArray) :
    WireBytes.ofBytes (β := β) (a ++ b) =
      WireBytes.append (WireBytes.ofBytes a) (WireBytes.ofBytes b)
  toBytes?_ofBytes (b : ByteArray) :
    WireBytes.toBytes? (WireBytes.ofBytes (β := β) b) = some b
  slice_full (a : β) : WireBytes.slice a 0 (WireBytes.size a) = a
  slice_append_slice (a : β) {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    WireBytes.append (WireBytes.slice a lo mid) (WireBytes.slice a mid hi) =
      WireBytes.slice a lo hi
  slice_append_left (a b : β) {lo hi : Nat} (h : hi ≤ WireBytes.size a) :
    WireBytes.slice (WireBytes.append a b) lo hi = WireBytes.slice a lo hi
  slice_append_right (a b : β) {lo hi : Nat} (h : WireBytes.size a ≤ lo) :
    WireBytes.slice (WireBytes.append a b) lo hi =
      WireBytes.slice b (lo - WireBytes.size a) (hi - WireBytes.size a)
  byteAt?_ofBytes (b : ByteArray) (i : Nat) :
    WireBytes.byteAt? (WireBytes.ofBytes (β := β) b) i = b[i]?
  byteAt?_append (a b : β) (i : Nat) :
    WireBytes.byteAt? (WireBytes.append a b) i =
      if i < WireBytes.size a then WireBytes.byteAt? a i
      else WireBytes.byteAt? b (i - WireBytes.size a)

theorem size_ofBytes {β : Type} [WireBytes β] (b : ByteArray) :
    WireBytes.size (WireBytes.ofBytes (β := β) b) = b.size :=
  (WireBytes.ofBytesSized b).2

theorem zeros_eq {β : Type} [WireBytes β] (n : Nat) :
    (WireBytes.zeros (β := β) n).1 = WireBytes.ofBytes ⟨Array.replicate n 0⟩ := rfl

/-- Functional correctness laws for `Primitives`. Security properties are
proved separately over the symbolic instance. -/
class LawfulPrimitives (β : Type) (σ : outParam Type) [WireBytes β] [Primitives β σ] : Prop where
  seal_size (k : σ) (n : Fixed β 24) (p : β) :
    WireBytes.size (Primitives.seal k n p) = WireBytes.size p + macSize
  open_seal (k : σ) (n : Fixed β 24) (p : β) :
    Primitives.open k n (Primitives.seal k n p) = some p
  aeadSeal_size (k : σ) (ad p : β) :
    WireBytes.size (Primitives.aeadSeal k ad p) = WireBytes.size p + macSize
  aeadOpen_seal (k : σ) (ad p : β) :
    Primitives.aeadOpen k ad (Primitives.aeadSeal k ad p) = some p
  xchachaSeal_size (k : σ) (n : Fixed β 24) (p : β) :
    WireBytes.size (Primitives.xchachaSeal k n p) = WireBytes.size p + macSize
  xchachaOpen_seal (k : σ) (n : Fixed β 24) (p : β) :
    Primitives.xchachaOpen k n (Primitives.xchachaSeal k n p) = some p
  shared_comm (a b : σ) :
    Primitives.shared a (Primitives.publicKey (β := β) b) =
      Primitives.shared b (Primitives.publicKey (β := β) a)
  x25519_comm (a b : σ) :
    Primitives.x25519 a (Primitives.publicKey (β := β) b) =
      Primitives.x25519 b (Primitives.publicKey (β := β) a)
  verify_sign (k : σ) (m : β) :
    Primitives.verify (Primitives.signPublic k) m (Primitives.sign k m) = true
  signBoxPublic_signPublic (k : σ) :
    Primitives.signBoxPublic (Primitives.signPublic (β := β) k) =
      some (Primitives.publicKey (Primitives.signBoxSecret (β := β) k))
  macVerify_mac (k : σ) (m : β) :
    Primitives.macVerify k (Primitives.mac k m) m = true
  nonceAdd_zero (n : Fixed β 24) :
    Primitives.nonceAdd n 0 = n
  nonceAdd_add (n : Fixed β 24) (j k : Nat) :
    Primitives.nonceAdd (Primitives.nonceAdd n j) k = Primitives.nonceAdd n (j + k)
  nonceTail_add (n : Fixed β 24) (k : Nat) :
    Primitives.nonceTail (Primitives.nonceAdd n k) = Primitives.nonceTail n + UInt16.ofNat k
  nonceAdd_inj (n : Fixed β 24) {j k : Nat} (hj : j < nonceMod) (hk : k < nonceMod) :
    Primitives.nonceAdd n j = Primitives.nonceAdd n k → j = k

/-! ### Generic wire-byte and nonce theorems -/

/-- Cutting any buffer at `mid` and appending both halves recovers it. -/
theorem slice_cut_rejoin {β : Type} [WireBytes β] [LawfulWireBytes β]
    (a : β) (mid : Nat) (h : mid ≤ WireBytes.size a) :
    WireBytes.append (WireBytes.slice a 0 mid) (WireBytes.slice a mid (WireBytes.size a)) = a := by
  rw [LawfulWireBytes.slice_append_slice a (Nat.zero_le mid) h, LawfulWireBytes.slice_full]

section NonceTheorems

variable {β σ : Type} [WireBytes β] [Primitives β σ] [LawfulPrimitives β σ]

theorem nonce_add_zero (n : Nonce β) : n.add 0 = n := by
  cases n; simp [Nonce.add, LawfulPrimitives.nonceAdd_zero]

theorem nonce_add_add (n : Nonce β) (j k : Nat) : (n.add j).add k = n.add (j + k) := by
  cases n; simp [Nonce.add, LawfulPrimitives.nonceAdd_add]

theorem nonce_add_inj (n : Nonce β) {j k : Nat} (hj : j < nonceMod) (hk : k < nonceMod)
    (h : n.add j = n.add k) : j = k :=
  LawfulPrimitives.nonceAdd_inj n.bytes hj hk (congrArg Nonce.bytes h)

/-- Distinct offsets strictly below 2^192 produce distinct nonces. -/
theorem nonce_add_ne_of_lt (base : Nonce β) {k1 k2 : Nat}
    (hlt : k1 < k2) (hbound : k2 < nonceMod) : base.add k1 ≠ base.add k2 := by
  intro h
  have := nonce_add_inj base (Nat.lt_trans hlt hbound) hbound h
  omega

omit [LawfulPrimitives β σ] in
/-- Wire-byte expansion of `AuthKey.tagNonce`. -/
theorem authKey_tagNonce_data [LawfulWireBytes β] (k : AuthKey σ) (p : Fixed β 16) :
    (k.tagNonce p).bytes.data =
      WireBytes.append p.data (WireBytes.slice (Primitives.mac k.secret p.data).data 0 8) := by
  unfold AuthKey.tagNonce Fixed.of?
  have htag : WireBytes.size (WireBytes.slice (Primitives.mac k.secret p.data).data 0 8) = 8 := by
    rw [LawfulWireBytes.size_slice, (Primitives.mac k.secret p.data).size_eq]; rfl
  have h24 : WireBytes.size
      (WireBytes.append p.data (WireBytes.slice (Primitives.mac k.secret p.data).data 0 8)) = 24 := by
    rw [LawfulWireBytes.size_append, p.size_eq, htag]
  simp [h24]

omit [LawfulPrimitives β σ] in
/-- Every nonce built by `AuthKey.tagNonce` is recognised by `AuthKey.isTaggedNonce`. -/
theorem authKey_isTaggedNonce_tagNonce [LawfulWireBytes β] (k : AuthKey σ) (p : Fixed β 16) :
    k.isTaggedNonce (k.tagNonce p) = true := by
  unfold AuthKey.isTaggedNonce
  rw [authKey_tagNonce_data]
  let tag := WireBytes.slice (Primitives.mac k.secret p.data).data 0 8
  have hp : WireBytes.size p.data = 16 := p.size_eq
  have htag : WireBytes.size tag = 8 := by
    rw [LawfulWireBytes.size_slice, (Primitives.mac k.secret p.data).size_eq]; rfl
  change (WireBytes.slice (WireBytes.append p.data tag) 16 24 ==
    WireBytes.slice (Primitives.mac k.secret (WireBytes.slice (WireBytes.append p.data tag) 0 16)).data 0 8) = true
  rw [LawfulWireBytes.slice_append_right p.data tag (lo := 16) (hi := 24) (by omega),
    LawfulWireBytes.slice_append_left p.data tag (lo := 0) (hi := 16) (by omega),
    hp, show 16 - 16 = 0 by rfl, show 24 - 16 = 8 by rfl]
  have h1 : WireBytes.slice p.data 0 16 = p.data := by
    simpa [hp] using LawfulWireBytes.slice_full p.data
  have h2 : WireBytes.slice tag 0 8 = tag := by
    simpa [htag] using LawfulWireBytes.slice_full tag
  rw [h1, h2]
  exact beq_self_eq_true tag

omit [LawfulPrimitives β σ] in
/-- A packet sealed by `SharedKey.sealTaggedRaw` is rejected by `SharedKey.openUntaggedRaw`
under the same `tagKey`, even if reflected back under any shared key. -/
theorem openUntaggedRaw_sealTaggedRaw [LawfulWireBytes β]
    (k1 k2 : SharedKey σ) (tagKey : AuthKey σ) (plain : β) (e : Entropy β σ) :
    let (nonce, cipher, _) := k1.sealTaggedRaw tagKey plain e
    k2.openUntaggedRaw tagKey nonce cipher = none := by
  dsimp only [SharedKey.sealTaggedRaw, SharedKey.openUntaggedRaw]
  cases k2.openRaw (tagKey.tagNonce (Fixed.ofLit (e.bytes 16).1))
      (Primitives.seal k1.secret (tagKey.tagNonce (Fixed.ofLit (e.bytes 16).1)).bytes plain) with
  | none => rfl
  | some p => simp [authKey_isTaggedNonce_tagNonce, guard, Alternative.failure]

/-- Any packet whose nonce is not tagged under `tagKey` opens cleanly via `openUntaggedRaw`. -/
theorem openUntaggedRaw_of_not_tagged
    (k : SharedKey σ) (tagKey : AuthKey σ) (nonce : Nonce β) (plain : β)
    (h : tagKey.isTaggedNonce nonce = false) :
    k.openUntaggedRaw tagKey nonce (Primitives.seal k.secret nonce.bytes plain) = some plain := by
  simp [SharedKey.openUntaggedRaw, SharedKey.openRaw, LawfulPrimitives.open_seal, h, guard, pure]

/-- Reconstructing a nonce from `base + k` and the 2-byte tail of
`base + (k + diff)` recovers both the full nonce and `diff` for `diff < 65536`. -/
theorem reconstructNonce_add (base : Nonce β) (k diff : Nat) (hdiff : diff < 65536) :
    reconstructNonce (base.add k) (base.add (k + diff)).tail =
      (base.add (k + diff), UInt16.ofNat diff) := by
  unfold reconstructNonce Nonce.add Nonce.tail
  dsimp only
  have htail :
      Primitives.nonceTail (Primitives.nonceAdd base.bytes (k + diff)) -
        Primitives.nonceTail (Primitives.nonceAdd base.bytes k) = UInt16.ofNat diff := by
    rw [← LawfulPrimitives.nonceAdd_add base.bytes k diff, LawfulPrimitives.nonceTail_add]
    have hlt := (Primitives.nonceTail (Primitives.nonceAdd base.bytes k)).toNat_lt
    apply UInt16.toNat_inj.mp
    simp [UInt16.toNat_sub, UInt16.toNat_add]
    omega
  rw [htail, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hdiff, LawfulPrimitives.nonceAdd_add]

/-- `WindowedReceiver.openRaw` recovers a payload sealed at `base + (k + diff)`
for any `diff < 65536`, and advances the base when `diff > 2 * nonceWindowStep`. -/
theorem windowedReceiver_openRaw_seal (key : SharedKey σ) (base : Nonce β)
    (k diff : Nat) (hdiff : diff < 65536) (plain : β) :
    let sendNonce := base.add (k + diff)
    let cipher := Primitives.seal key.secret sendNonce.bytes plain
    let recv := WindowedReceiver.start key (base.add k)
    let base' :=
      if UInt16.ofNat diff > nonceWindowStep * 2 then
        (base.add k).add nonceWindowStep.toNat
      else base.add k
    recv.openRaw sendNonce.tail cipher = some (plain, WindowedReceiver.start key base') := by
  dsimp only
  simp only [WindowedReceiver.openRaw, WindowedReceiver.start,
    reconstructNonce_add base k diff hdiff, SharedKey.openRaw,
    LawfulPrimitives.open_seal, bind, Option.bind]

omit [Primitives β σ] [LawfulPrimitives β σ] in
/-- Rekeying a `CounterSender` keeps its outgoing nonce counter unchanged. -/
theorem counterSender_rekey_next (c : CounterSender β σ) (key : SharedKey σ) :
    (c.rekey key).next = c.next := rfl

omit [LawfulPrimitives β σ] in
/-- A single `CounterSender.sealRaw` step uses `c.next` and advances by 1. -/
theorem counterSender_sealRaw_step (c : CounterSender β σ) (plain : β) :
    (c.sealRaw plain).1 = c.next ∧ (c.sealRaw plain).2.2.next = c.next.add 1 :=
  ⟨rfl, rfl⟩

omit [LawfulPrimitives β σ] in
/-- `CounterSender.sealRaw` advances the outgoing nonce counter by 1. -/
theorem counterSender_sealRaw_next (c : CounterSender β σ) (plain : β) :
    (c.sealRaw plain).2.2.next = c.next.add 1 := rfl

omit [LawfulPrimitives β σ] in
/-- A single `CounterSender.sealWire` step uses `c.next` and advances by 1. -/
theorem counterSender_sealWire_step {α s} [Wire β α s] (c : CounterSender β σ) (value : α) :
    (c.sealWire value).1 = c.next ∧ (c.sealWire value).2.2.next = c.next.add 1 :=
  ⟨rfl, rfl⟩

omit [LawfulPrimitives β σ] in
/-- `CounterSender.sealWire` advances the outgoing nonce counter by 1. -/
theorem counterSender_sealWire_next {α s} [Wire β α s] (c : CounterSender β σ) (value : α) :
    (c.sealWire value).2.2.next = c.next.add 1 := rfl

theorem counterSender_sealRaw_next_of_add {c : CounterSender β σ} {base : Nonce β} {k : Nat}
    (hc : c.next = base.add k) (plain : β) :
    (c.sealRaw plain).2.2.next = base.add (k + 1) := by
  rw [counterSender_sealRaw_next, hc, nonce_add_add]

theorem counterSender_sealWire_next_of_add {α s} [Wire β α s] {c : CounterSender β σ}
    {base : Nonce β} {k : Nat} (hc : c.next = base.add k) (value : α) :
    (c.sealWire value).2.2.next = base.add (k + 1) := by
  rw [counterSender_sealWire_next, hc, nonce_add_add]

/-- Two `CounterSender` states at offsets `k1 < k2 < 2^192` from the same base
emit distinct nonces, regardless of their keys. -/
theorem counterSender_no_nonce_reuse {c1 c2 : CounterSender β σ} {base : Nonce β}
    {k1 k2 : Nat} (h1 : c1.next = base.add k1) (h2 : c2.next = base.add k2)
    (hlt : k1 < k2) (hbound : k2 < nonceMod) (p1 p2 : β) :
    (c1.sealRaw p1).1 ≠ (c2.sealRaw p2).1 := by
  rw [(counterSender_sealRaw_step c1 p1).1, (counterSender_sealRaw_step c2 p2).1, h1, h2]
  exact nonce_add_ne_of_lt base hlt hbound

/-- Nonces emitted when sealing a list of plaintexts in sequence. -/
def counterNonces (c : CounterSender β σ) : List β → List (Nonce β)
  | [] => []
  | p :: ps =>
    let (n, _, c') := c.sealRaw p
    n :: counterNonces c' ps

private theorem nonce_range_nodup (n : Nat) (base : Nonce β) (hn : n ≤ nonceMod) :
    ((List.range n).map (fun i => base.add i)).Nodup := by
  induction n generalizing base with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, List.nodup_cons]
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨i, hi, heq⟩
      rw [List.mem_range] at hi
      have := nonce_add_inj base (by omega) (by omega) heq
      omega
    · have hshift : (List.range n).map (fun i => base.add (i + 1)) =
          (List.range n).map (fun i => (base.add 1).add i) := by
        apply List.map_congr_left
        intro i _
        rw [nonce_add_add, Nat.add_comm 1 i]
      rw [hshift]
      exact ih (base.add 1) (by omega)

theorem counterNonces_eq (c : CounterSender β σ) (ps : List β) :
    counterNonces c ps = (List.range ps.length).map (fun i => c.next.add i) := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    simp only [counterNonces, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, Function.comp_def, nonce_add_zero]
    have hstep := counterSender_sealRaw_step c p
    rw [ih (c.sealRaw p).2.2, hstep.1, hstep.2]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [nonce_add_add, Nat.add_comm 1 i]

/-- A `CounterSender` never repeats a nonce across up to 2^192 messages. -/
theorem counterSender_nonces_nodup (c : CounterSender β σ) (ps : List β)
    (h : ps.length ≤ nonceMod) : (counterNonces c ps).Nodup := by
  rw [counterNonces_eq]
  exact nonce_range_nodup ps.length c.next h

/-- One step on a `CounterSender`: seal a payload or switch the active key. -/
inductive SenderOp (β σ : Type) where
  | seal (plain : β)
  | rekey (key : SharedKey σ)

/-- Number of seal steps in a `SenderOp` sequence. -/
def senderOpSealCount : List (SenderOp β σ) → Nat
  | [] => 0
  | .seal _ :: ops => senderOpSealCount ops + 1
  | .rekey _ :: ops => senderOpSealCount ops

/-- Nonces emitted across a sequence of seals interleaved with rekeys. -/
def senderOpNonces (c : CounterSender β σ) : List (SenderOp β σ) → List (Nonce β)
  | [] => []
  | .seal p :: ops =>
    let (n, _, c') := c.sealRaw p
    n :: senderOpNonces c' ops
  | .rekey k :: ops => senderOpNonces (c.rekey k) ops

theorem senderOpNonces_eq (c : CounterSender β σ) (ops : List (SenderOp β σ)) :
    senderOpNonces c ops = (List.range (senderOpSealCount ops)).map (fun i => c.next.add i) := by
  induction ops generalizing c with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | rekey k =>
      simp only [senderOpNonces, senderOpSealCount, ih (c.rekey k), counterSender_rekey_next]
    | «seal» p =>
      simp only [senderOpNonces, senderOpSealCount, List.range_succ_eq_map, List.map_cons,
        List.map_map, Function.comp_def, nonce_add_zero]
      have hstep := counterSender_sealRaw_step c p
      rw [ih (c.sealRaw p).2.2, hstep.1, hstep.2]
      congr 1
      apply List.map_congr_left
      intro i _
      rw [nonce_add_add, Nat.add_comm 1 i]

/-- A `CounterSender` never repeats a nonce across up to 2^192 seals, even when
rekeyed arbitrarily back to an earlier key. -/
theorem senderOpNonces_nodup (c : CounterSender β σ) (ops : List (SenderOp β σ))
    (h : senderOpSealCount ops ≤ nonceMod) : (senderOpNonces c ops).Nodup := by
  rw [senderOpNonces_eq]
  exact nonce_range_nodup (senderOpSealCount ops) c.next h

/-- A packet sealed by a fresh `CounterSender` opens in a matching
`WindowedReceiver`. -/
theorem counterSender_windowedReceiver_first (key : SharedKey σ) (seed : NonceSeed β)
    (plain : β) :
    let (n, cipher, _) := (CounterSender.start key seed).sealRaw plain
    (WindowedReceiver.start key seed.base).openRaw n.tail cipher =
      some (plain, WindowedReceiver.start key seed.base) := by
  have h := windowedReceiver_openRaw_seal key seed.base 0 0 (by decide) plain
  have hnot : ¬ (UInt16.ofNat 0 > nonceWindowStep * 2) := by decide
  simpa [CounterSender.start, CounterSender.sealRaw, nonce_add_zero, hnot] using h

omit [Primitives β σ] [LawfulPrimitives β σ] in
theorem noiseSender_start_next (key : Noise.CipherKey σ) :
    (NoiseSender.start (β := β) key).next = Nonce.zero := rfl

omit [Primitives β σ] [LawfulPrimitives β σ] in
theorem noiseReceiver_start_base (key : Noise.CipherKey σ) :
    (NoiseReceiver.start (β := β) key).base = Nonce.zero := rfl

/-- Open a Noise payload sealed at `base + (k + diff)` for any `diff < 65536`.
The receiver base moves forward by `nonceWindowStep` when `diff > 2 * nonceWindowStep`. -/
theorem noiseReceiver_openRaw_seal {recv : NoiseReceiver β σ} {key : Noise.CipherKey σ}
    (hkey : recv.HoldsKey key) (base : Nonce β) (k diff : Nat)
    (hbase : recv.base = base.add k) (hdiff : diff < 65536) (plain : β) :
    let sendNonce := base.add (k + diff)
    let cipher := Primitives.xchachaSeal key.secret sendNonce.bytes plain
    let base' :=
      if UInt16.ofNat diff > nonceWindowStep * 2 then
        (base.add k).add nonceWindowStep.toNat
      else base.add k
    ∃ recv', recv.openRaw sendNonce.tail cipher = some (plain, recv')
      ∧ recv'.HoldsKey key
      ∧ recv'.base = base' := by
  have h := NoiseReceiver.openRaw_of_holds hkey (base.add (k + diff)).tail
    (Primitives.xchachaSeal key.secret (base.add (k + diff)).bytes plain)
  simpa only [hbase, reconstructNonce_add base k diff hdiff,
    LawfulPrimitives.xchachaOpen_seal] using h

omit [LawfulPrimitives β σ] in
theorem noiseSender_sealRaw_step (c : NoiseSender β σ) (plain : β) :
    (c.sealRaw plain).1 = c.next ∧ (c.sealRaw plain).2.2.next = c.next.add 1 :=
  ⟨rfl, rfl⟩

omit [LawfulPrimitives β σ] in
theorem noiseSender_sealRaw_next (c : NoiseSender β σ) (plain : β) :
    (c.sealRaw plain).2.2.next = c.next.add 1 := rfl

omit [LawfulPrimitives β σ] in
theorem noiseSender_sealWire_step {α s} [Wire β α s] (c : NoiseSender β σ) (value : α) :
    (c.sealWire value).1 = c.next ∧ (c.sealWire value).2.2.next = c.next.add 1 :=
  ⟨rfl, rfl⟩

omit [LawfulPrimitives β σ] in
theorem noiseSender_sealWire_next {α s} [Wire β α s] (c : NoiseSender β σ) (value : α) :
    (c.sealWire value).2.2.next = c.next.add 1 := rfl

theorem noiseSender_sealRaw_next_of_add {c : NoiseSender β σ} {base : Nonce β} {k : Nat}
    (hc : c.next = base.add k) (plain : β) :
    (c.sealRaw plain).2.2.next = base.add (k + 1) := by
  rw [noiseSender_sealRaw_next, hc, nonce_add_add]

theorem noiseSender_sealWire_next_of_add {α s} [Wire β α s] {c : NoiseSender β σ}
    {base : Nonce β} {k : Nat} (hc : c.next = base.add k) (value : α) :
    (c.sealWire value).2.2.next = base.add (k + 1) := by
  rw [noiseSender_sealWire_next, hc, nonce_add_add]

/-- Two `NoiseSender` states with offsets `k1 < k2 < 2^192` from one base emit
distinct nonces. -/
theorem noiseSender_no_nonce_reuse {c1 c2 : NoiseSender β σ} {base : Nonce β}
    {k1 k2 : Nat} (h1 : c1.next = base.add k1) (h2 : c2.next = base.add k2)
    (hlt : k1 < k2) (hbound : k2 < nonceMod) (p1 p2 : β) :
    (c1.sealRaw p1).1 ≠ (c2.sealRaw p2).1 := by
  rw [(noiseSender_sealRaw_step c1 p1).1, (noiseSender_sealRaw_step c2 p2).1, h1, h2]
  exact nonce_add_ne_of_lt base hlt hbound

/-- Nonces emitted when sealing a list of plaintexts on a `NoiseSender`. -/
def noiseNonces (c : NoiseSender β σ) : List β → List (Nonce β)
  | [] => []
  | p :: ps =>
    let (n, _, c') := c.sealRaw p
    n :: noiseNonces c' ps

theorem noiseNonces_eq (c : NoiseSender β σ) (ps : List β) :
    noiseNonces c ps = (List.range ps.length).map (fun i => c.next.add i) := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    simp only [noiseNonces, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, Function.comp_def, nonce_add_zero]
    have hstep := noiseSender_sealRaw_step c p
    rw [ih (c.sealRaw p).2.2, hstep.1, hstep.2]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [nonce_add_add, Nat.add_comm 1 i]

/-- A `NoiseSender` never repeats a nonce across up to 2^192 messages. -/
theorem noiseSender_nonces_nodup (c : NoiseSender β σ) (ps : List β)
    (h : ps.length ≤ nonceMod) : (noiseNonces c ps).Nodup := by
  rw [noiseNonces_eq]
  exact nonce_range_nodup ps.length c.next h

/-- A packet sealed by a `NoiseSender` opens in a matching `NoiseReceiver`
within the 65536-nonce window. -/
theorem noiseSender_noiseReceiver_openRaw {send : NoiseSender β σ} {recv : NoiseReceiver β σ}
    {key : Noise.CipherKey σ} (hsend : send.HoldsKey key) (hrecv : recv.HoldsKey key)
    (base : Nonce β) (k diff : Nat) (hrecvBase : recv.base = base.add k)
    (hsendNext : send.next = base.add (k + diff)) (hdiff : diff < 65536) (plain : β) :
    let (n, cipher, send') := send.sealRaw plain
    let base' :=
      if UInt16.ofNat diff > nonceWindowStep * 2 then
        (base.add k).add nonceWindowStep.toNat
      else base.add k
    send'.HoldsKey key
      ∧ send'.next = base.add (k + diff + 1)
      ∧ ∃ recv', recv.openRaw n.tail cipher = some (plain, recv')
          ∧ recv'.HoldsKey key
          ∧ recv'.base = base' := by
  rcases NoiseSender.sealRaw_of_holds hsend plain with ⟨hn, hc, hnext, hholds⟩
  dsimp only
  rw [hn, hc, hnext, hsendNext, nonce_add_add]
  exact ⟨hholds, rfl, noiseReceiver_openRaw_seal hrecv base k diff hrecvBase hdiff plain⟩

/-- The first packet from a fresh `NoiseSender` opens in a fresh `NoiseReceiver`
with the same key. -/
theorem noiseSender_noiseReceiver_first (key : Noise.CipherKey σ) (plain : β) :
    let (n, cipher, _) := (NoiseSender.start (β := β) key).sealRaw plain
    ∃ recv', (NoiseReceiver.start (β := β) key).openRaw n.tail cipher = some (plain, recv')
      ∧ recv'.HoldsKey key
      ∧ recv'.base = Nonce.zero := by
  have h := noiseSender_noiseReceiver_openRaw
    (NoiseSender.holdsKey_start (β := β) key)
    (NoiseReceiver.holdsKey_start (β := β) key)
    Nonce.zero 0 0
    (by rw [noiseReceiver_start_base, nonce_add_zero])
    (by rw [noiseSender_start_next, Nat.add_zero, nonce_add_zero])
    (by decide) plain
  have hnot : ¬ (UInt16.ofNat 0 > nonceWindowStep * 2) := by decide
  dsimp only at h ⊢
  simp only [hnot, ↓reduceIte, nonce_add_zero] at h
  exact h.2.2

end NonceTheorems

/-! ### `LawfulWireBytes ByteArray` -/

private theorem byteArray_getElem?_eq (a : ByteArray) (i : Nat) :
    a[i]? = a.data[i]? := by
  by_cases h : i < a.size
  · have hd : i < a.data.size := h
    rw [getElem?_pos a i h, getElem?_pos a.data i hd, ByteArray.getElem_eq_getElem_data]
  · have hd : ¬ i < a.data.size := h
    rw [getElem?_neg a i h, getElem?_neg a.data i hd]

instance : LawfulWireBytes ByteArray where
  eq_of_beq {a b} h := by
    apply ByteArray.ext
    change (a.data == b.data) = true at h
    exact eq_of_beq h
  rfl {a} := by
    change (a.data == a.data) = true
    exact beq_self_eq_true a.data
  emptyWithCapacity_eq _ := rfl
  size_empty := ByteArray.size_empty
  size_push _ _ := ByteArray.size_push
  size_append a b := by
    change (a.append b).size = a.size + b.size
    rw [ByteArray.append_eq, ByteArray.size_append]
  size_slice _ _ _ := ByteArray.size_extract
  append_empty a := by
    apply ByteArray.ext
    change (a.append ByteArray.empty).data = a.data
    rw [ByteArray.append_eq, ByteArray.data_append, ByteArray.data_empty, Array.append_empty]
  empty_append a := by
    apply ByteArray.ext
    change (ByteArray.empty.append a).data = a.data
    rw [ByteArray.append_eq, ByteArray.data_append, ByteArray.data_empty, Array.empty_append]
  append_assoc a b c := by
    apply ByteArray.ext
    change ((a.append b).append c).data = (a.append (b.append c)).data
    simp [ByteArray.append_eq, ByteArray.data_append, Array.append_assoc]
  push_eq_append a b := by
    apply ByteArray.ext
    change (a.push b).data = (a.append (ByteArray.empty.push b)).data
    rw [ByteArray.append_eq, ByteArray.data_append, ByteArray.data_push, ByteArray.data_push,
      ByteArray.data_empty]
    simp
  ofBytes_append _ _ := rfl
  toBytes?_ofBytes _ := rfl
  slice_full a := by
    apply ByteArray.ext
    change (a.extract 0 a.size).data = a.data
    rw [ByteArray.data_extract]
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_extract]
    change (if i < min a.data.size a.data.size - 0 then a.data[0 + i]? else none) = a.data[i]?
    simp
  slice_append_slice a {lo mid hi} h1 h2 := by
    apply ByteArray.ext
    change ((a.extract lo mid).append (a.extract mid hi)).data = (a.extract lo hi).data
    rw [ByteArray.append_eq, ByteArray.data_append, ByteArray.data_extract,
      ByteArray.data_extract, ByteArray.data_extract]
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_append, Array.getElem?_extract, Array.getElem?_extract,
      Array.getElem?_extract, Array.size_extract]
    split <;> (try split) <;> (try split)
    all_goals first | omega | (congr 1; omega) | rfl
  slice_append_left a b {lo hi} h := by
    apply ByteArray.ext
    change ((a.append b).extract lo hi).data = (a.extract lo hi).data
    change hi ≤ a.data.size at h
    rw [ByteArray.append_eq, ByteArray.data_extract, ByteArray.data_append, ByteArray.data_extract]
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_extract, Array.getElem?_extract, Array.size_append, Array.getElem?_append]
    split <;> split <;> first | omega | rfl | (split <;> first | omega | rfl)
  slice_append_right a b {lo hi} h := by
    apply ByteArray.ext
    change ((a.append b).extract lo hi).data = (b.extract (lo - a.size) (hi - a.size)).data
    change a.data.size ≤ lo at h
    rw [ByteArray.append_eq, ByteArray.data_extract, ByteArray.data_append, ByteArray.data_extract]
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_extract, Array.getElem?_extract, Array.size_append, Array.getElem?_append]
    change (if i < min hi (a.data.size + b.data.size) - lo then
        if lo + i < a.data.size then a.data[lo + i]? else b.data[lo + i - a.data.size]?
      else none) =
      if i < min (hi - a.data.size) b.data.size - (lo - a.data.size) then
        b.data[lo - a.data.size + i]?
      else none
    split <;> split <;> first | omega | rfl | (split <;> first | omega | (congr 1; omega))
  byteAt?_ofBytes _ _ := rfl
  byteAt?_append a b i := by
    change (a.append b)[i]? = if i < a.size then a[i]? else b[i - a.size]?
    rw [ByteArray.append_eq, byteArray_getElem?_eq, byteArray_getElem?_eq, byteArray_getElem?_eq,
      ByteArray.data_append, Array.getElem?_append]
    rfl

/-! ### Ordering laws for `ByteArray`, `Fixed`, and `CacheKey` -/

theorem ordering_then_assoc (o1 o2 o3 : Ordering) :
    (o1.then o2).then o3 = o1.then (o2.then o3) := by
  cases o1 <;> rfl

theorem nat_le_of_compare_isLE {i j : Nat} (h : (compare i j).isLE = true) : i ≤ j := by
  change (compareOfLessAndEq i j).isLE = true at h
  unfold compareOfLessAndEq at h
  split at h
  · omega
  · split at h
    · omega
    · cases h

theorem nat_compare_isLE_of_le {i j : Nat} (h : i ≤ j) : (compare i j).isLE = true := by
  change (compareOfLessAndEq i j).isLE = true
  unfold compareOfLessAndEq
  by_cases hlt : i < j
  · rw [ite_eq_left hlt]; rfl
  · rw [ite_eq_right hlt, ite_eq_left (by omega)]; rfl

/-- Lexicographic `isLE` transitivity when the primary comparator is a `Std.TransOrd`. -/
theorem ord_then_isLE_trans {α : Type} [Ord α] [Std.TransOrd α] {a b c : α}
    {p1 p2 p3 : Ordering}
    (hp : p1.isLE = true → p2.isLE = true → p3.isLE = true)
    (h12 : ((compare a b).then p1).isLE = true)
    (h23 : ((compare b c).then p2).isLE = true) :
    ((compare a c).then p3).isLE = true := by
  cases hab : compare a b with
  | gt => simp [hab, Ordering.then, Ordering.isLE] at h12
  | lt =>
    have hbc : (compare b c).isLE = true := by
      cases h : compare b c <;> simp_all [Ordering.then, Ordering.isLE]
    rw [Std.TransCmp.lt_of_lt_of_isLE hab hbc]; rfl
  | eq =>
    cases hbc : compare b c with
    | gt => simp [hbc, Ordering.then, Ordering.isLE] at h23
    | lt =>
      rw [Std.TransCmp.lt_of_isLE_of_lt (by simp [hab, Ordering.isLE]) hbc]; rfl
    | eq =>
      have hac_le := Std.TransCmp.isLE_trans (cmp := compare) (a := a) (b := b) (c := c)
        (by simp [hab, Ordering.isLE]) (by simp [hbc, Ordering.isLE])
      cases hac : compare a c with
      | lt => rfl
      | gt => simp [hac, Ordering.isLE] at hac_le
      | eq =>
        simp only [hab, hbc, Ordering.then] at h12 h23 ⊢
        exact hp h12 h23

/-- Lexicographic `isLE` transitivity for a recursive primary comparator, using
pointwise symmetry, equality reflection, and transitivity at `(a, b, c)`. -/
theorem cmp_then_isLE_trans {α : Type} {cmp : α → α → Ordering} {a b c : α}
    {p1 p2 p3 : Ordering}
    (hswap : cmp b a = (cmp a b).swap)
    (heq_ab : cmp a b = .eq → a = b)
    (heq_bc : cmp b c = .eq → b = c)
    (heq_ac : cmp a c = .eq → a = c)
    (htr : (cmp a b).isLE = true → (cmp b c).isLE = true → (cmp a c).isLE = true)
    (hp : p1.isLE = true → p2.isLE = true → p3.isLE = true)
    (h12 : ((cmp a b).then p1).isLE = true)
    (h23 : ((cmp b c).then p2).isLE = true) :
    ((cmp a c).then p3).isLE = true := by
  cases hab : cmp a b with
  | gt => simp [hab, Ordering.then, Ordering.isLE] at h12
  | eq =>
    have h := heq_ab hab; subst h
    cases hbc : cmp a c with
    | gt => simp [hbc, Ordering.then, Ordering.isLE] at h23
    | lt => rfl
    | eq =>
      simp only [hab, hbc, Ordering.then] at h12 h23 ⊢
      exact hp h12 h23
  | lt =>
    cases hbc : cmp b c with
    | gt => simp [hbc, Ordering.then, Ordering.isLE] at h23
    | eq =>
      have h := heq_bc hbc; subst h
      simp [hab, Ordering.then, Ordering.isLE]
    | lt =>
      have hle := htr (by simp [hab, Ordering.isLE]) (by simp [hbc, Ordering.isLE])
      cases hac : cmp a c with
      | lt => rfl
      | gt => simp [hac, Ordering.isLE] at hle
      | eq =>
        have h := heq_ac hac; subst h
        rw [hswap, hab] at hbc
        cases hbc

private theorem byteArrayCompare_go_swap (a b : ByteArray) (i : Nat) :
    byteArrayCompare.go a b i = (byteArrayCompare.go b a i).swap := by
  conv => lhs; rw [byteArrayCompare.go]
  conv => rhs; rw [byteArrayCompare.go]
  by_cases ha : i < a.size <;> by_cases hb : i < b.size
  · simp only [ha, hb, ↓reduceDIte]
    rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := a[i]) (b := b[i])]
    cases compare b[i] a[i] with
    | lt => rfl
    | gt => rfl
    | eq => exact byteArrayCompare_go_swap a b (i + 1)
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
termination_by a.size - i

private theorem byteArrayCompare_go_eq (a b : ByteArray) (i : Nat)
    (h : byteArrayCompare.go a b i = .eq) :
    ∀ j, i ≤ j → a[j]? = b[j]? := by
  rw [byteArrayCompare.go] at h
  by_cases ha : i < a.size <;> by_cases hb : i < b.size
  · simp only [ha, hb, ↓reduceDIte] at h
    cases hc : compare a[i] b[i] with
    | lt => simp [hc] at h
    | gt => simp [hc] at h
    | eq =>
      simp only [hc] at h
      intro j hj
      by_cases hji : j = i
      · subst hji
        rw [getElem?_pos a j ha, getElem?_pos b j hb, Std.LawfulEqCmp.eq_of_compare hc]
      · exact byteArrayCompare_go_eq a b (i + 1) h j (by omega)
  · simp [ha, hb] at h
  · simp [ha, hb] at h
  · intro j hj
    rw [getElem?_neg a j (by omega), getElem?_neg b j (by omega)]
termination_by a.size - i

private theorem byteArrayCompare_go_isLE_trans (a b c : ByteArray) (i : Nat)
    (h1 : (byteArrayCompare.go a b i).isLE = true)
    (h2 : (byteArrayCompare.go b c i).isLE = true) :
    (byteArrayCompare.go a c i).isLE = true := by
  rw [byteArrayCompare.go] at h1 h2 ⊢
  by_cases ha : i < a.size
  · by_cases hb : i < b.size
    · by_cases hc : i < c.size
      · simp only [ha, hb, hc, ↓reduceDIte] at h1 h2 ⊢
        exact ord_then_isLE_trans (byteArrayCompare_go_isLE_trans a b c (i + 1)) h1 h2
      · simp [hb, hc, Ordering.isLE] at h2
    · simp [ha, hb, Ordering.isLE] at h1
  · by_cases hc : i < c.size <;> simp [ha, hc, Ordering.isLE]
termination_by a.size - i

instance : Std.TransOrd ByteArray where
  eq_swap {a b} := byteArrayCompare_go_swap a b 0
  isLE_trans {a b c} := byteArrayCompare_go_isLE_trans a b c 0

instance : Std.LawfulEqOrd ByteArray where
  compare_self {a} := by
    have hs := byteArrayCompare_go_swap a a 0
    change byteArrayCompare.go a a 0 = .eq
    cases h : byteArrayCompare.go a a 0 <;> rw [h] at hs <;> cases hs <;> rfl
  eq_of_compare {a b} h := by
    apply ByteArray.ext
    apply Array.ext_getElem?
    intro j
    rw [← byteArray_getElem?_eq, ← byteArray_getElem?_eq]
    exact byteArrayCompare_go_eq a b 0 h j (Nat.zero_le j)

instance {β : Type} [WireBytes β] [Std.OrientedOrd β] {n : Nat} :
    Std.OrientedOrd (Fixed β n) where
  eq_swap {a b} := Std.OrientedCmp.eq_swap (cmp := compare) (a := a.data) (b := b.data)

instance {β : Type} [WireBytes β] [Std.TransOrd β] {n : Nat} :
    Std.TransOrd (Fixed β n) where
  isLE_trans {a b c} :=
    Std.TransCmp.isLE_trans (cmp := compare) (a := a.data) (b := b.data) (c := c.data)

instance {β : Type} [WireBytes β] [Std.LawfulEqOrd β] {n : Nat} :
    Std.LawfulEqOrd (Fixed β n) where
  compare_self {a} := Std.ReflCmp.compare_self (cmp := compare) (a := a.data)
  eq_of_compare h := Fixed.ext (Std.LawfulEqCmp.eq_of_compare (cmp := compare) h)

instance {β : Type} [WireBytes β] [Std.OrientedOrd β] :
    Std.OrientedOrd (CacheKey β) where
  eq_swap {a b} := by
    change (compare a.handleId b.handleId).then (compare a.peer b.peer) =
      ((compare b.handleId a.handleId).then (compare b.peer a.peer)).swap
    rw [Ordering.swap_then, ← Std.OrientedCmp.eq_swap (cmp := compare) (a := a.handleId),
      ← Std.OrientedCmp.eq_swap (cmp := compare) (a := a.peer)]

instance {β : Type} [WireBytes β] [Std.TransOrd β] :
    Std.TransOrd (CacheKey β) where
  isLE_trans {a b c} h1 h2 :=
    ord_then_isLE_trans
      (Std.TransCmp.isLE_trans (cmp := compare) (a := a.peer) (b := b.peer) (c := c.peer)) h1 h2

instance {β : Type} [WireBytes β] [Std.LawfulEqOrd β] :
    Std.LawfulEqOrd (CacheKey β) where
  compare_self {a} := by
    change (compare a.handleId a.handleId).then (compare a.peer a.peer) = .eq
    rw [Std.ReflCmp.compare_self (cmp := compare) (a := a.handleId),
      Std.ReflCmp.compare_self (cmp := compare) (a := a.peer)]; rfl
  eq_of_compare {a b} h := by
    rcases a with ⟨id1, p1⟩
    rcases b with ⟨id2, p2⟩
    change (compare id1 id2).then (compare p1 p2) = .eq at h
    rcases Ordering.then_eq_eq.mp h with ⟨h1, h2⟩
    rw [Std.LawfulEqCmp.eq_of_compare h1, Std.LawfulEqCmp.eq_of_compare h2]

-- Confirm `KeyRing` ordering requirements instantiate on `ByteArray`.
section ByteArrayKeyRingCheck
variable {σ : Type} [Primitives ByteArray σ] {r : BoxRole} {s : KeyRole}

example : (KeyRing.empty (β := ByteArray) (σ := σ)).FreshIds := KeyRing.freshIds_empty

example {kr : KeyRing ByteArray σ} {h : BoxHandle r} {sk : SecretKey σ r.toKeyRole}
    (hh : kr.HoldsBox h sk) (peer : PublicKey ByteArray s) (n : Nonce ByteArray) (c : ByteArray) :
    (kr.openRaw h peer n c).2.HoldsBox h sk :=
  KeyRing.holdsBox_openRaw hh peer n c

example {kr : KeyRing ByteArray σ} {h : BoxHandle r} {sk : SecretKey σ r.toKeyRole}
    (hh : kr.HoldsBox h sk) (peer : PublicKey ByteArray s) (p : ByteArray)
    (e : Entropy ByteArray σ) :
    (kr.sealFresh h peer p e).2.1.HoldsBox h sk :=
  KeyRing.holdsBox_sealFresh hh peer p e

end ByteArrayKeyRingCheck

/-! ### Big-endian `BitOps` and concrete `ByteArray` nonce laws -/

namespace BitOps

/-- 2-byte XOR checksum over a list of bytes (even byte low, odd high). -/
def xorChecksumList (bs : List UInt8) : UInt16 :=
  let (even, odd, _) := bs.foldl (init := ((0 : UInt8), (0 : UInt8), false))
    fun (e, o, isOdd) x =>
      if isOdd then (e, o ^^^ x, false) else (e ^^^ x, o, true)
  even.toUInt16 ||| odd.toUInt16 <<< 8

/-- Convert big-endian bytes to a `Nat`. -/
def beToNat (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Encode `v mod 256^n` as `n` big-endian bytes. -/
def natToBe (n : Nat) (v : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (v / 256 ^ (n - 1 - i))

end BitOps

section BigEndian

open BitOps

theorem beToNat_append_singleton (bs : List UInt8) (b : UInt8) :
    beToNat (bs ++ [b]) = beToNat bs * 256 + b.toNat := by
  simp [beToNat, List.foldl_append]

theorem natToBe_length (n v : Nat) : (natToBe n v).length = n := by
  simp [natToBe]

theorem natToBe_succ (n v : Nat) :
    natToBe (n + 1) v = natToBe n (v / 256) ++ [UInt8.ofNat v] := by
  unfold natToBe
  rw [List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hexp : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
    rw [hexp, Nat.pow_succ', Nat.div_div_eq_div_mul]
  · simp

theorem beToNat_natToBe (n v : Nat) :
    beToNat (natToBe n v) = v % 256 ^ n := by
  induction n generalizing v with
  | zero => simp [natToBe, beToNat, Nat.mod_one]
  | succ n ih =>
    rw [natToBe_succ, beToNat_append_singleton, ih (v / 256), UInt8.toNat_ofNat']
    have hmul : (v / 256) % 256 ^ n * 256 + v % 256 = v % (256 * 256 ^ n) := by
      rw [Nat.mul_comm _ 256, ← Nat.mul_mod_mul_left 256 (v / 256) (256 ^ n)]
      have hdiv : 256 * (v / 256) + v % 256 = v := Nat.div_add_mod v 256
      have hlt : v % 256 < 256 := Nat.mod_lt v (by decide)
      have hq : 256 * (v / 256) % (256 * 256 ^ n) + v % 256 < 256 * 256 ^ n := by
        rw [Nat.mul_mod_mul_left]
        have hstep : (v / 256) % 256 ^ n + 1 ≤ 256 ^ n :=
          Nat.mod_lt (v / 256) (Nat.pow_pos (by decide : 0 < 256))
        calc 256 * ((v / 256) % 256 ^ n) + v % 256
            < 256 * ((v / 256) % 256 ^ n) + 256 := by omega
          _ = 256 * ((v / 256) % 256 ^ n + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 256 * 256 ^ n := Nat.mul_le_mul_left 256 hstep
      calc 256 * (v / 256) % (256 * 256 ^ n) + v % 256
          = (256 * (v / 256) % (256 * 256 ^ n) + v % 256) % (256 * 256 ^ n) :=
            (Nat.mod_eq_of_lt hq).symm
        _ = (256 * (v / 256) + v % 256) % (256 * 256 ^ n) := Nat.mod_add_mod _ _ _
        _ = v % (256 * 256 ^ n) := by rw [hdiv]
    rw [hmul, ← Nat.pow_succ']

private theorem snoc_ind {P : List α → Prop} (hnil : P [])
    (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) (bs : List α) : P bs := by
  have go : ∀ rs : List α, P rs.reverse := by
    intro rs
    induction rs with
    | nil => exact hnil
    | cons x xs ih => rw [List.reverse_cons]; exact hsnoc xs.reverse x ih
  simpa using go bs.reverse

theorem natToBe_beToNat (bs : List UInt8) :
    natToBe bs.length (beToNat bs) = bs := by
  induction bs using snoc_ind with
  | hnil => rfl
  | hsnoc xs b ih =>
    rw [List.length_append, List.length_singleton, beToNat_append_singleton, natToBe_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    have hdiv : (beToNat xs * 256 + b.toNat) / 256 = beToNat xs := by
      rw [Nat.mul_comm (beToNat xs) 256, Nat.mul_add_div (by decide : 0 < 256),
        Nat.div_eq_of_lt hb, Nat.add_zero]
    have hmod : UInt8.ofNat (beToNat xs * 256 + b.toNat) = b := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
    rw [hdiv, ih, hmod]

theorem beToNat_lt (bs : List UInt8) : beToNat bs < 256 ^ bs.length := by
  induction bs using snoc_ind with
  | hnil => simp [beToNat]
  | hsnoc xs b ih =>
    rw [List.length_append, List.length_singleton, beToNat_append_singleton, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    have hstep : beToNat xs + 1 ≤ 256 ^ xs.length := ih
    calc beToNat xs * 256 + b.toNat
        < beToNat xs * 256 + 256 := by omega
      _ = (beToNat xs + 1) * 256 := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 256 ^ xs.length * 256 := Nat.mul_le_mul_right 256 hstep

theorem natToBe_mod (n v : Nat) : natToBe n (v % 256 ^ n) = natToBe n v := by
  have h := natToBe_beToNat (natToBe n v)
  rwa [natToBe_length, beToNat_natToBe] at h

private theorem byteArrayNonceAdd_go_toList :
    ∀ (r : Nat) (b : ByteArray) (hs : b.size = 24) (carry : Nat),
      r ≤ 24 →
      (byteArrayNonceAdd.go r b hs carry).data.data.toList =
        natToBe r (beToNat (b.data.toList.take r) + carry) ++ b.data.toList.drop r
  | 0, b, _, _, _ => by simp [byteArrayNonceAdd.go, natToBe]
  | r + 1, b, hs, carry, hle => by
    have hlen : b.data.toList.length = 24 := by
      rw [Array.length_toList]; exact hs
    have hr : r < b.size := by omega
    have hrl : r < b.data.toList.length := by omega
    unfold byteArrayNonceAdd.go
    by_cases hc : carry = 0
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero]
      have htl : (b.data.toList.take (r + 1)).length = r + 1 := by
        rw [List.length_take]; omega
      have hrt := natToBe_beToNat (b.data.toList.take (r + 1))
      rw [htl] at hrt
      rw [hrt, List.take_append_drop]
    · have hcb : (carry == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte, hr, ↓reduceDIte]
      let sum := b[r].toNat + carry
      let b' := b.set r (sum % 256).toUInt8 hr
      have hs' : b'.size = 24 := by
        change (b.data.set r (sum % 256).toUInt8 hr).size = 24
        rw [Array.size_set]; exact hs
      rw [byteArrayNonceAdd_go_toList r b' hs' (sum / 256) (by omega)]
      have hset : b'.data.toList =
          b.data.toList.take r ++ (sum % 256).toUInt8 :: b.data.toList.drop (r + 1) := by
        change (b.set r (sum % 256).toUInt8 hr).data.toList = _
        rw [ByteArray.data_set, Array.toList_set, List.set_eq_take_append_cons_drop,
          ite_eq_left hrl]
      have htr : (b.data.toList.take r).length = r := by rw [List.length_take]; omega
      have htake : b'.data.toList.take r = b.data.toList.take r := by
        rw [hset, List.take_left' htr]
      have hdrop : b'.data.toList.drop r =
          (sum % 256).toUInt8 :: b.data.toList.drop (r + 1) := by
        rw [hset, List.drop_left' htr]
      have hbr : b.data.toList[r] = b[r] := by
        rw [Array.getElem_toList, ByteArray.getElem_eq_getElem_data]
      have hval : beToNat (b.data.toList.take (r + 1)) + carry =
          beToNat (b.data.toList.take r) * 256 + sum := by
        rw [List.take_succ_eq_append_getElem hrl, beToNat_append_singleton, hbr, Nat.add_assoc]
      have hdiv : (beToNat (b.data.toList.take r) * 256 + sum) / 256 =
          beToNat (b.data.toList.take r) + sum / 256 := by
        rw [Nat.mul_comm _ 256, Nat.mul_add_div (by decide : 0 < 256)]
      have hbyte : (sum % 256).toUInt8 =
          UInt8.ofNat (beToNat (b.data.toList.take r) * 256 + sum) := by
        apply UInt8.toNat_inj.mp
        simp [Nat.toUInt8, UInt8.toNat_ofNat']
      rw [htake, hdrop, hval, natToBe_succ, hdiv, ← hbyte, List.append_assoc,
        List.singleton_append]

theorem byteArrayNonceAdd_toList (n : Fixed ByteArray 24) (k : Nat) :
    (byteArrayNonceAdd n k).data.data.toList =
      natToBe 24 (beToNat n.data.data.toList + k) := by
  have hlen : n.data.data.toList.length = 24 := by
    rw [Array.length_toList]; exact n.size_eq
  unfold byteArrayNonceAdd
  rw [byteArrayNonceAdd_go_toList 24 n.data n.size_eq k (Nat.le_refl 24),
    List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]

private theorem fixed_byteArray_ext_toList {a b : Fixed ByteArray 24}
    (h : a.data.data.toList = b.data.data.toList) : a = b :=
  Fixed.ext (ByteArray.ext (Array.toList_inj.mp h))

theorem byteArrayNonceAdd_zero (n : Fixed ByteArray 24) :
    byteArrayNonceAdd n 0 = n := by
  apply fixed_byteArray_ext_toList
  have hlen : n.data.data.toList.length = 24 := by
    rw [Array.length_toList]; exact n.size_eq
  have hrt := natToBe_beToNat n.data.data.toList
  rw [hlen] at hrt
  rw [byteArrayNonceAdd_toList, Nat.add_zero, hrt]

theorem byteArrayNonceAdd_add (n : Fixed ByteArray 24) (j k : Nat) :
    byteArrayNonceAdd (byteArrayNonceAdd n j) k = byteArrayNonceAdd n (j + k) := by
  apply fixed_byteArray_ext_toList
  rw [byteArrayNonceAdd_toList, byteArrayNonceAdd_toList, byteArrayNonceAdd_toList,
    beToNat_natToBe, ← natToBe_mod 24 ((beToNat n.data.data.toList + j) % 256 ^ 24 + k),
    Nat.mod_add_mod, natToBe_mod, Nat.add_assoc]

theorem byteArrayNonceAdd_inj (n : Fixed ByteArray 24) {j k : Nat}
    (hj : j < nonceMod) (hk : k < nonceMod)
    (h : byteArrayNonceAdd n j = byteArrayNonceAdd n k) : j = k := by
  have hl := congrArg (fun x : Fixed ByteArray 24 => beToNat x.data.data.toList) h
  rw [byteArrayNonceAdd_toList, byteArrayNonceAdd_toList, beToNat_natToBe, beToNat_natToBe,
    pow256_24_eq_nonceMod] at hl
  exact add_mod_cancel_left hj hk hl

private theorem u16_of_two_bytes (hi lo : UInt8) :
    hi.toUInt16 <<< 8 ||| lo.toUInt16 = UInt16.ofNat (hi.toNat * 256 + lo.toNat) := by
  have hhi : hi.toNat < 256 := hi.toNat_lt
  have hlo : lo.toNat < 2 ^ 8 := lo.toNat_lt
  apply UInt16.toNat_inj.mp
  rw [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt16.toNat_ofNat']
  have h1 : hi.toUInt16.toNat = hi.toNat := UInt8.toNat_toUInt16 hi
  have h2 : lo.toUInt16.toNat = lo.toNat := UInt8.toNat_toUInt16 lo
  have h8 : (8 : UInt16).toNat % 16 = 8 := rfl
  rw [h1, h2, h8, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by change hi.toNat * 256 + lo.toNat < 65536; omega)]
  apply Nat.eq_of_testBit_eq
  intro j
  have hmul : (256 * hi.toNat).testBit j = (decide (8 ≤ j) && hi.toNat.testBit (j - 8)) := by
    rw [show 256 * hi.toNat = hi.toNat * 2 ^ 8 by omega, Nat.testBit_mul_two_pow]
  rw [show hi.toNat * 256 = 2 ^ 8 * hi.toNat by omega,
    Nat.testBit_two_pow_mul_add hi.toNat hlo j]
  by_cases hj : j < 8
  · simp [hmul, hj, show ¬ 8 ≤ j by omega]
  · have hlt : lo.toNat < 2 ^ j :=
      Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hmul, hj, show 8 ≤ j by omega, Nat.testBit_lt_two_pow hlt]

theorem byteArrayNonceTail_eq (n : Fixed ByteArray 24) :
    byteArrayNonceTail n = UInt16.ofNat (beToNat n.data.data.toList) := by
  let l := n.data.data.toList
  have hlen : l.length = 24 := by
    change n.data.data.toList.length = 24
    rw [Array.length_toList]; exact n.size_eq
  have hsplit : l = (l.take 22 ++ [l[22]'(by omega)]) ++ [l[23]'(by omega)] := by
    rw [← List.take_succ_eq_append_getElem (by omega),
      ← List.take_succ_eq_append_getElem (by omega),
      List.take_of_length_le (by omega)]
  have hbe : beToNat l =
      beToNat (l.take 22) * 65536 + ((l[22]'(by omega)).toNat * 256 + (l[23]'(by omega)).toNat) := by
    conv => lhs; rw [hsplit]
    rw [beToNat_append_singleton, beToNat_append_singleton]
    omega
  have h22 : n.getConcrete 22 = l[22]'(by omega) := by
    simp [Fixed.getConcrete, l, ByteArray.getElem_eq_getElem_data]
  have h23 : n.getConcrete 23 = l[23]'(by omega) := by
    simp [Fixed.getConcrete, l, ByteArray.getElem_eq_getElem_data]
  unfold byteArrayNonceTail
  rw [h22, h23, u16_of_two_bytes]
  change _ = UInt16.ofNat (beToNat l)
  rw [hbe]
  apply UInt16.toNat_inj.mp
  simp

theorem byteArrayNonceTail_add (n : Fixed ByteArray 24) (k : Nat) :
    byteArrayNonceTail (byteArrayNonceAdd n k) =
      byteArrayNonceTail n + UInt16.ofNat k := by
  rw [byteArrayNonceTail_eq, byteArrayNonceTail_eq, byteArrayNonceAdd_toList,
    beToNat_natToBe, pow256_24_eq_nonceMod, uint16_ofNat_mod_nonceMod, uint16_ofNat_add]

end BigEndian

end Proof
