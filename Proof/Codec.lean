import Tox.Base.Codec
import Proof.Laws

/-!
Round-trip laws for every `Codec` combinator in `Tox.Base.Codec`.

A `RoundTrip c P` proof shows that `c.put` only appends to the accumulator. It
also shows that `c.get` reads back the value written by `c.encode` inside any
surrounding buffer, for every input satisfying `P`. Bounded formats can take any
`stop` from the end of the encoding up to the buffer size. End-reading formats
must have `stop` equal to the end of the encoding.
-/

namespace Proof.CodecLaws

open Tox

/-- Allowed `stop` cursor for a format ending at `endPos` in a buffer of length `total`. -/
def ValidStop : Span → Nat → Nat → Nat → Prop
  | .bounded, endPos, stop, total => endPos ≤ stop ∧ stop ≤ total
  | .toEnd, endPos, stop, _ => stop = endPos

theorem ValidStop.end_le {s : Span} {endPos stop total : Nat}
    (h : ValidStop s endPos stop total) : endPos ≤ stop := by
  cases s with
  | bounded => exact h.1
  | toEnd => exact Nat.le_of_eq h.symm

theorem ValidStop.le_total {s : Span} {endPos stop total : Nat}
    (hend : endPos ≤ total) (h : ValidStop s endPos stop total) : stop ≤ total := by
  cases s with
  | bounded => exact h.2
  | toEnd => exact h ▸ hend

theorem ValidStop.exact {s : Span} {endPos total : Nat}
    (hend : endPos ≤ total) : ValidStop s endPos endPos total := by
  cases s with
  | bounded => exact ⟨Nat.le_refl _, hend⟩
  | toEnd => rfl

/-- Round-trip law for a `Codec` on inputs satisfying `P`. -/
structure RoundTrip {β : Type} [WireBytes β] {s : Span} {α : Type}
    (c : Codec β s α) (P : α → Prop := fun _ => True) : Prop where
  put_append : ∀ {a}, P a → ∀ acc,
    c.put a acc = WireBytes.append acc (c.encode a)
  get_put : ∀ {a}, P a → ∀ (pre post : β) (stop : Nat),
    let enc := c.encode a
    let data := WireBytes.append (WireBytes.append pre enc) post
    let endPos := WireBytes.size pre + WireBytes.size enc
    ValidStop s endPos stop (WireBytes.size data) →
    c.get data (WireBytes.size pre) stop = some (a, endPos)

/-! ### Wire-byte buffer helpers -/

section BufferHelpers

variable {β : Type} [WireBytes β] [LawfulWireBytes β]

private theorem size_mid_total (pre mid post : β) :
    WireBytes.size (WireBytes.append (WireBytes.append pre mid) post) =
      WireBytes.size pre + WireBytes.size mid + WireBytes.size post := by
  rw [LawfulWireBytes.size_append, LawfulWireBytes.size_append]

private theorem slice_mid (pre mid post : β) :
    WireBytes.slice (WireBytes.append (WireBytes.append pre mid) post)
      (WireBytes.size pre) (WireBytes.size pre + WireBytes.size mid) = mid := by
  rw [LawfulWireBytes.slice_append_left _ _
      (by rw [LawfulWireBytes.size_append]; exact Nat.le_refl _),
    LawfulWireBytes.slice_append_right _ _ (Nat.le_refl _),
    Nat.sub_self, Nat.add_sub_cancel_left, LawfulWireBytes.slice_full]

private theorem byteAt?_mid (pre mid post : β) {i : Nat} (hi : i < WireBytes.size mid) :
    WireBytes.byteAt? (WireBytes.append (WireBytes.append pre mid) post)
      (WireBytes.size pre + i) = WireBytes.byteAt? mid i := by
  have h1 : WireBytes.size pre + i < WireBytes.size (WireBytes.append pre mid) := by
    rw [LawfulWireBytes.size_append]; omega
  have h2 : ¬ WireBytes.size pre + i < WireBytes.size pre := by omega
  rw [LawfulWireBytes.byteAt?_append, ite_eq_left h1,
    LawfulWireBytes.byteAt?_append, ite_eq_right h2, Nat.add_sub_cancel_left]

private theorem byteAt?_mid_zero (pre mid post : β) (hpos : 0 < WireBytes.size mid) :
    WireBytes.byteAt? (WireBytes.append (WireBytes.append pre mid) post)
      (WireBytes.size pre) = WireBytes.byteAt? mid 0 := by
  simpa only [Nat.add_zero] using byteAt?_mid pre mid post hpos

private theorem byteAt?_singleton (b : UInt8) :
    WireBytes.byteAt? (WireBytes.ofBytes (β := β) (ByteArray.empty.push b)) 0 = some b := by
  rw [LawfulWireBytes.byteAt?_ofBytes]
  have hsz : 0 < (ByteArray.empty.push b).size := by simp
  rw [getElem?_pos _ 0 hsz, ByteArray.getElem_eq_getElem_data]
  simp [ByteArray.data_push, ByteArray.data_empty]

private theorem byteAt?_push (a : β) (b : UInt8) (i : Nat) :
    WireBytes.byteAt? (WireBytes.push a b) i =
      if i < WireBytes.size a then WireBytes.byteAt? a i
      else if i = WireBytes.size a then some b
      else WireBytes.byteAt? (WireBytes.ofBytes (β := β) (ByteArray.empty.push b))
        (i - WireBytes.size a) := by
  rw [LawfulWireBytes.push_eq_append, LawfulWireBytes.byteAt?_append]
  by_cases hlt : i < WireBytes.size a
  · simp [hlt]
  · by_cases heq : i = WireBytes.size a
    · subst heq; simp [byteAt?_singleton]
    · simp [hlt, heq]

private theorem push_append (acc a : β) (b : UInt8) :
    WireBytes.push (WireBytes.append acc a) b = WireBytes.append acc (WireBytes.push a b) := by
  rw [LawfulWireBytes.push_eq_append, LawfulWireBytes.push_eq_append,
    LawfulWireBytes.append_assoc]

private theorem push_eq_append_empty (acc : β) (b : UInt8) :
    WireBytes.push acc b = WireBytes.append acc (WireBytes.push WireBytes.empty b) := by
  rw [← push_append, LawfulWireBytes.append_empty]

private theorem seq_put_append {f g : β → β}
    (hf : ∀ acc, f acc = WireBytes.append acc (f WireBytes.empty))
    (hg : ∀ acc, g acc = WireBytes.append acc (g WireBytes.empty))
    (acc : β) :
    g (f acc) = WireBytes.append acc (g (f WireBytes.empty)) := by
  rw [hg (f acc), hf acc, hg (f WireBytes.empty), LawfulWireBytes.append_assoc]

private theorem mid_split_left (pre e1 e2 post : β) :
    WireBytes.append (WireBytes.append pre (WireBytes.append e1 e2)) post =
      WireBytes.append (WireBytes.append pre e1) (WireBytes.append e2 post) := by
  rw [← LawfulWireBytes.append_assoc pre e1 e2, LawfulWireBytes.append_assoc]

private theorem mid_split_right (pre e1 e2 post : β) :
    WireBytes.append (WireBytes.append pre (WireBytes.append e1 e2)) post =
      WireBytes.append (WireBytes.append (WireBytes.append pre e1) e2) post := by
  rw [← LawfulWireBytes.append_assoc pre e1 e2]

private theorem seq_get {α γ : Type} {s : Span}
    {c1 : Codec β .bounded α} {c2 : Codec β s γ} {P1 : α → Prop} {P2 : γ → Prop}
    (h1 : RoundTrip c1 P1) (h2 : RoundTrip c2 P2)
    {x : α} {y : γ} (hx : P1 x) (hy : P2 y)
    (pre post : β) (stop : Nat)
    (hstop : ValidStop s
      (WireBytes.size pre + WireBytes.size (WireBytes.append (c1.encode x) (c2.encode y)))
      stop
      (WireBytes.size (WireBytes.append
        (WireBytes.append pre (WireBytes.append (c1.encode x) (c2.encode y))) post))) :
    let data := WireBytes.append
      (WireBytes.append pre (WireBytes.append (c1.encode x) (c2.encode y))) post
    let mid := WireBytes.size pre + WireBytes.size (c1.encode x)
    let endPos := mid + WireBytes.size (c2.encode y)
    c1.get data (WireBytes.size pre) stop = some (x, mid)
      ∧ c2.get data mid stop = some (y, endPos) := by
  dsimp only
  let e1 := c1.encode x
  let e2 := c2.encode y
  have hsz : WireBytes.size (WireBytes.append e1 e2) =
      WireBytes.size e1 + WireBytes.size e2 := LawfulWireBytes.size_append e1 e2
  have htot := size_mid_total pre (WireBytes.append e1 e2) post
  have hend : WireBytes.size pre + WireBytes.size (WireBytes.append e1 e2) ≤
      WireBytes.size (WireBytes.append (WireBytes.append pre (WireBytes.append e1 e2)) post) := by
    omega
  have hle : WireBytes.size pre + WireBytes.size (WireBytes.append e1 e2) ≤ stop := hstop.end_le
  have hhi : stop ≤
      WireBytes.size (WireBytes.append (WireBytes.append pre (WireBytes.append e1 e2)) post) :=
    hstop.le_total hend
  constructor
  · have hg1 := h1.get_put hx pre (WireBytes.append e2 post) stop
    dsimp only at hg1
    rw [← mid_split_left] at hg1
    exact hg1 ⟨show WireBytes.size pre + WireBytes.size e1 ≤ stop by omega, hhi⟩
  · have hg2 := h2.get_put hy (WireBytes.append pre e1) post stop
    dsimp only at hg2
    rw [← mid_split_right, LawfulWireBytes.size_append pre e1] at hg2
    apply hg2
    rwa [hsz, ← Nat.add_assoc] at hstop

end BufferHelpers

/-! ### Bit-level integer recombination -/

private theorem u16_be_recombine (x : UInt16) :
    (x >>> 8).toUInt8.toUInt16 <<< 8 ||| x.toUInt8.toUInt16 = x := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8]
  simp [hi]
  by_cases h1 : i < 8
  · simp [h1]
  · simp [h1, show i - 8 < 8 by omega]
    congr 1; dsimp only; omega

private theorem u16_le_recombine (x : UInt16) :
    x.toUInt8.toUInt16 ||| (x >>> 8).toUInt8.toUInt16 <<< 8 = x := by
  rw [UInt16.or_comm]; exact u16_be_recombine x

private theorem u32_be_recombine (x : UInt32) :
    (x >>> 24).toUInt8.toUInt32 <<< 24 ||| (x >>> 16).toUInt8.toUInt32 <<< 16
      ||| (x >>> 8).toUInt8.toUInt32 <<< 8 ||| x.toUInt8.toUInt32 = x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8]
  simp [hi]
  by_cases h1 : i < 8
  · simp [h1, show i < 16 by omega, show i < 24 by omega]
  · by_cases h2 : i < 16
    · simp [h1, h2, show i < 24 by omega, show i - 8 < 8 by omega]
      congr 1; dsimp only; omega
    · by_cases h3 : i < 24
      · simp [h1, h2, h3, show ¬ i - 8 < 8 by omega, show i - 16 < 8 by omega]
        congr 1; dsimp only; omega
      · simp [h1, h2, h3, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
          show i - 24 < 8 by omega]
        congr 1; dsimp only; omega

private theorem u32_le_recombine (x : UInt32) :
    x.toUInt16.toUInt32 ||| (x >>> 16).toUInt16.toUInt32 <<< 16 = x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt16.toBitVec_toUInt32, UInt32.toBitVec_toUInt16]
  simp [hi]
  by_cases h1 : i < 16
  · simp [h1]
  · simp [h1, show i - 16 < 16 by omega]
    congr 1; dsimp only; omega

private theorem u64_be_recombine (x : UInt64) :
    (x >>> 32).toUInt32.toUInt64 <<< 32 ||| x.toUInt32.toUInt64 = x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32]
  simp [hi]
  by_cases h1 : i < 32
  · simp [h1]
  · simp [h1, show i - 32 < 32 by omega]
    congr 1; dsimp only; omega

private theorem u64_le_recombine (x : UInt64) :
    x.toUInt32.toUInt64 ||| (x >>> 32).toUInt32.toUInt64 <<< 32 = x := by
  rw [UInt64.or_comm]; exact u64_be_recombine x

/-! ### Encoded sizes and leading bytes -/

section Sizes

variable {β : Type} [WireBytes β] [LawfulWireBytes β]

theorem size_encode_unit {α : Type} (a x : α) :
    WireBytes.size ((Codec.unit (β := β) a).encode x) = 0 :=
  LawfulWireBytes.size_empty

theorem size_encode_fail {s : Span} {α : Type} (x : α) :
    WireBytes.size ((Codec.fail (β := β) (s := s)).encode x) = 0 :=
  LawfulWireBytes.size_empty

theorem size_encode_u8 (x : UInt8) :
    WireBytes.size ((Codec.u8 (β := β)).encode x) = 1 := by
  simp [Codec.encode, Codec.u8, LawfulWireBytes.size_push, LawfulWireBytes.size_empty]

theorem size_encode_u16 (x : UInt16) :
    WireBytes.size ((Codec.u16 (β := β)).encode x) = 2 := by
  simp [Codec.encode, Codec.u16, LawfulWireBytes.size_push, LawfulWireBytes.size_empty]

theorem size_encode_u32 (x : UInt32) :
    WireBytes.size ((Codec.u32 (β := β)).encode x) = 4 := by
  simp [Codec.encode, Codec.u32, LawfulWireBytes.size_push, LawfulWireBytes.size_empty]

theorem size_encode_u64 (x : UInt64) :
    WireBytes.size ((Codec.u64 (β := β)).encode x) = 8 := by
  simp [Codec.encode, Codec.u64, Codec.u32, LawfulWireBytes.size_push, LawfulWireBytes.size_empty]

theorem size_encode_u16le (x : UInt16) :
    WireBytes.size ((Codec.u16le (β := β)).encode x) = 2 := by
  simp [Codec.encode, Codec.u16le, LawfulWireBytes.size_push, LawfulWireBytes.size_empty]

theorem size_encode_u32le (x : UInt32) :
    WireBytes.size ((Codec.u32le (β := β)).encode x) = 4 := by
  simp [Codec.encode, Codec.u32le, Codec.u16le, LawfulWireBytes.size_push,
    LawfulWireBytes.size_empty]

theorem size_encode_u64le (x : UInt64) :
    WireBytes.size ((Codec.u64le (β := β)).encode x) = 8 := by
  simp [Codec.encode, Codec.u64le, Codec.u32le, Codec.u16le, LawfulWireBytes.size_push,
    LawfulWireBytes.size_empty]

theorem size_encode_fixed {n : Nat} (x : Fixed β n) :
    WireBytes.size ((Codec.fixed n).encode x) = n := by
  simp [Codec.encode, Codec.fixed, LawfulWireBytes.empty_append, x.size_eq]

theorem size_encode_bytes {n : Nat} (x : Bytes n) :
    WireBytes.size ((Codec.bytes (β := β) n).encode x) = n := by
  simp [Codec.encode, Codec.bytes, LawfulWireBytes.empty_append, size_ofBytes, x.size_eq]

theorem size_encode_rest (x : β) :
    WireBytes.size ((Codec.rest (β := β)).encode x) = WireBytes.size x := by
  simp [Codec.encode, Codec.rest, LawfulWireBytes.empty_append]

theorem size_encode_litRest (x : ByteArray) :
    WireBytes.size ((Codec.litRest (β := β)).encode x) = x.size := by
  simp [Codec.encode, Codec.litRest, LawfulWireBytes.empty_append, size_ofBytes]

theorem size_encode_const (b : UInt8) (u : Unit) :
    WireBytes.size ((Codec.const (β := β) b).encode u) = 1 := by
  simp [Codec.encode, Codec.const, LawfulWireBytes.size_push, LawfulWireBytes.size_empty]

theorem size_encode_lenPrefixed (len : Codec β .bounded Nat) (maxLen : Nat) (x : β) :
    WireBytes.size ((Codec.lenPrefixed len maxLen).encode x) =
      WireBytes.size (len.encode (WireBytes.size x)) + WireBytes.size x := by
  simp [Codec.encode, Codec.lenPrefixed, LawfulWireBytes.size_append]

theorem size_encode_withRaw {s : Span} {α : Type} (c : Codec β s α) (x : α × β) :
    WireBytes.size ((Codec.withRaw c).encode x) = WireBytes.size x.2 := by
  simp [Codec.encode, Codec.withRaw, LawfulWireBytes.empty_append]

omit [LawfulWireBytes β] in
theorem size_encode_toEnd {α : Type} (c : Codec β .bounded α) (x : α) :
    WireBytes.size (c.toEnd.encode x) = WireBytes.size (c.encode x) := rfl

omit [LawfulWireBytes β] in
theorem size_encode_map {s : Span} {α γ : Type} (c : Codec β s α)
    (to : α → γ) (back : γ → α) (x : γ) :
    WireBytes.size ((c.map to back).encode x) = WireBytes.size (c.encode (back x)) := rfl

omit [LawfulWireBytes β] in
theorem size_encode_filterMap {s : Span} {α γ : Type} (c : Codec β s α)
    (to : α → Option γ) (back : γ → α) (x : γ) :
    WireBytes.size ((c.filterMap to back).encode x) = WireBytes.size (c.encode (back x)) := rfl

theorem size_encode_pair {s : Span} {α γ : Type}
    (a : Codec β .bounded α) {b : Codec β s γ} {Pb : γ → Prop}
    (hb : RoundTrip b Pb) {x : α × γ} (hx : Pb x.2) :
    WireBytes.size ((a ×ᶜ b).encode x) =
      WireBytes.size (a.encode x.1) + WireBytes.size (b.encode x.2) := by
  change WireBytes.size (b.put x.2 (a.encode x.1)) = _
  rw [hb.put_append hx, LawfulWireBytes.size_append]

theorem size_encode_tagged {s : Span} {τ α : Type}
    (tag : Codec β .bounded τ) (of : α → τ) {body : τ → Codec β s α} {P : α → Prop}
    {x : α} (hb : RoundTrip (body (of x)) P) (hx : P x) :
    WireBytes.size ((Codec.tagged tag of body).encode x) =
      WireBytes.size (tag.encode (of x)) + WireBytes.size ((body (of x)).encode x) := by
  change WireBytes.size ((body (of x)).put x (tag.encode (of x))) = _
  rw [hb.put_append hx, LawfulWireBytes.size_append]

theorem size_encode_trailed {s₁ s₂ : Span} {α γ : Type} (n : Nat)
    (body : Codec β s₁ α) {trailer : Codec β s₂ γ} {Pb : γ → Prop}
    (ht : RoundTrip trailer Pb) {x : α × γ} (hx : Pb x.2) :
    WireBytes.size ((Codec.trailed n body trailer).encode x) =
      WireBytes.size (body.encode x.1) + WireBytes.size (trailer.encode x.2) := by
  change WireBytes.size (trailer.put x.2 (body.encode x.1)) = _
  rw [ht.put_append hx, LawfulWireBytes.size_append]

theorem byteAt?_encode_u8 (x : UInt8) :
    WireBytes.byteAt? ((Codec.u8 (β := β)).encode x) 0 = some x := by
  simp [Codec.encode, Codec.u8, byteAt?_push, LawfulWireBytes.size_empty]

theorem byteAt?_encode_const (b : UInt8) (u : Unit) :
    WireBytes.byteAt? ((Codec.const (β := β) b).encode u) 0 = some b := by
  simp [Codec.encode, Codec.const, byteAt?_push, LawfulWireBytes.size_empty]

theorem byteAt?_encode_pair {s : Span} {α γ : Type}
    (a : Codec β .bounded α) {b : Codec β s γ} {Pb : γ → Prop}
    (hb : RoundTrip b Pb) {x : α × γ} (hx : Pb x.2)
    (hpos : 0 < WireBytes.size (a.encode x.1)) :
    WireBytes.byteAt? ((a ×ᶜ b).encode x) 0 = WireBytes.byteAt? (a.encode x.1) 0 := by
  change WireBytes.byteAt? (b.put x.2 (a.encode x.1)) 0 = _
  rw [hb.put_append hx, LawfulWireBytes.byteAt?_append, ite_eq_left hpos]

end Sizes

/-! ### Core `RoundTrip` API and combinator laws -/

namespace RoundTrip

section Basic

variable {β : Type} [WireBytes β]

/-- Restrict a round-trip proof to a stronger domain predicate. -/
theorem mono {s : Span} {α : Type} {c : Codec β s α} {P Q : α → Prop}
    (hc : RoundTrip c P) (h : ∀ {a}, Q a → P a) : RoundTrip c Q where
  put_append ha := hc.put_append (h ha)
  get_put ha := hc.get_put (h ha)

/-- Every codec satisfies `RoundTrip` on the empty domain. -/
theorem emptyDomain {s : Span} {α : Type} (c : Codec β s α) :
    RoundTrip c (fun _ => False) where
  put_append h := False.elim h
  get_put h := False.elim h

theorem get_bounded {α : Type} {c : Codec β .bounded α} {P : α → Prop}
    (hc : RoundTrip c P) {a : α} (ha : P a) (pre post : β) (stop : Nat)
    (hlo : WireBytes.size pre + WireBytes.size (c.encode a) ≤ stop)
    (hhi : stop ≤ WireBytes.size (WireBytes.append (WireBytes.append pre (c.encode a)) post)) :
    c.get (WireBytes.append (WireBytes.append pre (c.encode a)) post) (WireBytes.size pre) stop =
      some (a, WireBytes.size pre + WireBytes.size (c.encode a)) :=
  hc.get_put ha pre post stop ⟨hlo, hhi⟩

theorem get_toEnd {α : Type} {c : Codec β .toEnd α} {P : α → Prop}
    (hc : RoundTrip c P) {a : α} (ha : P a) (pre post : β) :
    c.get (WireBytes.append (WireBytes.append pre (c.encode a)) post)
      (WireBytes.size pre) (WireBytes.size pre + WireBytes.size (c.encode a)) =
      some (a, WireBytes.size pre + WireBytes.size (c.encode a)) :=
  hc.get_put ha pre post _ rfl

variable [LawfulWireBytes β]

/-- Decoding an encoded value recovers it. -/
theorem decode_encode {s : Span} {α : Type} {c : Codec β s α} {P : α → Prop}
    (hc : RoundTrip c P) {a : α} (ha : P a) : c.decode (c.encode a) = some a := by
  have h := hc.get_put ha WireBytes.empty WireBytes.empty (WireBytes.size (c.encode a))
  simp only [LawfulWireBytes.empty_append, LawfulWireBytes.append_empty,
    LawfulWireBytes.size_empty, Nat.zero_add] at h
  have hg := h (ValidStop.exact (Nat.le_refl _))
  simp [Codec.decode, hg]

/-- `getFrom` reads a bounded encoding from `pre ++ enc ++ post`. -/
theorem getFrom_bounded {α : Type} {c : Codec β .bounded α} {P : α → Prop}
    (hc : RoundTrip c P) {a : α} (ha : P a) (pre post : β) :
    c.getFrom (WireBytes.append (WireBytes.append pre (c.encode a)) post) (WireBytes.size pre) =
      some (a, WireBytes.size pre + WireBytes.size (c.encode a)) := by
  apply hc.get_bounded ha pre post
  · rw [size_mid_total]; omega
  · exact Nat.le_refl _

/-- `getFrom` reads an end-reading encoding from `pre ++ enc`. -/
theorem getFrom_toEnd {α : Type} {c : Codec β .toEnd α} {P : α → Prop}
    (hc : RoundTrip c P) {a : α} (ha : P a) (pre : β) :
    c.getFrom (WireBytes.append pre (c.encode a)) (WireBytes.size pre) =
      some (a, WireBytes.size pre + WireBytes.size (c.encode a)) := by
  have h := hc.get_toEnd ha pre WireBytes.empty
  rw [LawfulWireBytes.append_empty] at h
  simpa [Codec.getFrom, LawfulWireBytes.size_append] using h

end Basic

section Combinators

variable {β : Type} [WireBytes β] [LawfulWireBytes β]

theorem toEnd {α : Type} {c : Codec β .bounded α} {P : α → Prop}
    (hc : RoundTrip c P) : RoundTrip c.toEnd P where
  put_append ha := hc.put_append ha
  get_put {a} ha pre post stop hstop := by
    dsimp only [ValidStop] at hstop
    subst hstop
    have htot := size_mid_total pre (c.encode a) post
    have hg := hc.get_bounded ha pre post
      (WireBytes.size pre + WireBytes.size (c.encode a)) (Nat.le_refl _) (by omega)
    change (match c.get (WireBytes.append (WireBytes.append pre (c.encode a)) post)
        (WireBytes.size pre) (WireBytes.size pre + WireBytes.size (c.encode a)) with
      | some (x, pos') =>
        if pos' = WireBytes.size pre + WireBytes.size (c.encode a) then some (x, pos') else none
      | none => none) = _
    rw [hg]
    simp [Codec.encode, Codec.toEnd]

theorem unit {α : Type} (a : α) :
    RoundTrip (Codec.unit (β := β) a) (fun x => x = a) where
  put_append _ acc := by
    simp [Codec.encode, Codec.unit, LawfulWireBytes.append_empty]
  get_put {x} hx pre post stop hstop := by
    subst hx
    simp only [size_encode_unit, Nat.add_zero] at hstop ⊢
    simp [Codec.unit, hstop.1]

theorem unit_subsingleton {α : Type} [Subsingleton α] (a : α) :
    RoundTrip (Codec.unit (β := β) a) :=
  (unit a).mono fun _ => Subsingleton.elim _ _

omit [LawfulWireBytes β] in
theorem fail {s : Span} {α : Type} :
    RoundTrip (Codec.fail (β := β) (s := s) (α := α)) (fun _ => False) :=
  emptyDomain Codec.fail

omit [LawfulWireBytes β] in
theorem fail_decode {s : Span} {α : Type} (data : β) :
    (Codec.fail (β := β) (s := s) (α := α)).decode data = none := rfl

theorem u8 : RoundTrip (Codec.u8 (β := β)) where
  put_append {x} _ acc := push_eq_append_empty acc x
  get_put {x} _ pre post stop hstop := by
    have hsz := size_encode_u8 (β := β) x
    have hlt : WireBytes.size pre < stop := by
      have := hstop.1; omega
    have hb : WireBytes.byteAt?
        (WireBytes.append (WireBytes.append pre (Codec.u8.encode x)) post)
        (WireBytes.size pre) = some x := by
      rw [byteAt?_mid_zero _ _ _ (by omega), byteAt?_encode_u8]
    change (if WireBytes.size pre < stop then
        (WireBytes.byteAt? (WireBytes.append (WireBytes.append pre (Codec.u8.encode x)) post)
          (WireBytes.size pre)).map (·, WireBytes.size pre + 1)
      else none) = _
    rw [ite_eq_left hlt, hb, Option.map_some, hsz]

theorem const (byte : UInt8) : RoundTrip (Codec.const (β := β) byte) where
  put_append _ acc := push_eq_append_empty acc byte
  get_put {u} _ pre post stop hstop := by
    have hsz := size_encode_const (β := β) byte u
    have hlt : WireBytes.size pre < stop := by
      have := hstop.1; omega
    have hb : WireBytes.byteAt?
        (WireBytes.append (WireBytes.append pre ((Codec.const byte).encode u)) post)
        (WireBytes.size pre) = some byte := by
      rw [byteAt?_mid_zero _ _ _ (by omega), byteAt?_encode_const]
    change (if WireBytes.size pre < stop then
        match WireBytes.byteAt?
            (WireBytes.append (WireBytes.append pre ((Codec.const byte).encode u)) post)
            (WireBytes.size pre) with
        | some b => if b = byte then some ((), WireBytes.size pre + 1) else none
        | none => none
      else none) = _
    rw [ite_eq_left hlt, hb, hsz]
    cases u; simp

private theorem twoBytes_put (b0 b1 : UInt8) (acc : β) :
    WireBytes.push (WireBytes.push acc b0) b1 =
      WireBytes.append acc (WireBytes.push (WireBytes.push WireBytes.empty b0) b1) := by
  rw [push_eq_append_empty acc b0, push_append]

private theorem twoBytes_get (b0 b1 : UInt8) (pre post : β) :
    let mid := WireBytes.push (WireBytes.push (WireBytes.empty (β := β)) b0) b1
    let data := WireBytes.append (WireBytes.append pre mid) post
    WireBytes.byteAt? data (WireBytes.size pre) = some b0
      ∧ WireBytes.byteAt? data (WireBytes.size pre + 1) = some b1 := by
  dsimp only
  have hsz : WireBytes.size
      (WireBytes.push (WireBytes.push (WireBytes.empty (β := β)) b0) b1) = 2 := by
    simp [LawfulWireBytes.size_push, LawfulWireBytes.size_empty]
  constructor
  · rw [byteAt?_mid_zero _ _ _ (by omega)]
    simp [byteAt?_push, LawfulWireBytes.size_push, LawfulWireBytes.size_empty]
  · rw [byteAt?_mid _ _ _ (by omega)]
    simp [byteAt?_push, LawfulWireBytes.size_push, LawfulWireBytes.size_empty]

theorem u16 : RoundTrip (Codec.u16 (β := β)) where
  put_append {x} _ acc := twoBytes_put (x >>> 8).toUInt8 x.toUInt8 acc
  get_put {x} _ pre post stop hstop := by
    have hsz := size_encode_u16 (β := β) x
    have hle : WireBytes.size pre + 2 ≤ stop := by have := hstop.1; omega
    obtain ⟨hb0, hb1⟩ := twoBytes_get (x >>> 8).toUInt8 x.toUInt8 pre post
    simp only [hsz]
    change (if WireBytes.size pre + 2 ≤ stop then _ else none) = _
    rw [ite_eq_left hle]
    simp only [Codec.encode, Codec.u16, hb0, hb1, bind, Option.bind, u16_be_recombine]

theorem u16le : RoundTrip (Codec.u16le (β := β)) where
  put_append {x} _ acc := twoBytes_put x.toUInt8 (x >>> 8).toUInt8 acc
  get_put {x} _ pre post stop hstop := by
    have hsz := size_encode_u16le (β := β) x
    have hle : WireBytes.size pre + 2 ≤ stop := by have := hstop.1; omega
    obtain ⟨hb0, hb1⟩ := twoBytes_get x.toUInt8 (x >>> 8).toUInt8 pre post
    simp only [hsz]
    change (if WireBytes.size pre + 2 ≤ stop then _ else none) = _
    rw [ite_eq_left hle]
    simp only [Codec.encode, Codec.u16le, hb0, hb1, bind, Option.bind, u16_le_recombine]

theorem u32 : RoundTrip (Codec.u32 (β := β)) where
  put_append {x} _ acc := by
    change WireBytes.push (WireBytes.push (WireBytes.push
        (WireBytes.push acc (x >>> 24).toUInt8) (x >>> 16).toUInt8) (x >>> 8).toUInt8)
        x.toUInt8 = _
    rw [push_eq_append_empty acc, push_append, push_append, push_append]
    rfl
  get_put {x} _ pre post stop hstop := by
    have hsz := size_encode_u32 (β := β) x
    have hle : WireBytes.size pre + 4 ≤ stop := by have := hstop.1; omega
    let enc := (Codec.u32 (β := β)).encode x
    have hsz' : WireBytes.size enc = 4 := hsz
    have hb0 : WireBytes.byteAt? (WireBytes.append (WireBytes.append pre enc) post)
        (WireBytes.size pre) = some (x >>> 24).toUInt8 := by
      rw [byteAt?_mid_zero _ _ _ (by omega)]
      simp [enc, Codec.encode, Codec.u32, byteAt?_push, LawfulWireBytes.size_push,
        LawfulWireBytes.size_empty]
    have hb1 : WireBytes.byteAt? (WireBytes.append (WireBytes.append pre enc) post)
        (WireBytes.size pre + 1) = some (x >>> 16).toUInt8 := by
      rw [byteAt?_mid _ _ _ (by omega)]
      simp [enc, Codec.encode, Codec.u32, byteAt?_push, LawfulWireBytes.size_push,
        LawfulWireBytes.size_empty]
    have hb2 : WireBytes.byteAt? (WireBytes.append (WireBytes.append pre enc) post)
        (WireBytes.size pre + 2) = some (x >>> 8).toUInt8 := by
      rw [byteAt?_mid _ _ _ (by omega)]
      simp [enc, Codec.encode, Codec.u32, byteAt?_push, LawfulWireBytes.size_push,
        LawfulWireBytes.size_empty]
    have hb3 : WireBytes.byteAt? (WireBytes.append (WireBytes.append pre enc) post)
        (WireBytes.size pre + 3) = some x.toUInt8 := by
      rw [byteAt?_mid _ _ _ (by omega)]
      simp [enc, Codec.encode, Codec.u32, byteAt?_push, LawfulWireBytes.size_push,
        LawfulWireBytes.size_empty]
    dsimp only [enc] at hb0 hb1 hb2 hb3
    simp only [hsz]
    change (if WireBytes.size pre + 4 ≤ stop then _ else none) = _
    rw [ite_eq_left hle]
    simp only [hb0, hb1, hb2, hb3, bind, Option.bind, u32_be_recombine]

private theorem twoHalves {α γ : Type} {half : Codec β .bounded α}
    (hh : RoundTrip half) (fst snd : γ → α) (join : α → α → γ)
    (hinv : ∀ x, join (fst x) (snd x) = x) :
    RoundTrip (s := .bounded)
      { put := fun x acc => half.put (snd x) (half.put (fst x) acc)
        get := fun data pos stop => do
          let (a, pos) ← half.get data pos stop
          let (b, pos) ← half.get data pos stop
          some (join a b, pos) } where
  put_append {x} _ acc :=
    seq_put_append (hh.put_append trivial) (hh.put_append trivial) acc
  get_put {x} _ pre post stop hstop := by
    have henc : half.put (snd x) (half.put (fst x) WireBytes.empty) =
        WireBytes.append (half.encode (fst x)) (half.encode (snd x)) :=
      hh.put_append trivial (half.encode (fst x))
    dsimp only [Codec.encode] at hstop ⊢
    rw [henc] at hstop ⊢
    obtain ⟨hg1, hg2⟩ := seq_get hh hh trivial trivial pre post stop hstop
    simp only [bind, Option.bind, hg1, hg2, hinv, LawfulWireBytes.size_append, Nat.add_assoc]

theorem u64 : RoundTrip (Codec.u64 (β := β)) :=
  twoHalves u32 (fun (x : UInt64) => (x >>> 32).toUInt32) UInt64.toUInt32
    (fun hi lo => hi.toUInt64 <<< 32 ||| lo.toUInt64) u64_be_recombine

theorem u32le : RoundTrip (Codec.u32le (β := β)) :=
  twoHalves u16le UInt32.toUInt16 (fun x => (x >>> 16).toUInt16)
    (fun lo hi => lo.toUInt32 ||| hi.toUInt32 <<< 16) u32_le_recombine

theorem u64le : RoundTrip (Codec.u64le (β := β)) :=
  twoHalves u32le UInt64.toUInt32 (fun x => (x >>> 32).toUInt32)
    (fun lo hi => lo.toUInt64 ||| hi.toUInt64 <<< 32) u64_le_recombine

theorem fixed (n : Nat) : RoundTrip (Codec.fixed (β := β) n) where
  put_append {x} _ acc := by
    simp [Codec.encode, Codec.fixed, LawfulWireBytes.empty_append]
  get_put {x} _ pre post stop hstop := by
    have henc : (Codec.fixed n).encode x = x.data :=
      LawfulWireBytes.empty_append x.data
    rw [henc] at hstop ⊢
    have hle : WireBytes.size pre + n ≤ stop := by
      have := hstop.1; rw [x.size_eq] at this; exact this
    have htot : WireBytes.size pre + n ≤
        WireBytes.size (WireBytes.append (WireBytes.append pre x.data) post) :=
      Nat.le_trans hle hstop.2
    have hsl : WireBytes.slice (WireBytes.append (WireBytes.append pre x.data) post)
        (WireBytes.size pre) (WireBytes.size pre + n) = x.data := by
      simpa only [x.size_eq] using slice_mid pre x.data post
    simp [Codec.fixed, Fixed.slice?, Fixed.of?, hle, htot, hsl, x.size_eq]

theorem bytes (n : Nat) : RoundTrip (Codec.bytes (β := β) n) where
  put_append {x} _ acc := by
    simp [Codec.encode, Codec.bytes, LawfulWireBytes.empty_append]
  get_put {x} _ pre post stop hstop := by
    have henc : (Codec.bytes (β := β) n).encode x = WireBytes.ofBytes x.data :=
      LawfulWireBytes.empty_append _
    have hsz : WireBytes.size (WireBytes.ofBytes (β := β) x.data) = n := by
      rw [size_ofBytes, x.size_eq]
    rw [henc] at hstop ⊢
    have hle : WireBytes.size pre + n ≤ stop := by
      have := hstop.1; rw [hsz] at this; exact this
    have htot : WireBytes.size pre + n ≤
        WireBytes.size (WireBytes.append (WireBytes.append pre (WireBytes.ofBytes x.data)) post) :=
      Nat.le_trans hle hstop.2
    have hsl : WireBytes.slice
        (WireBytes.append (WireBytes.append pre (WireBytes.ofBytes x.data)) post)
        (WireBytes.size pre) (WireBytes.size pre + n) = WireBytes.ofBytes x.data := by
      simpa only [hsz] using slice_mid pre (WireBytes.ofBytes (β := β) x.data) post
    simp [Codec.bytes, hle, htot, hsl, LawfulWireBytes.toBytes?_ofBytes,
      Bytes.ofByteArray?, x.size_eq, hsz]

theorem rest : RoundTrip (Codec.rest (β := β)) where
  put_append {x} _ acc := by
    simp [Codec.encode, Codec.rest, LawfulWireBytes.empty_append]
  get_put {x} _ pre post stop hstop := by
    dsimp only [ValidStop] at hstop
    subst hstop
    have henc : (Codec.rest (β := β)).encode x = x := LawfulWireBytes.empty_append x
    rw [henc]
    have htot := size_mid_total pre x post
    simp [Codec.rest, htot, slice_mid]

theorem litRest : RoundTrip (Codec.litRest (β := β)) where
  put_append {x} _ acc := by
    simp [Codec.encode, Codec.litRest, LawfulWireBytes.empty_append]
  get_put {x} _ pre post stop hstop := by
    dsimp only [ValidStop] at hstop
    subst hstop
    have henc : (Codec.litRest (β := β)).encode x = WireBytes.ofBytes x :=
      LawfulWireBytes.empty_append _
    rw [henc]
    have htot := size_mid_total pre (WireBytes.ofBytes (β := β) x) post
    simp [Codec.litRest, htot, slice_mid, LawfulWireBytes.toBytes?_ofBytes]

theorem lenPrefixed {len : Codec β .bounded Nat} {Plen : Nat → Prop}
    (hlen : RoundTrip len Plen) (maxLen : Nat) :
    RoundTrip (Codec.lenPrefixed len maxLen)
      (fun x => Plen (WireBytes.size x) ∧ WireBytes.size x ≤ maxLen) where
  put_append {x} hx acc := by
    change WireBytes.append (len.put (WireBytes.size x) acc) x =
      WireBytes.append acc (WireBytes.append (len.encode (WireBytes.size x)) x)
    rw [hlen.put_append hx.1, LawfulWireBytes.append_assoc]
  get_put {x} hx pre post stop hstop := by
    let el := len.encode (WireBytes.size x)
    have henc : (Codec.lenPrefixed len maxLen).encode x = WireBytes.append el x := rfl
    rw [henc] at hstop ⊢
    have hsz := LawfulWireBytes.size_append el x
    have hlo : WireBytes.size pre + WireBytes.size el + WireBytes.size x ≤ stop := by
      have := hstop.1; omega
    have hhi : stop ≤ WireBytes.size
        (WireBytes.append (WireBytes.append pre (WireBytes.append el x)) post) := hstop.2
    have hgl := hlen.get_bounded hx.1 pre (WireBytes.append x post) stop
      (show WireBytes.size pre + WireBytes.size el ≤ stop by omega)
      (by rwa [← mid_split_left])
    rw [← mid_split_left] at hgl
    have hsl : WireBytes.slice
        (WireBytes.append (WireBytes.append pre (WireBytes.append el x)) post)
        (WireBytes.size pre + WireBytes.size el)
        (WireBytes.size pre + WireBytes.size el + WireBytes.size x) = x := by
      rw [mid_split_right, ← LawfulWireBytes.size_append pre el]
      exact slice_mid (WireBytes.append pre el) x post
    have hgl' : len.get (WireBytes.append (WireBytes.append pre (WireBytes.append el x)) post)
        (WireBytes.size pre) stop =
        some (WireBytes.size x, WireBytes.size pre + WireBytes.size el) := hgl
    simp [Codec.lenPrefixed, hgl', hx.2, hlo, Nat.le_trans hlo hhi, hsl, hsz, ← Nat.add_assoc,
      guard]

theorem pair {s : Span} {α γ : Type} {a : Codec β .bounded α} {b : Codec β s γ}
    {Pa : α → Prop} {Pb : γ → Prop}
    (ha : RoundTrip a Pa) (hb : RoundTrip b Pb) :
    RoundTrip (a ×ᶜ b) (fun x => Pa x.1 ∧ Pb x.2) where
  put_append {x} hx acc :=
    seq_put_append (ha.put_append hx.1) (hb.put_append hx.2) acc
  get_put {x} hx pre post stop hstop := by
    have henc : (a ×ᶜ b).encode x = WireBytes.append (a.encode x.1) (b.encode x.2) :=
      hb.put_append hx.2 (a.encode x.1)
    rw [henc] at hstop ⊢
    obtain ⟨hg1, hg2⟩ := seq_get ha hb hx.1 hx.2 pre post stop hstop
    simp [Codec.pair, hg1, hg2, LawfulWireBytes.size_append, Nat.add_assoc]

omit [LawfulWireBytes β] in
theorem map {s : Span} {α γ : Type} {c : Codec β s α} {P : α → Prop} {Q : γ → Prop}
    (hc : RoundTrip c P) (to : α → γ) (back : γ → α)
    (hback : ∀ {y}, Q y → P (back y)) (hinv : ∀ {y}, Q y → to (back y) = y) :
    RoundTrip (c.map to back) Q where
  put_append hy := hc.put_append (hback hy)
  get_put {y} hy pre post stop hstop := by
    have hg := hc.get_put (hback hy) pre post stop hstop
    change (c.get _ _ _).map _ = _
    simp only [Codec.encode, Codec.map] at hg ⊢
    rw [hg, Option.map_some, hinv hy]

omit [LawfulWireBytes β] in
theorem filterMap {s : Span} {α γ : Type} {c : Codec β s α} {P : α → Prop} {Q : γ → Prop}
    (hc : RoundTrip c P) (to : α → Option γ) (back : γ → α)
    (hback : ∀ {y}, Q y → P (back y)) (hinv : ∀ {y}, Q y → to (back y) = some y) :
    RoundTrip (c.filterMap to back) Q where
  put_append hy := hc.put_append (hback hy)
  get_put {y} hy pre post stop hstop := by
    have hg := hc.get_put (hback hy) pre post stop hstop
    change (match c.get _ _ _ with | some (x, pos') => (to x).map (·, pos') | none => none) = _
    simp only [Codec.encode, Codec.filterMap] at hg ⊢
    rw [hg]
    dsimp only
    rw [hinv hy, Option.map_some]

/-- `withRaw` round-trips for any raw slice that `c` decodes back to `x.1`,
including non-canonical encodings. -/
theorem withRaw_of_get {s : Span} {α : Type} (c : Codec β s α) :
    RoundTrip (Codec.withRaw c) (fun x =>
      ∀ (pre post : β) (stop : Nat),
        let data := WireBytes.append (WireBytes.append pre x.2) post
        let endPos := WireBytes.size pre + WireBytes.size x.2
        ValidStop s endPos stop (WireBytes.size data) →
        c.get data (WireBytes.size pre) stop = some (x.1, endPos)) where
  put_append {x} _ acc := by
    simp [Codec.encode, Codec.withRaw, LawfulWireBytes.empty_append]
  get_put {x} hx pre post stop hstop := by
    have henc : (Codec.withRaw c).encode x = x.2 := LawfulWireBytes.empty_append x.2
    rw [henc] at hstop ⊢
    simp [Codec.withRaw, hx pre post stop hstop, slice_mid]

theorem withRaw {s : Span} {α : Type} {c : Codec β s α} {P : α → Prop}
    (hc : RoundTrip c P) :
    RoundTrip (Codec.withRaw c) (fun x => P x.1 ∧ x.2 = c.encode x.1) :=
  (withRaw_of_get c).mono fun ⟨hp, hraw⟩ pre post stop hstop => by
    rw [hraw] at hstop ⊢
    exact hc.get_put hp pre post stop hstop

omit [LawfulWireBytes β] in
theorem case {s : Span} {α γ : Type} {c : Codec β s γ} {P : γ → Prop}
    (hc : RoundTrip c P) (wrap : γ → α) (unwrap? : α → Option γ) :
    RoundTrip (Codec.case c wrap unwrap?)
      (fun x => ∃ y, unwrap? x = some y ∧ P y ∧ wrap y = x) where
  put_append {x} hx acc := by
    rcases hx with ⟨y, hu, hy, _⟩
    simp only [Codec.encode, Codec.case, hu]
    exact hc.put_append hy acc
  get_put {x} hx pre post stop hstop := by
    rcases hx with ⟨y, hu, hy, hw⟩
    have henc : (Codec.case c wrap unwrap?).encode x = c.encode y := by
      simp [Codec.encode, Codec.case, hu]
    rw [henc] at hstop ⊢
    simp [Codec.case, hc.get_put hy pre post stop hstop, hw]

theorem tagged {s : Span} {τ α : Type}
    {tag : Codec β .bounded τ} {of : α → τ} {body : τ → Codec β s α}
    {Ptag : τ → Prop} {Pbody : τ → α → Prop} {P : α → Prop}
    (htag : RoundTrip tag Ptag)
    (hbody : ∀ t, RoundTrip (body t) (Pbody t))
    (hPtag : ∀ {a}, P a → Ptag (of a))
    (hPbody : ∀ {a}, P a → Pbody (of a) a) :
    RoundTrip (Codec.tagged tag of body) P where
  put_append {a} ha acc :=
    seq_put_append (htag.put_append (hPtag ha)) ((hbody (of a)).put_append (hPbody ha)) acc
  get_put {a} ha pre post stop hstop := by
    have henc : (Codec.tagged tag of body).encode a =
        WireBytes.append (tag.encode (of a)) ((body (of a)).encode a) :=
      (hbody (of a)).put_append (hPbody ha) (tag.encode (of a))
    rw [henc] at hstop ⊢
    obtain ⟨hg1, hg2⟩ :=
      seq_get htag (hbody (of a)) (hPtag ha) (hPbody ha) pre post stop hstop
    simp [Codec.tagged, hg1, hg2, LawfulWireBytes.size_append, Nat.add_assoc]

theorem dispatch {s : Span} {α : Type}
    {of : α → UInt8} {body : UInt8 → Codec β s α}
    {Pbody : UInt8 → α → Prop} {P : α → Prop}
    (hbody : ∀ b, RoundTrip (body b) (Pbody b))
    (hPbody : ∀ {a}, P a → Pbody (of a) a)
    (hpos : ∀ {a}, P a → 0 < WireBytes.size ((body (of a)).encode a))
    (hhead : ∀ {a}, P a → WireBytes.byteAt? ((body (of a)).encode a) 0 = some (of a)) :
    RoundTrip (Codec.dispatch of body) P where
  put_append {a} ha := (hbody (of a)).put_append (hPbody ha)
  get_put {a} ha pre post stop hstop := by
    have henc : (Codec.dispatch of body).encode a = (body (of a)).encode a := rfl
    rw [henc] at hstop ⊢
    have hlt : WireBytes.size pre < stop := by
      have := hstop.end_le; have := hpos ha; omega
    have hb : WireBytes.byteAt?
        (WireBytes.append (WireBytes.append pre ((body (of a)).encode a)) post)
        (WireBytes.size pre) = some (of a) := by
      rw [byteAt?_mid_zero _ _ _ (hpos ha), hhead ha]
    simp [Codec.dispatch, hlt, hb, (hbody (of a)).get_put (hPbody ha) pre post stop hstop]

theorem trailed {s₁ s₂ : Span} {α γ : Type} (n : Nat)
    {body : Codec β s₁ α} {trailer : Codec β s₂ γ}
    {Pa : α → Prop} {Pb : γ → Prop}
    (hbody : RoundTrip body Pa) (htrailer : RoundTrip trailer Pb)
    (htsize : ∀ {y}, Pb y → WireBytes.size (trailer.encode y) = n) :
    RoundTrip (Codec.trailed n body trailer) (fun x => Pa x.1 ∧ Pb x.2) where
  put_append {x} hx acc :=
    seq_put_append (hbody.put_append hx.1) (htrailer.put_append hx.2) acc
  get_put {x} hx pre post stop hstop := by
    dsimp only [ValidStop] at hstop
    subst hstop
    let e1 := body.encode x.1
    let e2 := trailer.encode x.2
    have henc : (Codec.trailed n body trailer).encode x = WireBytes.append e1 e2 :=
      htrailer.put_append hx.2 e1
    rw [henc]
    have hsz := LawfulWireBytes.size_append e1 e2
    have he2 : WireBytes.size e2 = n := htsize hx.2
    have htot := size_mid_total pre (WireBytes.append e1 e2) post
    let split := WireBytes.size pre + WireBytes.size e1
    let endPos := WireBytes.size pre + WireBytes.size (WireBytes.append e1 e2)
    have hle : WireBytes.size pre + n ≤ endPos := by omega
    have hsplit : endPos - n = split := by omega
    have hend : split + WireBytes.size e2 = endPos := by omega
    have hg1 : body.get (WireBytes.append (WireBytes.append pre (WireBytes.append e1 e2)) post)
        (WireBytes.size pre) split = some (x.1, split) := by
      have h := hbody.get_put hx.1 pre (WireBytes.append e2 post) split
        (ValidStop.exact (by
          rw [← mid_split_left]
          exact Nat.le_trans (show WireBytes.size pre + WireBytes.size e1 ≤ _ by omega)
            (Nat.le_of_eq htot.symm)))
      rwa [← mid_split_left] at h
    have hg2 : trailer.get (WireBytes.append (WireBytes.append pre (WireBytes.append e1 e2)) post)
        split endPos = some (x.2, endPos) := by
      have h := htrailer.get_put hx.2 (WireBytes.append pre e1) post endPos (by
        rw [← mid_split_right, LawfulWireBytes.size_append pre e1,
          show WireBytes.size pre + WireBytes.size e1 + WireBytes.size e2 = endPos from hend]
        exact ValidStop.exact (Nat.le_trans (by omega) (Nat.le_of_eq htot.symm)))
      rw [← mid_split_right, LawfulWireBytes.size_append pre e1] at h
      rwa [show WireBytes.size pre + WireBytes.size e1 + WireBytes.size e2 = endPos from hend] at h
    change (Codec.trailed n body trailer).get
        (WireBytes.append (WireBytes.append pre (WireBytes.append e1 e2)) post)
        (WireBytes.size pre) endPos = some (x, endPos)
    simp only [Codec.trailed, hle, ↓reduceIte, hsplit, hg1, hg2]

/-! ### Repeated elements -/

private theorem push_append_toArray {α : Type} (acc : Array α) (x : α) (xs : List α) :
    acc.push x ++ xs.toArray = acc ++ (x :: xs).toArray := by
  apply Array.toList_inj.mp; simp

private def putList {α : Type} (elem : Codec β .bounded α) (xs : List α) (acc : β) : β :=
  xs.foldl (fun acc x => elem.put x acc) acc

private theorem putList_append {α : Type} {elem : Codec β .bounded α} {P : α → Prop}
    (helem : RoundTrip elem P) :
    ∀ (xs : List α), (∀ x ∈ xs, P x) → ∀ acc,
      putList elem xs acc = WireBytes.append acc (putList elem xs WireBytes.empty)
  | [], _, acc => by simp [putList, LawfulWireBytes.append_empty]
  | x :: xs, hxs, acc => by
    have hx : P x := hxs x List.mem_cons_self
    have hrest : ∀ y ∈ xs, P y := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    change putList elem xs (elem.put x acc) =
      WireBytes.append acc (putList elem xs (elem.put x WireBytes.empty))
    exact seq_put_append (helem.put_append hx) (putList_append helem xs hrest) acc

private theorem putList_cons_empty {α : Type} {elem : Codec β .bounded α} {P : α → Prop}
    (helem : RoundTrip elem P) (x : α) (xs : List α) (hrest : ∀ y ∈ xs, P y) :
    putList elem (x :: xs) WireBytes.empty =
      WireBytes.append (elem.encode x) (putList elem xs WireBytes.empty) :=
  putList_append helem xs hrest (elem.encode x)

private theorem length_le_size_putList {α : Type} {elem : Codec β .bounded α} {P : α → Prop}
    (helem : RoundTrip elem P) (hpos : ∀ {x}, P x → 0 < WireBytes.size (elem.encode x)) :
    ∀ (xs : List α), (∀ x ∈ xs, P x) →
      xs.length ≤ WireBytes.size (putList elem xs WireBytes.empty)
  | [], _ => Nat.zero_le _
  | x :: xs, hxs => by
    have hx : P x := hxs x List.mem_cons_self
    have hrest : ∀ y ∈ xs, P y := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    rw [putList_cons_empty helem x xs hrest, LawfulWireBytes.size_append, List.length_cons]
    have := hpos hx
    have := length_le_size_putList helem hpos xs hrest
    omega

private theorem untilEnd_go {α : Type} {elem : Codec β .bounded α} {P : α → Prop}
    (helem : RoundTrip elem P) (hpos : ∀ {x}, P x → 0 < WireBytes.size (elem.encode x)) :
    ∀ (rem : Nat) (xs : List α), xs.length ≤ rem → (∀ x ∈ xs, P x) →
      ∀ (pre post : β) (acc : Array α),
        let enc := putList elem xs WireBytes.empty
        let stop := WireBytes.size pre + WireBytes.size enc
        Codec.untilEnd.go elem (WireBytes.append (WireBytes.append pre enc) post)
            stop rem (WireBytes.size pre) acc =
          some (acc ++ xs.toArray, stop)
  | rem, [], _, _, pre, post, acc => by
    have hsz : WireBytes.size (putList elem [] (WireBytes.empty (β := β))) = 0 :=
      LawfulWireBytes.size_empty
    cases rem <;> simp [Codec.untilEnd.go, hsz]
  | 0, _ :: _, hlen, _, _, _, _ => by simp at hlen
  | rem + 1, x :: xs, hlen, hxs, pre, post, acc => by
    dsimp only
    have hx : P x := hxs x List.mem_cons_self
    have hrest : ∀ y ∈ xs, P y := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    rw [putList_cons_empty helem x xs hrest]
    let ex := elem.encode x
    let er := putList elem xs WireBytes.empty
    have hsz := LawfulWireBytes.size_append ex er
    have htot := size_mid_total pre (WireBytes.append ex er) post
    have hpx : 0 < WireBytes.size ex := hpos hx
    let stop := WireBytes.size pre + WireBytes.size (WireBytes.append ex er)
    have hne : WireBytes.size pre ≠ stop := by omega
    have hgx : elem.get (WireBytes.append (WireBytes.append pre (WireBytes.append ex er)) post)
        (WireBytes.size pre) stop = some (x, WireBytes.size pre + WireBytes.size ex) := by
      have h := helem.get_bounded hx pre (WireBytes.append er post) stop
        (show WireBytes.size pre + WireBytes.size ex ≤ stop by omega)
        (by rw [← mid_split_left]; exact Nat.le_trans (by omega) (Nat.le_of_eq htot.symm))
      rwa [← mid_split_left] at h
    have ih : Codec.untilEnd.go elem
        (WireBytes.append (WireBytes.append pre (WireBytes.append ex er)) post)
        stop rem (WireBytes.size pre + WireBytes.size ex) (acc.push x) =
        some (acc.push x ++ xs.toArray, stop) := by
      have h := untilEnd_go helem hpos rem xs (by simp at hlen; omega) hrest
        (WireBytes.append pre ex) post (acc.push x)
      dsimp only at h
      rwa [← mid_split_right, LawfulWireBytes.size_append pre ex,
        show WireBytes.size pre + WireBytes.size ex + WireBytes.size er = stop by omega] at h
    change Codec.untilEnd.go elem
        (WireBytes.append (WireBytes.append pre (WireBytes.append ex er)) post)
        stop (rem + 1) (WireBytes.size pre) acc = some (acc ++ (x :: xs).toArray, stop)
    simp only [Codec.untilEnd.go, hne, ↓reduceIte, hgx, ih, push_append_toArray]

theorem untilEnd {α : Type} (max : Nat) {elem : Codec β .bounded α} {P : α → Prop}
    (helem : RoundTrip elem P) (hpos : ∀ {x}, P x → 0 < WireBytes.size (elem.encode x)) :
    RoundTrip (Codec.untilEnd max elem) (fun xs => xs.size ≤ max ∧ ∀ x ∈ xs, P x) where
  put_append {xs} hxs acc := by
    change xs.foldl (fun acc x => elem.put x acc) acc =
      WireBytes.append acc (xs.foldl (fun acc x => elem.put x acc) WireBytes.empty)
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact putList_append helem xs.toList (fun x hx => hxs.2 x (Array.mem_toList_iff.mp hx)) acc
  get_put {xs} hxs pre post stop hstop := by
    dsimp only [ValidStop] at hstop
    subst hstop
    have henc : (Codec.untilEnd max elem).encode xs = putList elem xs.toList WireBytes.empty := by
      change xs.foldl _ _ = _; rw [← Array.foldl_toList]; rfl
    rw [henc]
    have hg := untilEnd_go helem hpos max xs.toList (by simpa using hxs.1)
      (fun x hx => hxs.2 x (Array.mem_toList_iff.mp hx)) pre post #[]
    simpa [Codec.untilEnd] using hg

private theorem capped_ofArray?_items {cap : Nat} {α : Type} (xs : BoundedArray cap α) :
    BoundedArray.ofArray? xs.items = some xs := by
  cases xs; simp [BoundedArray.ofArray?, *]

theorem untilEndBounded {α : Type} (cap : Nat) {elem : Codec β .bounded α} {P : α → Prop}
    (helem : RoundTrip elem P) (hpos : ∀ {x}, P x → 0 < WireBytes.size (elem.encode x)) :
    RoundTrip (Codec.untilEndBounded cap elem) (fun xs => ∀ x ∈ xs.items, P x) :=
  (untilEnd cap helem hpos).filterMap BoundedArray.ofArray? (·.items)
    (fun {xs} hxs => ⟨xs.size_le, hxs⟩) (fun {xs} _ => capped_ofArray?_items xs)

private theorem replicate_go {α : Type} {elem : Codec β .bounded α} {P : α → Prop}
    (helem : RoundTrip elem P) :
    ∀ (xs : List α), (∀ x ∈ xs, P x) →
      ∀ (pre post : β) (stop : Nat) (acc : Array α),
        let enc := putList elem xs WireBytes.empty
        let data := WireBytes.append (WireBytes.append pre enc) post
        WireBytes.size pre + WireBytes.size enc ≤ stop →
        stop ≤ WireBytes.size data →
        Codec.replicate.go elem data stop xs.length (WireBytes.size pre) acc =
          some (acc ++ xs.toArray, WireBytes.size pre + WireBytes.size enc)
  | [], _, pre, post, stop, acc, _, _ => by
    have hsz : WireBytes.size (putList elem [] (WireBytes.empty (β := β))) = 0 :=
      LawfulWireBytes.size_empty
    simp [Codec.replicate.go, hsz]
  | x :: xs, hxs, pre, post, stop, acc, hlo, hhi => by
    have hx : P x := hxs x List.mem_cons_self
    have hrest : ∀ y ∈ xs, P y := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    rw [putList_cons_empty helem x xs hrest] at hlo hhi ⊢
    let ex := elem.encode x
    let er := putList elem xs WireBytes.empty
    have hsz := LawfulWireBytes.size_append ex er
    have hlo' : WireBytes.size pre + WireBytes.size (WireBytes.append ex er) ≤ stop := hlo
    have hhi' : stop ≤ WireBytes.size
        (WireBytes.append (WireBytes.append pre (WireBytes.append ex er)) post) := hhi
    have hgx : elem.get (WireBytes.append (WireBytes.append pre (WireBytes.append ex er)) post)
        (WireBytes.size pre) stop = some (x, WireBytes.size pre + WireBytes.size ex) := by
      have h := helem.get_bounded hx pre (WireBytes.append er post) stop
        (show WireBytes.size pre + WireBytes.size ex ≤ stop by omega)
        (by rwa [← mid_split_left])
      rwa [← mid_split_left] at h
    have ih : Codec.replicate.go elem
        (WireBytes.append (WireBytes.append pre (WireBytes.append ex er)) post)
        stop xs.length (WireBytes.size pre + WireBytes.size ex) (acc.push x) =
        some (acc.push x ++ xs.toArray,
          WireBytes.size pre + WireBytes.size ex + WireBytes.size er) := by
      have h := replicate_go helem xs hrest (WireBytes.append pre ex) post stop (acc.push x)
        (by
          rw [LawfulWireBytes.size_append]
          exact show WireBytes.size pre + WireBytes.size ex + WireBytes.size er ≤ stop by omega)
        (by rwa [← mid_split_right])
      rwa [← mid_split_right, LawfulWireBytes.size_append pre ex] at h
    change Codec.replicate.go elem
        (WireBytes.append (WireBytes.append pre (WireBytes.append ex er)) post)
        stop (xs.length + 1) (WireBytes.size pre) acc =
        some (acc ++ (x :: xs).toArray,
          WireBytes.size pre + WireBytes.size (WireBytes.append ex er))
    simp only [Codec.replicate.go, hgx, ih, hsz, Nat.add_assoc, push_append_toArray]

theorem replicate {α : Type} (n : Nat) {elem : Codec β .bounded α} {P : α → Prop}
    (helem : RoundTrip elem P) :
    RoundTrip (Codec.replicate n elem) (fun xs => xs.size = n ∧ ∀ x ∈ xs, P x) where
  put_append {xs} hxs acc := by
    have hext : xs.extract 0 n = xs := by
      rw [← hxs.1]; exact Array.extract_eq_self_of_le (Nat.le_refl _)
    change (xs.extract 0 n).foldl _ acc =
      WireBytes.append acc ((xs.extract 0 n).foldl _ WireBytes.empty)
    rw [hext, ← Array.foldl_toList, ← Array.foldl_toList]
    exact putList_append helem xs.toList (fun x hx => hxs.2 x (Array.mem_toList_iff.mp hx)) acc
  get_put {xs} hxs pre post stop hstop := by
    have hext : xs.extract 0 n = xs := by
      rw [← hxs.1]; exact Array.extract_eq_self_of_le (Nat.le_refl _)
    have henc : (Codec.replicate n elem).encode xs = putList elem xs.toList WireBytes.empty := by
      change (xs.extract 0 n).foldl _ _ = _; rw [hext, ← Array.foldl_toList]; rfl
    rw [henc] at hstop ⊢
    have hlen : xs.toList.length = n := by simpa using hxs.1
    have hg := replicate_go helem xs.toList
      (fun x hx => hxs.2 x (Array.mem_toList_iff.mp hx)) pre post stop
      (Array.emptyWithCapacity (min n (stop - WireBytes.size pre))) hstop.1 hstop.2
    rw [hlen] at hg
    simpa [Codec.replicate, Array.emptyWithCapacity_eq] using hg

theorem array {α : Type} {count : Codec β .bounded Nat} {elem : Codec β .bounded α}
    {Pcount : Nat → Prop} {P : α → Prop}
    (hcount : RoundTrip count Pcount) (helem : RoundTrip elem P)
    (hpos : ∀ {x}, P x → 0 < WireBytes.size (elem.encode x)) :
    RoundTrip (Codec.array count elem) (fun xs => Pcount xs.size ∧ ∀ x ∈ xs, P x) where
  put_append {xs} hxs acc := by
    have hmem : ∀ x ∈ xs.toList, P x := fun x hx => hxs.2 x (Array.mem_toList_iff.mp hx)
    change xs.foldl _ (count.put xs.size acc) =
      WireBytes.append acc (xs.foldl _ (count.put xs.size WireBytes.empty))
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact seq_put_append (hcount.put_append hxs.1) (putList_append helem xs.toList hmem) acc
  get_put {xs} hxs pre post stop hstop := by
    have hmem : ∀ x ∈ xs.toList, P x := fun x hx => hxs.2 x (Array.mem_toList_iff.mp hx)
    have hrep : RoundTrip (Codec.replicate xs.size elem)
        (fun ys => ys.size = xs.size ∧ ∀ y ∈ ys, P y) := replicate xs.size helem
    have hrepEnc : (Codec.replicate xs.size elem).encode xs =
        putList elem xs.toList WireBytes.empty := by
      have hext : xs.extract 0 xs.size = xs :=
        Array.extract_eq_self_of_le (Nat.le_refl _)
      change (xs.extract 0 xs.size).foldl _ _ = _
      rw [hext, ← Array.foldl_toList]; rfl
    have henc : (Codec.array count elem).encode xs =
        WireBytes.append (count.encode xs.size) ((Codec.replicate xs.size elem).encode xs) := by
      rw [hrepEnc]
      change xs.foldl _ (count.encode xs.size) = _
      rw [← Array.foldl_toList]
      exact putList_append helem xs.toList hmem (count.encode xs.size)
    rw [henc] at hstop ⊢
    obtain ⟨hg1, hg2⟩ := seq_get hcount hrep hxs.1 ⟨rfl, hxs.2⟩ pre post stop hstop
    have hwidth : xs.size ≤ WireBytes.size ((Codec.replicate xs.size elem).encode xs) := by
      rw [hrepEnc]
      simpa using length_le_size_putList helem hpos xs.toList hmem
    have hsz := LawfulWireBytes.size_append
      (count.encode xs.size) ((Codec.replicate xs.size elem).encode xs)
    have hfit : xs.size ≤ stop - (WireBytes.size pre + WireBytes.size (count.encode xs.size)) := by
      have := hstop.1; omega
    simp [Codec.array, hg1, hfit, hg2, hsz, Nat.add_assoc]

theorem bounded {α : Type} (cap : Nat) {count : Codec β .bounded Nat} {elem : Codec β .bounded α}
    {Pcount : Nat → Prop} {P : α → Prop}
    (hcount : RoundTrip count Pcount) (helem : RoundTrip elem P)
    (hpos : ∀ {x}, P x → 0 < WireBytes.size (elem.encode x)) :
    RoundTrip (Codec.bounded cap count elem)
      (fun xs => Pcount xs.items.size ∧ ∀ x ∈ xs.items, P x) := by
  have hchecked : RoundTrip (count.filterMap (fun n => if n ≤ cap then some n else none) id)
      (fun n => Pcount n ∧ n ≤ cap) :=
    hcount.filterMap _ id (fun h => h.1) (fun h => by simp [h.2])
  exact (array hchecked helem hpos).filterMap BoundedArray.ofArray? (·.items)
    (fun {xs} hxs => ⟨⟨hxs.1, xs.size_le⟩, hxs.2⟩) (fun {xs} _ => capped_ofArray?_items xs)

private theorem decodePrefix_go {α : Type} {elem : Codec β .bounded α} {P : α → Prop}
    (helem : RoundTrip elem P) (hpos : ∀ {x}, P x → 0 < WireBytes.size (elem.encode x)) :
    ∀ (rem : Nat) (xs : List α), (∀ x ∈ xs, P x) →
      ∀ (pre : β) (acc : Array α),
        let enc := putList elem xs WireBytes.empty
        let data := WireBytes.append pre enc
        Codec.decodePrefix.go elem data (WireBytes.size data) rem (WireBytes.size pre) acc =
          acc ++ (xs.take rem).toArray
  | 0, _, _, _, acc => by simp [Codec.decodePrefix.go]
  | rem + 1, [], _, pre, acc => by
    have hsz : WireBytes.size (putList elem [] (WireBytes.empty (β := β))) = 0 :=
      LawfulWireBytes.size_empty
    simp [Codec.decodePrefix.go, LawfulWireBytes.size_append, hsz]
  | rem + 1, x :: xs, hxs, pre, acc => by
    dsimp only
    have hx : P x := hxs x List.mem_cons_self
    have hrest : ∀ y ∈ xs, P y := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    rw [putList_cons_empty helem x xs hrest]
    let ex := elem.encode x
    let er := putList elem xs WireBytes.empty
    have hpx : 0 < WireBytes.size ex := hpos hx
    have hdata : WireBytes.append pre (WireBytes.append ex er) =
        WireBytes.append (WireBytes.append pre ex) er :=
      (LawfulWireBytes.append_assoc pre ex er).symm
    let data := WireBytes.append (WireBytes.append pre ex) er
    have htot : WireBytes.size data =
        WireBytes.size pre + WireBytes.size ex + WireBytes.size er := size_mid_total pre ex er
    have hnotge : ¬ WireBytes.size pre ≥ WireBytes.size data := by omega
    have hgx : elem.get data (WireBytes.size pre) (WireBytes.size data) =
        some (x, WireBytes.size pre + WireBytes.size ex) :=
      helem.get_bounded hx pre er (WireBytes.size data)
        (show WireBytes.size pre + WireBytes.size ex ≤ WireBytes.size data by omega)
        (Nat.le_refl _)
    have hgt : WireBytes.size pre + WireBytes.size ex > WireBytes.size pre := by omega
    have ih : Codec.decodePrefix.go elem data (WireBytes.size data) rem
        (WireBytes.size pre + WireBytes.size ex) (acc.push x) =
        acc.push x ++ (xs.take rem).toArray := by
      have h := decodePrefix_go helem hpos rem xs hrest (WireBytes.append pre ex) (acc.push x)
      dsimp only at h
      rwa [LawfulWireBytes.size_append pre ex] at h
    rw [hdata]
    change Codec.decodePrefix.go elem data (WireBytes.size data) (rem + 1)
        (WireBytes.size pre) acc = acc ++ ((x :: xs).take (rem + 1)).toArray
    simp only [Codec.decodePrefix.go, hnotge, ↓reduceIte, hgx, hgt, ih, List.take_succ_cons,
      push_append_toArray]

/-- `decodePrefix` returns at most `cap` encoded elements, truncating the rest. -/
theorem decodePrefix_encode {α : Type} (cap max : Nat) {elem : Codec β .bounded α} {P : α → Prop}
    (helem : RoundTrip elem P) (hpos : ∀ {x}, P x → 0 < WireBytes.size (elem.encode x))
    {xs : Array α} (hxs : ∀ x ∈ xs, P x) :
    Codec.decodePrefix cap elem ((Codec.untilEnd max elem).encode xs) = BoundedArray.truncate xs := by
  have henc : (Codec.untilEnd max elem).encode xs = putList elem xs.toList WireBytes.empty := by
    change xs.foldl _ _ = _; rw [← Array.foldl_toList]; rfl
  have hg := decodePrefix_go helem hpos cap xs.toList
    (fun x hx => hxs x (Array.mem_toList_iff.mp hx)) WireBytes.empty #[]
  dsimp only at hg
  rw [LawfulWireBytes.empty_append, LawfulWireBytes.size_empty, Array.empty_append] at hg
  simp only [Codec.decodePrefix, henc, hg, BoundedArray.truncate, BoundedArray.mk.injEq]
  apply Array.toList_inj.mp
  simp [List.take_take]

/-- `decodePrefix` recovers every value encoded by `untilEndBounded`. -/
theorem decodePrefix_encode_capped {α : Type} (cap : Nat) {elem : Codec β .bounded α}
    {P : α → Prop} (helem : RoundTrip elem P)
    (hpos : ∀ {x}, P x → 0 < WireBytes.size (elem.encode x))
    {xs : BoundedArray cap α} (hxs : ∀ x ∈ xs.items, P x) :
    Codec.decodePrefix cap elem ((Codec.untilEndBounded cap elem).encode xs) = xs := by
  change Codec.decodePrefix cap elem ((Codec.untilEnd cap elem).encode xs.items) = xs
  rw [decodePrefix_encode cap cap helem hpos hxs]
  rcases xs with ⟨items, hle⟩
  simp only [BoundedArray.truncate, BoundedArray.mk.injEq]
  have hlen : items.toList.length ≤ cap := by rwa [Array.length_toList]
  apply Array.toList_inj.mp
  simp [List.take_of_length_le hlen]

end Combinators

end RoundTrip

/-! ### Canonical `Wire` instances from `Tox.Base.Codec` -/

/-- Canonical `Wire` format that round-trips on every value of `α`. -/
class LawfulWire (β : Type) (α : Type) {s : Span} [WireBytes β] [Wire β α s] : Prop where
  roundTrip : RoundTrip (Wire.codec (β := β) (α := α))

section WireInstances

variable {β : Type} [WireBytes β] [LawfulWireBytes β]

theorem wire_decode_encode {α : Type} {s : Span} [Wire β α s] [LawfulWire β α] (a : α) :
    Wire.decode (β := β) (Wire.encode (β := β) a) = some a :=
  LawfulWire.roundTrip.decode_encode trivial

instance : LawfulWire β UInt8 := ⟨RoundTrip.u8⟩
instance : LawfulWire β UInt16 := ⟨RoundTrip.u16⟩
instance : LawfulWire β UInt32 := ⟨RoundTrip.u32⟩
instance : LawfulWire β UInt64 := ⟨RoundTrip.u64⟩
instance {n : Nat} : LawfulWire β (Fixed β n) := ⟨RoundTrip.fixed n⟩
instance {n : Nat} : LawfulWire β (Bytes n) := ⟨RoundTrip.bytes n⟩
instance {α γ : Type} {s : Span} [Wire β α .bounded] [Wire β γ s]
    [LawfulWire β α] [LawfulWire β γ] : LawfulWire β (α × γ) :=
  ⟨(LawfulWire.roundTrip.pair LawfulWire.roundTrip).mono fun _ => ⟨trivial, trivial⟩⟩

end WireInstances

end Proof.CodecLaws
