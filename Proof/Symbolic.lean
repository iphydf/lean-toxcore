import Proof.Laws

/-!
Self-contained symbolic wire bytes and Dolev-Yao `Primitives` instance.

Each element of `SymBytes` is either a literal octet `SymByte.lit b` or byte
index `i` of an atomic cryptographic term `SymByte.atom a i`. Flattening to
`List SymByte` keeps `append`, `slice`, `size`, `byteAt?`, associativity,
mid-term slicing, and literal coalescing as direct `List` theorems with no
normalisation invariants.

The byte index has type `Nat` so `Atom` and `SymByte` stay non-dependent inside
their mutual block. `ofAtom` only emits indices below `a.wireLen`, and `asAtom?`
checks exact equality with `ofAtom a`.

`atomDecEq` and `listDecEq` use `withPtrEqDecEq` (logically identical to its
continuation). `listDecEq` also remembers the previous equal atom pair across
continuation bytes, and `byteHash` hashes an atom deeply only at index 0. This
avoids exponential traversal of nested atoms during executable tests.

Ed25519-to-X25519 conversion maps `signBoxSecret k` to `SymKey.signBox k` and
`signBoxPublic` of `Atom.signPub k` to `Atom.pub (SymKey.signBox k)`, so no
separate box-public-key constructor is needed.
-/

namespace Proof

open Tox Tox.Crypto

/-! ### Symbolic secret keys and commutative Diffie-Hellman -/

inductive SymKey where
  /-- Honest fresh key name. -/
  | fresh (id : Nat)
  /-- Adversary-generated fresh key name. -/
  | adv (id : Nat)
  /-- Key derived from an `Entropy` seed and draw index. -/
  | derived (seed : SymKey) (idx : Nat)
  /-- X25519 secret converted from an Ed25519 seed. -/
  | signBox (seed : SymKey)
  /-- Diffie-Hellman shared key (built canonically via `SymKey.mkDh`). -/
  | dh (a b : SymKey)
  /-- Raw X25519 shared key, built with `SymKey.mkX25519`. -/
  | x25519 (a b : SymKey)
  /-- One 32-byte half of an initial Noise chaining key. -/
  | noiseInit (b : Bytes 64) (half : Bool)
  /-- One output of Noise MixKey. -/
  | noiseMix (ck0 ck1 dh : SymKey) (which : Fin 3)
  /-- One output of Noise Split. -/
  | noiseSplit (ck0 ck1 : SymKey) (which : Bool)
  deriving DecidableEq, Hashable, Repr

namespace SymKey

private theorem bytes_ext {n : Nat} {a b : Bytes n} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

def tag : SymKey → Nat
  | .fresh _ => 0
  | .adv _ => 1
  | .derived _ _ => 2
  | .signBox _ => 3
  | .dh _ _ => 4
  | .x25519 _ _ => 5
  | .noiseInit _ _ => 6
  | .noiseMix _ _ _ _ => 7
  | .noiseSplit _ _ _ => 8

def cmp : SymKey → SymKey → Ordering
  | .fresh i, .fresh j => compare i j
  | .adv i, .adv j => compare i j
  | .derived s1 i1, .derived s2 i2 => (cmp s1 s2).then (compare i1 i2)
  | .signBox s1, .signBox s2 => cmp s1 s2
  | .dh a1 b1, .dh a2 b2 => (cmp a1 a2).then (cmp b1 b2)
  | .x25519 a1 b1, .x25519 a2 b2 => (cmp a1 a2).then (cmp b1 b2)
  | .noiseInit b1 h1, .noiseInit b2 h2 => (compare b1.data b2.data).then (compare h1 h2)
  | .noiseMix a1 b1 d1 w1, .noiseMix a2 b2 d2 w2 =>
    (cmp a1 a2).then ((cmp b1 b2).then ((cmp d1 d2).then (compare w1.val w2.val)))
  | .noiseSplit a1 b1 w1, .noiseSplit a2 b2 w2 =>
    (cmp a1 a2).then ((cmp b1 b2).then (compare w1 w2))
  | x, y => compare x.tag y.tag

instance : Ord SymKey := ⟨cmp⟩

private theorem cmp_of_tag_ne {a b : SymKey} (h : a.tag ≠ b.tag) :
    cmp a b = compare a.tag b.tag := by
  cases a <;> cases b <;> first | (exfalso; exact h rfl) | rfl

theorem cmp_swap (a b : SymKey) : cmp b a = (cmp a b).swap := by
  by_cases ht : a.tag = b.tag
  · cases a <;> cases b <;> (try cases ht)
    · dsimp only [cmp]; exact Std.OrientedCmp.eq_swap
    · dsimp only [cmp]; exact Std.OrientedCmp.eq_swap
    · rename_i s1 i1 s2 i2
      simp only [cmp, Ordering.swap_then]
      rw [cmp_swap s1 s2, Std.OrientedCmp.eq_swap (cmp := compare) (a := i2) (b := i1)]
    · rename_i s1 s2
      exact cmp_swap s1 s2
    · rename_i a1 b1 a2 b2
      simp only [cmp, Ordering.swap_then]
      rw [cmp_swap a1 a2, cmp_swap b1 b2]
    · rename_i a1 b1 a2 b2
      simp only [cmp, Ordering.swap_then]
      rw [cmp_swap a1 a2, cmp_swap b1 b2]
    · rename_i b1 h1 b2 h2
      simp only [cmp, Ordering.swap_then]
      rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := b2.data) (b := b1.data),
        Std.OrientedCmp.eq_swap (cmp := compare) (a := h2) (b := h1)]
    · rename_i a1 b1 d1 w1 a2 b2 d2 w2
      simp only [cmp, Ordering.swap_then]
      rw [cmp_swap a1 a2, cmp_swap b1 b2, cmp_swap d1 d2,
        Std.OrientedCmp.eq_swap (cmp := compare) (a := w2.val) (b := w1.val)]
    · rename_i a1 b1 w1 a2 b2 w2
      simp only [cmp, Ordering.swap_then]
      rw [cmp_swap a1 a2, cmp_swap b1 b2,
        Std.OrientedCmp.eq_swap (cmp := compare) (a := w2) (b := w1)]
  · rw [cmp_of_tag_ne (Ne.symm ht), cmp_of_tag_ne ht]
    exact Std.OrientedCmp.eq_swap
termination_by sizeOf a

theorem cmp_eq_iff (a b : SymKey) : cmp a b = .eq ↔ a = b := by
  by_cases ht : a.tag = b.tag
  · cases a <;> cases b <;> (try cases ht)
    · simp [cmp]
    · simp [cmp]
    · rename_i s1 i1 s2 i2
      simp [cmp, cmp_eq_iff s1 s2]
    · rename_i s1 s2
      simp [cmp, cmp_eq_iff s1 s2]
    · rename_i a1 b1 a2 b2
      simp [cmp, cmp_eq_iff a1 a2, cmp_eq_iff b1 b2]
    · rename_i a1 b1 a2 b2
      simp [cmp, cmp_eq_iff a1 a2, cmp_eq_iff b1 b2]
    · rename_i b1 h1 b2 h2
      simp only [cmp, Ordering.then_eq_eq, SymKey.noiseInit.injEq]
      exact ⟨fun ⟨hb, hh⟩ =>
          ⟨bytes_ext (Std.LawfulEqCmp.eq_of_compare hb), Std.LawfulEqCmp.eq_of_compare hh⟩,
        fun ⟨hb, hh⟩ => by subst hb hh; exact ⟨Std.ReflCmp.compare_self, Std.ReflCmp.compare_self⟩⟩
    · rename_i a1 b1 d1 w1 a2 b2 d2 w2
      simp [cmp, cmp_eq_iff a1 a2, cmp_eq_iff b1 b2, cmp_eq_iff d1 d2]
    · rename_i a1 b1 w1 a2 b2 w2
      simp [cmp, cmp_eq_iff a1 a2, cmp_eq_iff b1 b2]
  · rw [cmp_of_tag_ne ht]
    exact ⟨fun h => absurd (Std.LawfulEqCmp.eq_of_compare h) ht,
      fun h => absurd (congrArg tag h) ht⟩
termination_by sizeOf a

private theorem cmp_tag_le {a b : SymKey} (h : (cmp a b).isLE = true) : a.tag ≤ b.tag := by
  by_cases ht : a.tag = b.tag
  · omega
  · rw [cmp_of_tag_ne ht] at h
    exact nat_le_of_compare_isLE h

theorem cmp_isLE_trans (a b c : SymKey)
    (h1 : (cmp a b).isLE = true) (h2 : (cmp b c).isLE = true) :
    (cmp a c).isLE = true := by
  have ht1 := cmp_tag_le h1
  have ht2 := cmp_tag_le h2
  by_cases hlt : a.tag < c.tag
  · rw [cmp_of_tag_ne (by omega)]
    exact nat_compare_isLE_of_le (by omega)
  · have htab : a.tag = b.tag := by omega
    have htbc : b.tag = c.tag := by omega
    cases a <;> cases b <;> (try cases htab) <;> cases c <;> (try cases htbc)
    · exact Std.TransCmp.isLE_trans (cmp := compare) h1 h2
    · exact Std.TransCmp.isLE_trans (cmp := compare) h1 h2
    · exact cmp_then_isLE_trans (cmp_swap _ _) (cmp_eq_iff _ _).mp (cmp_eq_iff _ _).mp
        (cmp_eq_iff _ _).mp (cmp_isLE_trans _ _ _)
        (Std.TransCmp.isLE_trans (cmp := compare)) h1 h2
    · rename_i s1 s2 s3
      exact cmp_isLE_trans s1 s2 s3 h1 h2
    · exact cmp_then_isLE_trans (cmp_swap _ _) (cmp_eq_iff _ _).mp (cmp_eq_iff _ _).mp
        (cmp_eq_iff _ _).mp (cmp_isLE_trans _ _ _) (cmp_isLE_trans _ _ _) h1 h2
    · exact cmp_then_isLE_trans (cmp_swap _ _) (cmp_eq_iff _ _).mp (cmp_eq_iff _ _).mp
        (cmp_eq_iff _ _).mp (cmp_isLE_trans _ _ _) (cmp_isLE_trans _ _ _) h1 h2
    · exact ord_then_isLE_trans (α := ByteArray)
        (Std.TransCmp.isLE_trans (cmp := compare)) h1 h2
    · exact cmp_then_isLE_trans (cmp_swap _ _) (cmp_eq_iff _ _).mp (cmp_eq_iff _ _).mp
        (cmp_eq_iff _ _).mp (cmp_isLE_trans _ _ _)
        (cmp_then_isLE_trans (cmp_swap _ _) (cmp_eq_iff _ _).mp (cmp_eq_iff _ _).mp
          (cmp_eq_iff _ _).mp (cmp_isLE_trans _ _ _)
          (cmp_then_isLE_trans (cmp_swap _ _) (cmp_eq_iff _ _).mp (cmp_eq_iff _ _).mp
            (cmp_eq_iff _ _).mp (cmp_isLE_trans _ _ _)
            (Std.TransCmp.isLE_trans (cmp := compare)))) h1 h2
    · exact cmp_then_isLE_trans (cmp_swap _ _) (cmp_eq_iff _ _).mp (cmp_eq_iff _ _).mp
        (cmp_eq_iff _ _).mp (cmp_isLE_trans _ _ _)
        (cmp_then_isLE_trans (cmp_swap _ _) (cmp_eq_iff _ _).mp (cmp_eq_iff _ _).mp
          (cmp_eq_iff _ _).mp (cmp_isLE_trans _ _ _)
          (Std.TransCmp.isLE_trans (cmp := compare))) h1 h2
termination_by sizeOf a

instance : Std.TransOrd SymKey where
  eq_swap {a b} := cmp_swap b a
  isLE_trans {a b c} := cmp_isLE_trans a b c

instance : Std.LawfulEqOrd SymKey where
  compare_self {a} := (cmp_eq_iff a a).mpr rfl
  eq_of_compare {a b} := (cmp_eq_iff a b).mp

/-- Canonical unordered Diffie-Hellman key. -/
def mkDh (a b : SymKey) : SymKey :=
  match cmp a b with
  | .gt => .dh b a
  | _ => .dh a b

theorem mkDh_comm (a b : SymKey) : mkDh a b = mkDh b a := by
  unfold mkDh
  rw [cmp_swap a b]
  cases h : cmp a b with
  | lt => rfl
  | gt => rfl
  | eq =>
    have := (cmp_eq_iff a b).mp h
    subst this; rfl

theorem mkDh_eq_iff {a b c d : SymKey} :
    mkDh a b = mkDh c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    unfold mkDh at h
    split at h <;> split at h <;> cases h <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mkDh_comm a b

theorem mkDh_tag (a b : SymKey) : (mkDh a b).tag = 4 := by
  unfold mkDh; cases cmp a b <;> rfl

theorem mkDh_ne_of_tag_ne {a b k : SymKey} (h : k.tag ≠ 4) : mkDh a b ≠ k :=
  fun he => h (by rw [← he, mkDh_tag])

theorem mkDh_ne_fresh (a b : SymKey) (i : Nat) : mkDh a b ≠ .fresh i :=
  mkDh_ne_of_tag_ne (by simp [tag])

theorem mkDh_ne_adv (a b : SymKey) (i : Nat) : mkDh a b ≠ .adv i :=
  mkDh_ne_of_tag_ne (by simp [tag])

theorem mkDh_ne_derived (a b s : SymKey) (i : Nat) : mkDh a b ≠ .derived s i :=
  mkDh_ne_of_tag_ne (by simp [tag])

theorem mkDh_ne_signBox (a b s : SymKey) : mkDh a b ≠ .signBox s :=
  mkDh_ne_of_tag_ne (by simp [tag])

theorem mkDh_ne_x25519 (a b c d : SymKey) : mkDh a b ≠ .x25519 c d :=
  mkDh_ne_of_tag_ne (by simp [tag])

theorem mkDh_ne_noiseInit (a b : SymKey) (bs : Bytes 64) (half : Bool) :
    mkDh a b ≠ .noiseInit bs half :=
  mkDh_ne_of_tag_ne (by simp [tag])

theorem mkDh_ne_noiseMix (a b ck0 ck1 dh : SymKey) (which : Fin 3) :
    mkDh a b ≠ .noiseMix ck0 ck1 dh which :=
  mkDh_ne_of_tag_ne (by simp [tag])

theorem mkDh_ne_noiseSplit (a b ck0 ck1 : SymKey) (which : Bool) :
    mkDh a b ≠ .noiseSplit ck0 ck1 which :=
  mkDh_ne_of_tag_ne (by simp [tag])

/-- Canonical unordered raw X25519 key, separate from `mkDh`. -/
def mkX25519 (a b : SymKey) : SymKey :=
  match cmp a b with
  | .gt => .x25519 b a
  | _ => .x25519 a b

theorem mkX25519_comm (a b : SymKey) : mkX25519 a b = mkX25519 b a := by
  unfold mkX25519
  rw [cmp_swap a b]
  cases h : cmp a b with
  | lt => rfl
  | gt => rfl
  | eq =>
    have := (cmp_eq_iff a b).mp h
    subst this; rfl

theorem mkX25519_eq_iff {a b c d : SymKey} :
    mkX25519 a b = mkX25519 c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    unfold mkX25519 at h
    split at h <;> split at h <;> cases h <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mkX25519_comm a b

theorem mkX25519_tag (a b : SymKey) : (mkX25519 a b).tag = 5 := by
  unfold mkX25519; cases cmp a b <;> rfl

theorem mkX25519_ne_of_tag_ne {a b k : SymKey} (h : k.tag ≠ 5) : mkX25519 a b ≠ k :=
  fun he => h (by rw [← he, mkX25519_tag])

theorem mkDh_ne_mkX25519 (a b c d : SymKey) : mkDh a b ≠ mkX25519 c d :=
  mkDh_ne_of_tag_ne (by rw [mkX25519_tag]; decide)

theorem mkX25519_ne_mkDh (a b c d : SymKey) : mkX25519 a b ≠ mkDh c d :=
  (mkDh_ne_mkX25519 c d a b).symm

theorem mkX25519_ne_fresh (a b : SymKey) (i : Nat) : mkX25519 a b ≠ .fresh i :=
  mkX25519_ne_of_tag_ne (by simp [tag])

theorem mkX25519_ne_adv (a b : SymKey) (i : Nat) : mkX25519 a b ≠ .adv i :=
  mkX25519_ne_of_tag_ne (by simp [tag])

theorem mkX25519_ne_derived (a b s : SymKey) (i : Nat) : mkX25519 a b ≠ .derived s i :=
  mkX25519_ne_of_tag_ne (by simp [tag])

theorem mkX25519_ne_signBox (a b s : SymKey) : mkX25519 a b ≠ .signBox s :=
  mkX25519_ne_of_tag_ne (by simp [tag])

theorem mkX25519_ne_dh (a b c d : SymKey) : mkX25519 a b ≠ .dh c d :=
  mkX25519_ne_of_tag_ne (by simp [tag])

theorem mkX25519_ne_noiseInit (a b : SymKey) (bs : Bytes 64) (half : Bool) :
    mkX25519 a b ≠ .noiseInit bs half :=
  mkX25519_ne_of_tag_ne (by simp [tag])

theorem mkX25519_ne_noiseMix (a b ck0 ck1 dh : SymKey) (which : Fin 3) :
    mkX25519 a b ≠ .noiseMix ck0 ck1 dh which :=
  mkX25519_ne_of_tag_ne (by simp [tag])

theorem mkX25519_ne_noiseSplit (a b ck0 ck1 : SymKey) (which : Bool) :
    mkX25519 a b ≠ .noiseSplit ck0 ck1 which :=
  mkX25519_ne_of_tag_ne (by simp [tag])

end SymKey

/-! ### Symbolic atoms and bytes -/

mutual
  /-- Atomic cryptographic output of a fixed nominal wire length. -/
  inductive Atom where
    | pub (k : SymKey)
    | signPub (k : SymKey)
    | seal (k : SymKey) (nonce : List SymByte) (plain : List SymByte)
    | sha256 (msg : List SymByte)
    | sha512 (msg : List SymByte)
    | sign (k : SymKey) (msg : List SymByte)
    | mac (k : SymKey) (msg : List SymByte)
    | nonce (seed : SymKey) (idx : Nat) (off : Fin nonceMod)
    /-- Non-zero offset added to a mixed 24-byte nonce so `nonceAdd` acts
    modulo 2^192 on every 24-byte symbolic value. -/
    | nonceShift (base : List SymByte) (off : Fin nonceMod)
    | aead (k : SymKey) (ad : List SymByte) (plain : List SymByte)
    | xchacha (k : SymKey) (nonce : List SymByte) (plain : List SymByte)
    | blake2b (msg : List SymByte)

  /-- One symbolic byte: a literal octet or byte `i` of an `Atom`. -/
  inductive SymByte where
    | lit (b : UInt8)
    | atom (a : Atom) (i : Nat)
end

abbrev SymBytes := List SymByte

def Atom.tag : Atom → Nat
  | .pub _ => 0
  | .signPub _ => 1
  | .seal _ _ _ => 2
  | .sha256 _ => 3
  | .sha512 _ => 4
  | .sign _ _ => 5
  | .mac _ _ => 6
  | .nonce _ _ _ => 7
  | .nonceShift _ _ => 8
  | .aead _ _ _ => 9
  | .xchacha _ _ _ => 10
  | .blake2b _ => 11

def Atom.wireLen : Atom → Nat
  | .pub _ => 32
  | .signPub _ => 32
  | .seal _ _ plain => plain.length + macSize
  | .sha256 _ => 32
  | .sha512 _ => 64
  | .sign _ _ => 64
  | .mac _ _ => 32
  | .nonce _ _ _ => 24
  | .nonceShift _ _ => 24
  | .aead _ _ plain => plain.length + macSize
  | .xchacha _ _ plain => plain.length + macSize
  | .blake2b _ => 64

theorem Atom.wireLen_pos (a : Atom) : 0 < a.wireLen := by
  cases a <;> simp [Atom.wireLen, macSize]

/-! ### Equality, hashing, and ordering -/

private structure EqAtomPair where
  left : Atom
  right : Atom
  eq : left = right

mutual
  def atomDecEq (a b : Atom) : Decidable (a = b) :=
    withPtrEqDecEq a b fun _ =>
      if ht : a.tag = b.tag then
        match a, b, ht with
        | .pub k1, .pub k2, _ =>
          match decEq k1 k2 with
          | isTrue h => isTrue (h ▸ rfl)
          | isFalse h => isFalse (by intro he; cases he; exact h rfl)
        | .signPub k1, .signPub k2, _ =>
          match decEq k1 k2 with
          | isTrue h => isTrue (h ▸ rfl)
          | isFalse h => isFalse (by intro he; cases he; exact h rfl)
        | .seal k1 n1 p1, .seal k2 n2 p2, _ =>
          match decEq k1 k2 with
          | isFalse hk => isFalse (by intro he; cases he; exact hk rfl)
          | isTrue hk =>
            match listDecEqRun none n1 n2 with
            | isFalse hn => isFalse (by intro he; cases he; exact hn rfl)
            | isTrue hn =>
              match listDecEqRun none p1 p2 with
              | isTrue hp => isTrue (by subst hk hn hp; rfl)
              | isFalse hp => isFalse (by intro he; cases he; exact hp rfl)
        | .sha256 m1, .sha256 m2, _ =>
          match listDecEqRun none m1 m2 with
          | isTrue h => isTrue (h ▸ rfl)
          | isFalse h => isFalse (by intro he; cases he; exact h rfl)
        | .sha512 m1, .sha512 m2, _ =>
          match listDecEqRun none m1 m2 with
          | isTrue h => isTrue (h ▸ rfl)
          | isFalse h => isFalse (by intro he; cases he; exact h rfl)
        | .sign k1 m1, .sign k2 m2, _ =>
          match decEq k1 k2 with
          | isFalse hk => isFalse (by intro he; cases he; exact hk rfl)
          | isTrue hk =>
            match listDecEqRun none m1 m2 with
            | isTrue hm => isTrue (by subst hk hm; rfl)
            | isFalse hm => isFalse (by intro he; cases he; exact hm rfl)
        | .mac k1 m1, .mac k2 m2, _ =>
          match decEq k1 k2 with
          | isFalse hk => isFalse (by intro he; cases he; exact hk rfl)
          | isTrue hk =>
            match listDecEqRun none m1 m2 with
            | isTrue hm => isTrue (by subst hk hm; rfl)
            | isFalse hm => isFalse (by intro he; cases he; exact hm rfl)
        | .nonce s1 i1 o1, .nonce s2 i2 o2, _ =>
          match decEq s1 s2, decEq i1 i2, decEq o1 o2 with
          | isTrue hs, isTrue hi, isTrue ho => isTrue (by subst hs hi ho; rfl)
          | isFalse hs, _, _ => isFalse (by intro he; cases he; exact hs rfl)
          | _, isFalse hi, _ => isFalse (by intro he; cases he; exact hi rfl)
          | _, _, isFalse ho => isFalse (by intro he; cases he; exact ho rfl)
        | .nonceShift b1 o1, .nonceShift b2 o2, _ =>
          match decEq o1 o2 with
          | isFalse ho => isFalse (by intro he; cases he; exact ho rfl)
          | isTrue ho =>
            match listDecEqRun none b1 b2 with
            | isTrue hb => isTrue (by subst hb ho; rfl)
            | isFalse hb => isFalse (by intro he; cases he; exact hb rfl)
        | .aead k1 d1 p1, .aead k2 d2 p2, _ =>
          match decEq k1 k2 with
          | isFalse hk => isFalse (by intro he; cases he; exact hk rfl)
          | isTrue hk =>
            match listDecEqRun none d1 d2 with
            | isFalse hd => isFalse (by intro he; cases he; exact hd rfl)
            | isTrue hd =>
              match listDecEqRun none p1 p2 with
              | isTrue hp => isTrue (by subst hk hd hp; rfl)
              | isFalse hp => isFalse (by intro he; cases he; exact hp rfl)
        | .xchacha k1 n1 p1, .xchacha k2 n2 p2, _ =>
          match decEq k1 k2 with
          | isFalse hk => isFalse (by intro he; cases he; exact hk rfl)
          | isTrue hk =>
            match listDecEqRun none n1 n2 with
            | isFalse hn => isFalse (by intro he; cases he; exact hn rfl)
            | isTrue hn =>
              match listDecEqRun none p1 p2 with
              | isTrue hp => isTrue (by subst hk hn hp; rfl)
              | isFalse hp => isFalse (by intro he; cases he; exact hp rfl)
        | .blake2b m1, .blake2b m2, _ =>
          match listDecEqRun none m1 m2 with
          | isTrue h => isTrue (h ▸ rfl)
          | isFalse h => isFalse (by intro he; cases he; exact h rfl)
      else isFalse (fun he => ht (congrArg Atom.tag he))
  termination_by sizeOf a

  private def listDecEqRun (prev : Option EqAtomPair) (a b : List SymByte) :
      Decidable (a = b) :=
    withPtrEqDecEq a b fun _ =>
      match a, b with
      | [], [] => isTrue rfl
      | .lit x :: xs, .lit y :: ys =>
        match decEq x y with
        | isFalse hx => isFalse (by intro he; cases he; exact hx rfl)
        | isTrue hx =>
          match listDecEqRun none xs ys with
          | isTrue hxs => isTrue (by subst hx hxs; rfl)
          | isFalse hxs => isFalse (by intro he; cases he; exact hxs rfl)
      | .atom a1 i1 :: xs, .atom a2 i2 :: ys =>
        match decEq i1 i2 with
        | isFalse hi => isFalse (by intro he; cases he; exact hi rfl)
        | isTrue hi =>
          let da : Decidable (a1 = a2) :=
            withPtrEqDecEq a1 a2 fun _ =>
              match prev with
              | some ⟨p1, p2, hp⟩ =>
                if i1 != 0 then
                  match atomDecEq a1 p1 with
                  | isTrue h1 =>
                    have _ : sizeOf p2 = sizeOf a1 := by rw [← hp, ← h1]
                    match atomDecEq p2 a2 with
                    | isTrue h2 => isTrue (h1.trans (hp.trans h2))
                    | isFalse h2 => isFalse (fun he => h2 (hp.symm.trans (h1.symm.trans he)))
                  | isFalse _ => atomDecEq a1 a2
                else atomDecEq a1 a2
              | none => atomDecEq a1 a2
          match da with
          | isFalse ha => isFalse (by intro he; cases he; exact ha rfl)
          | isTrue ha =>
            match listDecEqRun (some ⟨a1, a2, ha⟩) xs ys with
            | isTrue hxs => isTrue (by subst ha hi hxs; rfl)
            | isFalse hxs => isFalse (by intro he; cases he; exact hxs rfl)
      | .lit _ :: _, .atom _ _ :: _ | .atom _ _ :: _, .lit _ :: _
      | [], _ :: _ | _ :: _, [] => isFalse (by intro he; cases he)
  termination_by sizeOf a
end

def byteDecEq (a b : SymByte) : Decidable (a = b) :=
  match a, b with
  | .lit x, .lit y =>
    match decEq x y with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .atom a1 i1, .atom a2 i2 =>
    match decEq i1 i2 with
    | isFalse hi => isFalse (by intro he; cases he; exact hi rfl)
    | isTrue hi =>
      match atomDecEq a1 a2 with
      | isTrue ha => isTrue (by subst ha hi; rfl)
      | isFalse ha => isFalse (by intro he; cases he; exact ha rfl)
  | .lit _, .atom _ _ | .atom _ _, .lit _ => isFalse (by intro he; cases he)

def listDecEq (a b : List SymByte) : Decidable (a = b) :=
  listDecEqRun none a b

private def decKeyBytes (k k' : SymKey) (a b : SymBytes) : Decidable (k = k' ∧ a = b) :=
  match decEq k k' with
  | isFalse hk => isFalse (fun h => hk h.1)
  | isTrue hk =>
    match listDecEq a b with
    | isTrue hab => isTrue ⟨hk, hab⟩
    | isFalse hab => isFalse (fun h => hab h.2)

instance : DecidableEq Atom := atomDecEq
instance : DecidableEq SymByte := byteDecEq

mutual
  def atomHash : Atom → UInt64
    | .pub k => mixHash 0 (hash k)
    | .signPub k => mixHash 1 (hash k)
    | .seal k n p => mixHash 2 (mixHash (hash k) (mixHash (listHash n) (listHash p)))
    | .sha256 m => mixHash 3 (listHash m)
    | .sha512 m => mixHash 4 (listHash m)
    | .sign k m => mixHash 5 (mixHash (hash k) (listHash m))
    | .mac k m => mixHash 6 (mixHash (hash k) (listHash m))
    | .nonce s i o => mixHash 7 (mixHash (hash s) (mixHash (hash i) (hash o.val)))
    | .nonceShift b o => mixHash 8 (mixHash (listHash b) (hash o.val))
    | .aead k d p => mixHash 9 (mixHash (hash k) (mixHash (listHash d) (listHash p)))
    | .xchacha k n p => mixHash 10 (mixHash (hash k) (mixHash (listHash n) (listHash p)))
    | .blake2b m => mixHash 11 (listHash m)
  termination_by a => sizeOf a

  def byteHash : SymByte → UInt64
    | .lit b => mixHash 0 (hash b)
    | .atom a 0 => mixHash 1 (atomHash a)
    | .atom a (i + 1) => mixHash 2 (mixHash (hash a.tag) (hash (i + 1)))
  termination_by b => sizeOf b

  def listHash : List SymByte → UInt64
    | [] => 7
    | x :: xs => mixHash (byteHash x) (listHash xs)
  termination_by xs => sizeOf xs
end

instance : Hashable Atom := ⟨atomHash⟩
instance : Hashable SymByte := ⟨byteHash⟩

mutual
  def atomCmp (a b : Atom) : Ordering :=
    if a = b then .eq
    else
      match a, b with
      | .pub k1, .pub k2 => SymKey.cmp k1 k2
      | .signPub k1, .signPub k2 => SymKey.cmp k1 k2
      | .seal k1 n1 p1, .seal k2 n2 p2 =>
        ((SymKey.cmp k1 k2).then (listCmp n1 n2)).then (listCmp p1 p2)
      | .sha256 m1, .sha256 m2 => listCmp m1 m2
      | .sha512 m1, .sha512 m2 => listCmp m1 m2
      | .sign k1 m1, .sign k2 m2 => (SymKey.cmp k1 k2).then (listCmp m1 m2)
      | .mac k1 m1, .mac k2 m2 => (SymKey.cmp k1 k2).then (listCmp m1 m2)
      | .nonce s1 i1 o1, .nonce s2 i2 o2 =>
        ((SymKey.cmp s1 s2).then (compare i1 i2)).then (compare o1.val o2.val)
      | .nonceShift b1 o1, .nonceShift b2 o2 =>
        (listCmp b1 b2).then (compare o1.val o2.val)
      | .aead k1 d1 p1, .aead k2 d2 p2 =>
        ((SymKey.cmp k1 k2).then (listCmp d1 d2)).then (listCmp p1 p2)
      | .xchacha k1 n1 p1, .xchacha k2 n2 p2 =>
        ((SymKey.cmp k1 k2).then (listCmp n1 n2)).then (listCmp p1 p2)
      | .blake2b m1, .blake2b m2 => listCmp m1 m2
      | x, y => compare x.tag y.tag
  termination_by sizeOf a

  def byteCmp (a b : SymByte) : Ordering :=
    match a, b with
    | .lit x, .lit y => compare x y
    | .lit _, .atom _ _ => .lt
    | .atom _ _, .lit _ => .gt
    | .atom a1 i1, .atom a2 i2 => (atomCmp a1 a2).then (compare i1 i2)
  termination_by sizeOf a

  def listCmp (a b : List SymByte) : Ordering :=
    if @decide (a = b) (listDecEq a b) then .eq
    else
      match a, b with
      | [], [] => .eq
      | [], _ :: _ => .lt
      | _ :: _, [] => .gt
      | x :: xs, y :: ys => (byteCmp x y).then (listCmp xs ys)
  termination_by sizeOf a
end

instance : Ord Atom := ⟨atomCmp⟩
instance : Ord SymByte := ⟨byteCmp⟩

private theorem atomCmp_of_tag_ne {a b : Atom} (h : a.tag ≠ b.tag) :
    atomCmp a b = compare a.tag b.tag := by
  have hne : a ≠ b := fun he => h (congrArg Atom.tag he)
  rw [atomCmp.eq_def, ite_eq_right hne]
  cases a <;> cases b <;> first | (exfalso; exact h rfl) | rfl

private theorem atomCmp_tag_le {a b : Atom} (h : (atomCmp a b).isLE = true) :
    a.tag ≤ b.tag := by
  by_cases ht : a.tag = b.tag
  · omega
  · rw [atomCmp_of_tag_ne ht] at h
    exact nat_le_of_compare_isLE h

private theorem nat_compare_swap (i j : Nat) : compare j i = (compare i j).swap :=
  Std.OrientedCmp.eq_swap

mutual
  theorem atomCmp_swap (a b : Atom) : atomCmp b a = (atomCmp a b).swap := by
    by_cases hab : a = b
    · subst hab; rw [atomCmp.eq_def, ite_eq_left rfl]; rfl
    · by_cases ht : a.tag = b.tag
      · have hba : b ≠ a := Ne.symm hab
        rw [atomCmp.eq_def, ite_eq_right hba, atomCmp.eq_def, ite_eq_right hab]
        cases a <;> cases b <;> (try cases ht)
        · exact SymKey.cmp_swap _ _
        · exact SymKey.cmp_swap _ _
        · rename_i k1 n1 p1 k2 n2 p2
          dsimp only
          rw [Ordering.swap_then, Ordering.swap_then, SymKey.cmp_swap k1 k2,
            listCmp_swap n1 n2, listCmp_swap p1 p2]
        · exact listCmp_swap _ _
        · exact listCmp_swap _ _
        · dsimp only
          rw [Ordering.swap_then, SymKey.cmp_swap, listCmp_swap]
        · dsimp only
          rw [Ordering.swap_then, SymKey.cmp_swap, listCmp_swap]
        · rename_i s1 i1 o1 s2 i2 o2
          dsimp only
          rw [Ordering.swap_then, Ordering.swap_then, SymKey.cmp_swap s1 s2,
            nat_compare_swap i1 i2, nat_compare_swap o1.val o2.val]
        · dsimp only
          rw [Ordering.swap_then, listCmp_swap, nat_compare_swap]
        · rename_i k1 d1 p1 k2 d2 p2
          dsimp only
          rw [Ordering.swap_then, Ordering.swap_then, SymKey.cmp_swap k1 k2,
            listCmp_swap d1 d2, listCmp_swap p1 p2]
        · rename_i k1 n1 p1 k2 n2 p2
          dsimp only
          rw [Ordering.swap_then, Ordering.swap_then, SymKey.cmp_swap k1 k2,
            listCmp_swap n1 n2, listCmp_swap p1 p2]
        · exact listCmp_swap _ _
      · rw [atomCmp_of_tag_ne (Ne.symm ht), atomCmp_of_tag_ne ht]
        exact nat_compare_swap _ _
  termination_by sizeOf a

  theorem byteCmp_swap (a b : SymByte) : byteCmp b a = (byteCmp a b).swap := by
    rw [byteCmp.eq_def, byteCmp.eq_def]
    cases a <;> cases b
    · dsimp only; exact Std.OrientedCmp.eq_swap
    · rfl
    · rfl
    · dsimp only
      rw [Ordering.swap_then, atomCmp_swap, nat_compare_swap]
  termination_by sizeOf a

  theorem listCmp_swap (a b : List SymByte) : listCmp b a = (listCmp a b).swap := by
    by_cases hab : a = b
    · subst hab; rw [listCmp.eq_def]; simp
    · have hba : b ≠ a := Ne.symm hab
      conv => lhs; rw [listCmp.eq_def]
      conv => rhs; rw [listCmp.eq_def]
      simp only [decide_eq_true_eq, hab, hba, ↓reduceIte]
      cases a <;> cases b
      · rfl
      · rfl
      · rfl
      · dsimp only
        rw [Ordering.swap_then, byteCmp_swap, listCmp_swap]
  termination_by sizeOf a
end

mutual
  theorem atomCmp_eq_iff (a b : Atom) : atomCmp a b = .eq ↔ a = b := by
    by_cases hab : a = b
    · subst hab; rw [atomCmp.eq_def, ite_eq_left rfl]; simp
    · refine ⟨fun h => ?_, fun h => absurd h hab⟩
      by_cases ht : a.tag = b.tag
      · rw [atomCmp.eq_def, ite_eq_right hab] at h
        cases a <;> cases b <;> (try cases ht)
        · exact congrArg Atom.pub ((SymKey.cmp_eq_iff _ _).mp h)
        · exact congrArg Atom.signPub ((SymKey.cmp_eq_iff _ _).mp h)
        · dsimp only at h
          rcases Ordering.then_eq_eq.mp h with ⟨hkn, hp⟩
          rcases Ordering.then_eq_eq.mp hkn with ⟨hk, hn⟩
          rw [(SymKey.cmp_eq_iff _ _).mp hk, (listCmp_eq_iff _ _).mp hn,
            (listCmp_eq_iff _ _).mp hp]
        · exact congrArg Atom.sha256 ((listCmp_eq_iff _ _).mp h)
        · exact congrArg Atom.sha512 ((listCmp_eq_iff _ _).mp h)
        · dsimp only at h
          rcases Ordering.then_eq_eq.mp h with ⟨hk, hm⟩
          rw [(SymKey.cmp_eq_iff _ _).mp hk, (listCmp_eq_iff _ _).mp hm]
        · dsimp only at h
          rcases Ordering.then_eq_eq.mp h with ⟨hk, hm⟩
          rw [(SymKey.cmp_eq_iff _ _).mp hk, (listCmp_eq_iff _ _).mp hm]
        · dsimp only at h
          rcases Ordering.then_eq_eq.mp h with ⟨hsi, ho⟩
          rcases Ordering.then_eq_eq.mp hsi with ⟨hs, hi⟩
          rw [(SymKey.cmp_eq_iff _ _).mp hs, Std.LawfulEqCmp.eq_of_compare hi,
            Fin.ext (Std.LawfulEqCmp.eq_of_compare ho)]
        · dsimp only at h
          rcases Ordering.then_eq_eq.mp h with ⟨hb, ho⟩
          rw [(listCmp_eq_iff _ _).mp hb, Fin.ext (Std.LawfulEqCmp.eq_of_compare ho)]
        · dsimp only at h
          rcases Ordering.then_eq_eq.mp h with ⟨hkd, hp⟩
          rcases Ordering.then_eq_eq.mp hkd with ⟨hk, hd⟩
          rw [(SymKey.cmp_eq_iff _ _).mp hk, (listCmp_eq_iff _ _).mp hd,
            (listCmp_eq_iff _ _).mp hp]
        · dsimp only at h
          rcases Ordering.then_eq_eq.mp h with ⟨hkn, hp⟩
          rcases Ordering.then_eq_eq.mp hkn with ⟨hk, hn⟩
          rw [(SymKey.cmp_eq_iff _ _).mp hk, (listCmp_eq_iff _ _).mp hn,
            (listCmp_eq_iff _ _).mp hp]
        · exact congrArg Atom.blake2b ((listCmp_eq_iff _ _).mp h)
      · rw [atomCmp_of_tag_ne ht] at h
        exact absurd (Std.LawfulEqCmp.eq_of_compare h) ht
  termination_by sizeOf a

  theorem byteCmp_eq_iff (a b : SymByte) : byteCmp a b = .eq ↔ a = b := by
    rw [byteCmp.eq_def]
    cases a <;> cases b
    · dsimp only
      exact ⟨fun h => congrArg SymByte.lit (Std.LawfulEqCmp.eq_of_compare h),
        fun h => by cases h; exact Std.ReflCmp.compare_self⟩
    · simp
    · simp
    · dsimp only
      rw [Ordering.then_eq_eq, atomCmp_eq_iff]
      exact ⟨fun ⟨ha, hi⟩ => by rw [ha, Std.LawfulEqCmp.eq_of_compare hi],
        fun h => by cases h; exact ⟨rfl, Std.ReflCmp.compare_self⟩⟩
  termination_by sizeOf a

  theorem listCmp_eq_iff (a b : List SymByte) : listCmp a b = .eq ↔ a = b := by
    by_cases hab : a = b
    · subst hab; rw [listCmp.eq_def]; simp
    · refine ⟨fun h => ?_, fun h => absurd h hab⟩
      rw [listCmp.eq_def] at h
      simp only [decide_eq_true_eq, hab, ↓reduceIte] at h
      cases a <;> cases b
      · rfl
      · cases h
      · cases h
      · dsimp only at h
        rcases Ordering.then_eq_eq.mp h with ⟨hx, hxs⟩
        rw [(byteCmp_eq_iff _ _).mp hx, (listCmp_eq_iff _ _).mp hxs]
  termination_by sizeOf a
end

mutual
  theorem atomCmp_isLE_trans (a b c : Atom)
      (h1 : (atomCmp a b).isLE = true) (h2 : (atomCmp b c).isLE = true) :
      (atomCmp a c).isLE = true := by
    by_cases hab : a = b
    · subst hab; exact h2
    by_cases hbc : b = c
    · subst hbc; exact h1
    by_cases hac : a = c
    · subst hac; rw [atomCmp.eq_def, ite_eq_left rfl]; rfl
    have ht1 := atomCmp_tag_le h1
    have ht2 := atomCmp_tag_le h2
    by_cases hlt : a.tag < c.tag
    · rw [atomCmp_of_tag_ne (by omega)]
      exact nat_compare_isLE_of_le (by omega)
    have htab : a.tag = b.tag := by omega
    have htbc : b.tag = c.tag := by omega
    rw [atomCmp.eq_def, ite_eq_right hab] at h1
    rw [atomCmp.eq_def, ite_eq_right hbc] at h2
    rw [atomCmp.eq_def, ite_eq_right hac]
    cases a <;> cases b <;> (try cases htab) <;> cases c <;> (try cases htbc)
    · exact SymKey.cmp_isLE_trans _ _ _ h1 h2
    · exact SymKey.cmp_isLE_trans _ _ _ h1 h2
    · dsimp only at h1 h2 ⊢
      rw [ordering_then_assoc] at h1 h2 ⊢
      exact ord_then_isLE_trans (α := SymKey)
        (cmp_then_isLE_trans (listCmp_swap _ _) (listCmp_eq_iff _ _).mp
          (listCmp_eq_iff _ _).mp (listCmp_eq_iff _ _).mp
          (listCmp_isLE_trans _ _ _) (listCmp_isLE_trans _ _ _)) h1 h2
    · exact listCmp_isLE_trans _ _ _ h1 h2
    · exact listCmp_isLE_trans _ _ _ h1 h2
    · dsimp only at h1 h2 ⊢
      exact ord_then_isLE_trans (α := SymKey) (listCmp_isLE_trans _ _ _) h1 h2
    · dsimp only at h1 h2 ⊢
      exact ord_then_isLE_trans (α := SymKey) (listCmp_isLE_trans _ _ _) h1 h2
    · dsimp only at h1 h2 ⊢
      rw [ordering_then_assoc] at h1 h2 ⊢
      exact ord_then_isLE_trans (α := SymKey)
        (ord_then_isLE_trans (α := Nat) (Std.TransCmp.isLE_trans (cmp := compare))) h1 h2
    · dsimp only at h1 h2 ⊢
      exact cmp_then_isLE_trans (listCmp_swap _ _) (listCmp_eq_iff _ _).mp
        (listCmp_eq_iff _ _).mp (listCmp_eq_iff _ _).mp
        (listCmp_isLE_trans _ _ _) (Std.TransCmp.isLE_trans (cmp := compare)) h1 h2
    · dsimp only at h1 h2 ⊢
      rw [ordering_then_assoc] at h1 h2 ⊢
      exact ord_then_isLE_trans (α := SymKey)
        (cmp_then_isLE_trans (listCmp_swap _ _) (listCmp_eq_iff _ _).mp
          (listCmp_eq_iff _ _).mp (listCmp_eq_iff _ _).mp
          (listCmp_isLE_trans _ _ _) (listCmp_isLE_trans _ _ _)) h1 h2
    · dsimp only at h1 h2 ⊢
      rw [ordering_then_assoc] at h1 h2 ⊢
      exact ord_then_isLE_trans (α := SymKey)
        (cmp_then_isLE_trans (listCmp_swap _ _) (listCmp_eq_iff _ _).mp
          (listCmp_eq_iff _ _).mp (listCmp_eq_iff _ _).mp
          (listCmp_isLE_trans _ _ _) (listCmp_isLE_trans _ _ _)) h1 h2
    · exact listCmp_isLE_trans _ _ _ h1 h2
  termination_by sizeOf a

  theorem byteCmp_isLE_trans (a b c : SymByte)
      (h1 : (byteCmp a b).isLE = true) (h2 : (byteCmp b c).isLE = true) :
      (byteCmp a c).isLE = true := by
    rw [byteCmp.eq_def] at h1 h2 ⊢
    cases a <;> cases b <;> cases c
    · exact Std.TransCmp.isLE_trans (cmp := compare) h1 h2
    · rfl
    · cases h2
    · rfl
    · cases h1
    · cases h1
    · cases h2
    · dsimp only at h1 h2 ⊢
      exact cmp_then_isLE_trans (atomCmp_swap _ _) (atomCmp_eq_iff _ _).mp
        (atomCmp_eq_iff _ _).mp (atomCmp_eq_iff _ _).mp
        (atomCmp_isLE_trans _ _ _) (Std.TransCmp.isLE_trans (cmp := compare)) h1 h2
  termination_by sizeOf a

  theorem listCmp_isLE_trans (a b c : List SymByte)
      (h1 : (listCmp a b).isLE = true) (h2 : (listCmp b c).isLE = true) :
      (listCmp a c).isLE = true := by
    by_cases hab : a = b
    · subst hab; exact h2
    by_cases hbc : b = c
    · subst hbc; exact h1
    by_cases hac : a = c
    · subst hac; rw [listCmp.eq_def]; simp [Ordering.isLE]
    rw [listCmp.eq_def] at h1 h2 ⊢
    simp only [decide_eq_true_eq, hab, hbc, hac, ↓reduceIte] at h1 h2 ⊢
    cases a <;> cases b <;> cases c
    · rfl
    · rfl
    · cases h2
    · rfl
    · cases h1
    · cases h1
    · cases h2
    · dsimp only at h1 h2 ⊢
      exact cmp_then_isLE_trans (byteCmp_swap _ _) (byteCmp_eq_iff _ _).mp
        (byteCmp_eq_iff _ _).mp (byteCmp_eq_iff _ _).mp
        (byteCmp_isLE_trans _ _ _) (listCmp_isLE_trans _ _ _) h1 h2
  termination_by sizeOf a
end

instance : Std.TransOrd Atom where
  eq_swap {a b} := atomCmp_swap b a
  isLE_trans {a b c} := atomCmp_isLE_trans a b c

instance : Std.LawfulEqOrd Atom where
  compare_self {a} := (atomCmp_eq_iff a a).mpr rfl
  eq_of_compare {a b} := (atomCmp_eq_iff a b).mp

instance : Std.TransOrd SymByte where
  eq_swap {a b} := byteCmp_swap b a
  isLE_trans {a b c} := byteCmp_isLE_trans a b c

instance : Std.LawfulEqOrd SymByte where
  compare_self {a} := (byteCmp_eq_iff a a).mpr rfl
  eq_of_compare {a b} := (byteCmp_eq_iff a b).mp

/-- `listCmp` is the comparator carried by `WireBytes SymBytes`. Registering
`Std.TransCmp` and `Std.LawfulEqCmp` directly avoids any conflict with the
default `Ord (List SymByte)` instance. -/
instance : Std.TransCmp listCmp where
  eq_swap {a b} := listCmp_swap b a
  isLE_trans {a b c} := listCmp_isLE_trans a b c

instance : Std.LawfulEqCmp listCmp where
  compare_self {a} := (listCmp_eq_iff a a).mpr rfl
  eq_of_compare {a b} := (listCmp_eq_iff a b).mp

/-! ### `ofAtom`, `asAtom?`, and literal conversion -/

/-- Expand an `Atom` into its `a.wireLen` indexed symbolic bytes. -/
def ofAtom (a : Atom) : SymBytes :=
  (List.range a.wireLen).map (SymByte.atom a)

/-- Recognise an exact, intact, unshifted `ofAtom a`. -/
def asAtom? (bs : SymBytes) : Option Atom :=
  match bs with
  | .atom a 0 :: _ =>
    if @decide (bs = ofAtom a) (listDecEq bs (ofAtom a)) then some a else none
  | _ => none

@[simp]
theorem ofAtom_length (a : Atom) : (ofAtom a).length = a.wireLen := by
  simp [ofAtom]

theorem ofAtom_eq_cons (a : Atom) :
    ∃ rest, ofAtom a = .atom a 0 :: rest := by
  have hpos := a.wireLen_pos
  obtain ⟨m, hm⟩ : ∃ m, a.wireLen = m + 1 := ⟨a.wireLen - 1, by omega⟩
  refine ⟨(List.range m).map (fun i => .atom a (i + 1)), ?_⟩
  simp [ofAtom, hm, List.range_succ_eq_map, Function.comp_def]

@[simp]
theorem asAtom?_ofAtom (a : Atom) : asAtom? (ofAtom a) = some a := by
  obtain ⟨rest, hr⟩ := ofAtom_eq_cons a
  unfold asAtom?
  rw [hr]
  simp [hr]

theorem asAtom?_eq_some {bs : SymBytes} {a : Atom} (h : asAtom? bs = some a) :
    bs = ofAtom a := by
  unfold asAtom? at h
  cases bs with
  | nil => simp at h
  | cons x xs =>
    cases x with
    | lit _ => simp at h
    | atom a' i =>
      cases i with
      | succ _ => simp at h
      | zero =>
        simp only [decide_eq_true_eq] at h
        split at h
        · rename_i heq
          cases h
          exact heq
        · cases h

theorem asAtom?_eq_some_iff {bs : SymBytes} {a : Atom} :
    asAtom? bs = some a ↔ bs = ofAtom a :=
  ⟨asAtom?_eq_some, fun h => h ▸ asAtom?_ofAtom a⟩

theorem ofAtom_inj {a b : Atom} (h : ofAtom a = ofAtom b) : a = b :=
  Option.some.inj (by rw [← asAtom?_ofAtom a, h, asAtom?_ofAtom b])

theorem mem_ofAtom_zero (a : Atom) : SymByte.atom a 0 ∈ ofAtom a := by
  obtain ⟨rest, hr⟩ := ofAtom_eq_cons a
  rw [hr]; exact List.mem_cons_self

theorem mem_ofAtom {a : Atom} {x : SymByte} (h : x ∈ ofAtom a) :
    ∃ i < a.wireLen, x = .atom a i := by
  simp only [ofAtom, List.mem_map, List.mem_range] at h
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨i, hi, rfl⟩

/-- Extract concrete bytes when every element is `SymByte.lit`. -/
def toLitList? : SymBytes → Option (List UInt8)
  | [] => some []
  | .lit b :: xs => (b :: ·) <$> toLitList? xs
  | .atom _ _ :: _ => none

@[simp]
theorem toLitList?_map_lit (xs : List UInt8) : toLitList? (xs.map .lit) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [toLitList?, ih]

theorem toLitList?_eq_some {bs : SymBytes} {xs : List UInt8}
    (h : toLitList? bs = some xs) : bs = xs.map .lit := by
  induction bs generalizing xs with
  | nil => simp [toLitList?] at h; subst h; rfl
  | cons x rest ih =>
    cases x with
    | atom _ _ => simp [toLitList?] at h
    | lit b =>
      cases ht : toLitList? rest with
      | none => simp [toLitList?, ht] at h
      | some ys =>
        simp [toLitList?, ht] at h
        subst h
        simp [ih ht]

@[simp]
theorem asAtom?_map_lit (xs : List UInt8) : asAtom? (xs.map .lit) = none := by
  cases xs <;> rfl

@[simp]
theorem toLitList?_ofAtom (a : Atom) : toLitList? (ofAtom a) = none := by
  obtain ⟨rest, hr⟩ := ofAtom_eq_cons a
  rw [hr]; rfl

/-! ### `WireBytes SymBytes` and `LawfulWireBytes SymBytes` -/

instance : WireBytes SymBytes where
  toBEq := inferInstance
  toOrd := ⟨listCmp⟩
  toHashable := inferInstance
  decEq := listDecEq
  empty := []
  size := List.length
  push bs b := bs ++ [.lit b]
  append := List.append
  slice bs lo hi := (bs.drop lo).take (hi - lo)
  ofBytesSized b :=
    ⟨b.data.toList.map .lit, by
      change (b.data.toList.map SymByte.lit).length = b.data.size
      rw [List.length_map, Array.length_toList]⟩
  toBytes? bs := (toLitList? bs).map (fun xs => ⟨xs.toArray⟩)
  byteAt? bs i :=
    match bs[i]? with
    | some (.lit b) => some b
    | _ => none

/-- Ordering laws for the `WireBytes SymBytes` comparator (`listCmp`), indexed
explicitly on `WireBytes.toOrd` so synthesis matches `Fixed` and `CacheKey`
rather than the default `Ord (List SymByte)` instance. -/
instance : @Std.TransOrd SymBytes WireBytes.toOrd where
  eq_swap {a b} := listCmp_swap b a
  isLE_trans {a b c} := listCmp_isLE_trans a b c

instance : @Std.LawfulEqOrd SymBytes WireBytes.toOrd where
  compare_self {a} := (listCmp_eq_iff a a).mpr rfl
  eq_of_compare {a b} := (listCmp_eq_iff a b).mp

instance : LawfulWireBytes SymBytes where
  eq_of_beq := eq_of_beq
  rfl := beq_self_eq_true _
  emptyWithCapacity_eq _ := rfl
  size_empty := rfl
  size_push a _ := by simp [WireBytes.size, WireBytes.push]
  size_append _ _ := List.length_append
  size_slice a lo hi := by
    simp only [WireBytes.size, WireBytes.slice, List.length_take, List.length_drop]
    omega
  append_empty := List.append_nil
  empty_append := List.nil_append
  append_assoc := List.append_assoc
  push_eq_append a b := by
    simp [WireBytes.push, WireBytes.append, WireBytes.ofBytes, WireBytes.ofBytesSized,
      ByteArray.data_push, ByteArray.data_empty]
  ofBytes_append a b := by
    simp [WireBytes.ofBytes, WireBytes.ofBytesSized, WireBytes.append,
      ByteArray.data_append, List.map_append]
  toBytes?_ofBytes b := by
    simp [WireBytes.toBytes?, WireBytes.ofBytes, WireBytes.ofBytesSized]
  slice_full a := by simp [WireBytes.slice, WireBytes.size]
  slice_append_slice a {lo mid hi} h1 h2 := by
    change (a.drop lo).take (mid - lo) ++ (a.drop mid).take (hi - mid) =
      (a.drop lo).take (hi - lo)
    have h := List.take_append_drop (mid - lo) ((a.drop lo).take (hi - lo))
    rw [List.take_take, List.drop_take, List.drop_drop] at h
    have hm1 : min (mid - lo) (hi - lo) = mid - lo := by omega
    have hm2 : lo + (mid - lo) = mid := by omega
    have hm3 : hi - lo - (mid - lo) = hi - mid := by omega
    rwa [hm1, hm2, hm3] at h
  slice_append_left a b {lo hi} h := by
    change ((a ++ b).drop lo).take (hi - lo) = (a.drop lo).take (hi - lo)
    change hi ≤ a.length at h
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_append]
    split
    · split <;> first | rfl | omega
    · rfl
  slice_append_right a b {lo hi} h := by
    change ((a ++ b).drop lo).take (hi - lo) =
      (b.drop (lo - a.length)).take (hi - a.length - (lo - a.length))
    change a.length ≤ lo at h
    rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]
    have hsub : hi - lo = hi - a.length - (lo - a.length) := by omega
    rw [hsub]
  byteAt?_ofBytes b i := by
    change (match (b.data.toList.map SymByte.lit)[i]? with
      | some (.lit x) => some x | _ => none) = b[i]?
    rw [List.getElem?_map, Array.getElem?_toList]
    by_cases h : i < b.size
    · have hd : i < b.data.size := h
      rw [getElem?_pos b i h, getElem?_pos b.data i hd, ByteArray.getElem_eq_getElem_data]
      rfl
    · have hd : ¬ i < b.data.size := h
      rw [getElem?_neg b i h, getElem?_neg b.data i hd]
      rfl
  byteAt?_append a b i := by
    change (match (a ++ b)[i]? with | some (.lit x) => some x | _ => none) =
      if i < a.length then (match a[i]? with | some (.lit x) => some x | _ => none)
      else (match b[i - a.length]? with | some (.lit x) => some x | _ => none)
    rw [List.getElem?_append]
    by_cases h : i < a.length <;> simp [h]

/-! ### Total symbolic nonce arithmetic modulo 2^192 -/

def finAdd (o : Fin nonceMod) (k : Nat) : Fin nonceMod :=
  ⟨(o.val + k) % nonceMod, Nat.mod_lt _ nonceMod_pos⟩

private theorem finAdd_zero (o : Fin nonceMod) : finAdd o 0 = o := by
  apply Fin.ext; simp [finAdd, Nat.mod_eq_of_lt o.isLt]

private theorem finAdd_add (o : Fin nonceMod) (j k : Nat) :
    finAdd (finAdd o j) k = finAdd o (j + k) := by
  apply Fin.ext
  simp only [finAdd, Nat.mod_add_mod, Nat.add_assoc]

private theorem finAdd_inj (o : Fin nonceMod) {j k : Nat}
    (hj : j < nonceMod) (hk : k < nonceMod) (h : finAdd o j = finAdd o k) : j = k :=
  add_mod_cancel_left hj hk (congrArg Fin.val h)

def isFreshNonce (bs : SymBytes) : Bool :=
  match asAtom? bs with
  | some (.nonce _ _ _) => true
  | _ => false

def isLitBytes (bs : SymBytes) : Bool :=
  (toLitList? bs).isSome

def zeroOff : Fin nonceMod := ⟨0, nonceMod_pos⟩

/-- Unpack a mixed 24-byte `SymBytes` into its canonical base and offset. -/
def unpackShift (bs : SymBytes) : SymBytes × Fin nonceMod :=
  match bs with
  | .atom (.nonceShift b off) 0 :: rest =>
    if @decide ((.atom (.nonceShift b off) 0 :: rest) = ofAtom (.nonceShift b off))
          (listDecEq _ _) = true
        ∧ b.length = 24 ∧ off.val ≠ 0 ∧ isLitBytes b = false ∧ isFreshNonce b = false then
      if (unpackShift b).2.val = 0 then (b, off)
      else (.atom (.nonceShift b off) 0 :: rest, zeroOff)
    else (.atom (.nonceShift b off) 0 :: rest, zeroOff)
  | _ => (bs, zeroOff)
termination_by sizeOf bs

def packShift (b : SymBytes) (off : Fin nonceMod) : SymBytes :=
  if off.val = 0 then b else ofAtom (.nonceShift b off)

private theorem unpackShift_spec {bs : SymBytes} (hlen : bs.length = 24)
    (hlit : isLitBytes bs = false) (hfr : isFreshNonce bs = false) :
    (unpackShift bs).1.length = 24
    ∧ isLitBytes (unpackShift bs).1 = false
    ∧ isFreshNonce (unpackShift bs).1 = false
    ∧ (unpackShift (unpackShift bs).1).2.val = 0
    ∧ packShift (unpackShift bs).1 (unpackShift bs).2 = bs := by
  cases bs with
  | nil => simp at hlen
  | cons x rest =>
    cases x with
    | lit c =>
      have : unpackShift (.lit c :: rest) = (.lit c :: rest, zeroOff) := by
        unfold unpackShift; rfl
      simp [this, hlen, hlit, hfr, zeroOff, packShift]
    | atom a i =>
      cases a <;> cases i
      case nonceShift.zero b off =>
        have hstep : unpackShift (.atom (.nonceShift b off) 0 :: rest) =
            if (.atom (.nonceShift b off) 0 :: rest) = ofAtom (.nonceShift b off)
                ∧ b.length = 24 ∧ off.val ≠ 0 ∧ isLitBytes b = false ∧ isFreshNonce b = false then
              if (unpackShift b).2.val = 0 then (b, off)
              else (.atom (.nonceShift b off) 0 :: rest, zeroOff)
            else (.atom (.nonceShift b off) 0 :: rest, zeroOff) := by
          rw [unpackShift.eq_def]; simp
        rw [hstep]
        split
        · rename_i hcond
          rcases hcond with ⟨heq, hblen, hoff, hblit, hbfr⟩
          split
          · rename_i hbu
            exact ⟨hblen, hblit, hbfr, hbu, by simp [packShift, hoff, heq]⟩
          · rename_i hbu
            have hself : (unpackShift (.atom (.nonceShift b off) 0 :: rest)).2.val = 0 := by
              rw [hstep, ite_eq_left ⟨heq, hblen, hoff, hblit, hbfr⟩, ite_eq_right hbu]; rfl
            exact ⟨hlen, hlit, hfr, hself, by simp [packShift, zeroOff]⟩
        · rename_i hcond
          have hself : (unpackShift (.atom (.nonceShift b off) 0 :: rest)).2.val = 0 := by
            rw [hstep, ite_eq_right hcond]; rfl
          exact ⟨hlen, hlit, hfr, hself, by simp [packShift, zeroOff]⟩
      all_goals
        simp [unpackShift, hlen, hlit, hfr, zeroOff, packShift]

private theorem unpackShift_packShift {b : SymBytes} (off : Fin nonceMod)
    (hblen : b.length = 24) (hblit : isLitBytes b = false)
    (hbfr : isFreshNonce b = false) (hbu : (unpackShift b).2.val = 0) :
    unpackShift (packShift b off) = (b, off) := by
  unfold packShift
  by_cases ho : off.val = 0
  · rw [ite_eq_left ho]
    have hspec := (unpackShift_spec hblen hblit hbfr).2.2.2.2
    simp only [packShift, hbu, ↓reduceIte] at hspec
    have ho' : (unpackShift b).2 = off := Fin.ext (by rw [hbu, ho])
    exact Prod.ext hspec ho'
  · rw [ite_eq_right ho]
    obtain ⟨rest, hr⟩ := ofAtom_eq_cons (.nonceShift b off)
    rw [hr, unpackShift.eq_def]
    simp [hr, hblen, ho, hblit, hbfr, hbu]

private theorem packShift_length {b : SymBytes} (off : Fin nonceMod) (h : b.length = 24) :
    (packShift b off).length = 24 := by
  unfold packShift; split <;> simp [h, Atom.wireLen]

private theorem packShift_not_fresh {b : SymBytes} (off : Fin nonceMod)
    (h : isFreshNonce b = false) : isFreshNonce (packShift b off) = false := by
  unfold packShift; split
  · exact h
  · simp [isFreshNonce]

private theorem packShift_not_lit {b : SymBytes} (off : Fin nonceMod)
    (h : isLitBytes b = false) : isLitBytes (packShift b off) = false := by
  unfold packShift; split
  · exact h
  · simp [isLitBytes]

def nonceBaseTail (s : SymKey) (i : Nat) : UInt16 :=
  UInt16.ofNat (mixHash (hash s) (hash i)).toNat

def symNonceAdd (n : Fixed SymBytes 24) (k : Nat) : Fixed SymBytes 24 :=
  match asAtom? n.data with
  | some (.nonce s i o) =>
    ⟨ofAtom (.nonce s i (finAdd o k)), by simp [WireBytes.size, Atom.wireLen]⟩
  | _ =>
    match toLitList? n.data with
    | some xs =>
      ⟨(BitOps.natToBe 24 ((BitOps.beToNat xs + k) % nonceMod)).map .lit,
        by simp [WireBytes.size, BitOps.natToBe]⟩
    | none =>
      let p := unpackShift n.data
      if h : p.1.length = 24 then
        ⟨packShift p.1 (finAdd p.2 k), by
          change (packShift p.1 (finAdd p.2 k)).length = 24
          exact packShift_length _ h⟩
      else n

def symNonceTail (n : Fixed SymBytes 24) : UInt16 :=
  match asAtom? n.data with
  | some (.nonce s i o) => nonceBaseTail s i + UInt16.ofNat o.val
  | _ =>
    match toLitList? n.data with
    | some xs => UInt16.ofNat (BitOps.beToNat xs)
    | none =>
      let p := unpackShift n.data
      UInt16.ofNat (listHash p.1).toNat + UInt16.ofNat p.2.val

private theorem symNonceAdd_of_fresh {n : Fixed SymBytes 24} {s i o}
    (h : asAtom? n.data = some (.nonce s i o)) (k : Nat) :
    (symNonceAdd n k).data = ofAtom (.nonce s i (finAdd o k)) := by
  simp [symNonceAdd, h]

private theorem symNonceTail_of_fresh {n : Fixed SymBytes 24} {s i o}
    (h : asAtom? n.data = some (.nonce s i o)) :
    symNonceTail n = nonceBaseTail s i + UInt16.ofNat o.val := by
  simp [symNonceTail, h]

private theorem symNonceAdd_of_lit {n : Fixed SymBytes 24} {xs}
    (h : toLitList? n.data = some xs) (k : Nat) :
    (symNonceAdd n k).data =
      (BitOps.natToBe 24 ((BitOps.beToNat xs + k) % nonceMod)).map .lit := by
  have hdata := toLitList?_eq_some h
  have ha : asAtom? n.data = none := by rw [hdata, asAtom?_map_lit]
  simp [symNonceAdd, ha, h]

private theorem symNonceTail_of_lit {n : Fixed SymBytes 24} {xs}
    (h : toLitList? n.data = some xs) :
    symNonceTail n = UInt16.ofNat (BitOps.beToNat xs) := by
  have hdata := toLitList?_eq_some h
  have ha : asAtom? n.data = none := by rw [hdata, asAtom?_map_lit]
  simp [symNonceTail, ha, h]

private theorem symNonceAdd_of_mixed {n : Fixed SymBytes 24}
    (hfr : isFreshNonce n.data = false) (hlit : isLitBytes n.data = false) (k : Nat) :
    (symNonceAdd n k).data =
      packShift (unpackShift n.data).1 (finAdd (unpackShift n.data).2 k) := by
  have hspec := unpackShift_spec n.size_eq hlit hfr
  have htl : toLitList? n.data = none := by
    cases ht : toLitList? n.data with
    | none => rfl
    | some _ => simp [isLitBytes, ht] at hlit
  unfold symNonceAdd
  cases ha : asAtom? n.data with
  | none => simp [htl, hspec.1]
  | some a =>
    cases a <;> first
      | (simp [isFreshNonce, ha] at hfr; done)
      | (simp [htl, hspec.1])

private theorem symNonceTail_of_mixed {n : Fixed SymBytes 24}
    (hfr : isFreshNonce n.data = false) (hlit : isLitBytes n.data = false) :
    symNonceTail n =
      UInt16.ofNat (listHash (unpackShift n.data).1).toNat +
        UInt16.ofNat (unpackShift n.data).2.val := by
  have htl : toLitList? n.data = none := by
    cases ht : toLitList? n.data with
    | none => rfl
    | some _ => simp [isLitBytes, ht] at hlit
  unfold symNonceTail
  cases ha : asAtom? n.data with
  | none => simp [htl]
  | some a =>
    cases a <;> first
      | (simp [isFreshNonce, ha] at hfr; done)
      | (simp [htl])

theorem symNonceAdd_zero (n : Fixed SymBytes 24) : symNonceAdd n 0 = n := by
  apply Fixed.ext
  cases hfr : isFreshNonce n.data with
  | true =>
    unfold isFreshNonce at hfr
    cases ha : asAtom? n.data with
    | none => simp [ha] at hfr
    | some a =>
      cases a <;> simp [ha] at hfr
      rw [symNonceAdd_of_fresh ha, finAdd_zero, ← asAtom?_eq_some ha]
  | false =>
    cases hlit : isLitBytes n.data with
    | true =>
      cases ht : toLitList? n.data with
      | none => simp [isLitBytes, ht] at hlit
      | some xs =>
        have hdata := toLitList?_eq_some ht
        have hlen : xs.length = 24 := by
          have := n.size_eq; change n.data.length = 24 at this
          rw [hdata, List.length_map] at this; exact this
        have hlt : BitOps.beToNat xs < nonceMod := by
          rw [← pow256_24_eq_nonceMod, ← hlen]; exact beToNat_lt xs
        rw [symNonceAdd_of_lit ht, Nat.add_zero, Nat.mod_eq_of_lt hlt, hdata, ← hlen,
          natToBe_beToNat]
    | false =>
      have hspec := unpackShift_spec n.size_eq hlit hfr
      rw [symNonceAdd_of_mixed hfr hlit, finAdd_zero, hspec.2.2.2.2]

theorem symNonceAdd_add (n : Fixed SymBytes 24) (j k : Nat) :
    symNonceAdd (symNonceAdd n j) k = symNonceAdd n (j + k) := by
  apply Fixed.ext
  cases hfr : isFreshNonce n.data with
  | true =>
    unfold isFreshNonce at hfr
    cases ha : asAtom? n.data with
    | none => simp [ha] at hfr
    | some a =>
      cases a <;> simp [ha] at hfr
      rename_i s i o
      have h1 := symNonceAdd_of_fresh ha j
      have ha1 : asAtom? (symNonceAdd n j).data = some (.nonce s i (finAdd o j)) := by
        rw [h1, asAtom?_ofAtom]
      rw [symNonceAdd_of_fresh ha1, symNonceAdd_of_fresh ha, finAdd_add]
  | false =>
    cases hlit : isLitBytes n.data with
    | true =>
      cases ht : toLitList? n.data with
      | none => simp [isLitBytes, ht] at hlit
      | some xs =>
        have h1 := symNonceAdd_of_lit ht j
        have ht1 : toLitList? (symNonceAdd n j).data =
            some (BitOps.natToBe 24 ((BitOps.beToNat xs + j) % nonceMod)) := by
          rw [h1, toLitList?_map_lit]
        rw [symNonceAdd_of_lit ht1, symNonceAdd_of_lit ht, beToNat_natToBe,
          pow256_24_eq_nonceMod, Nat.mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    | false =>
      have hspec := unpackShift_spec n.size_eq hlit hfr
      have h1 := symNonceAdd_of_mixed hfr hlit j
      have hfr1 : isFreshNonce (symNonceAdd n j).data = false := by
        rw [h1]; exact packShift_not_fresh _ hspec.2.2.1
      have hlit1 : isLitBytes (symNonceAdd n j).data = false := by
        rw [h1]; exact packShift_not_lit _ hspec.2.1
      rw [symNonceAdd_of_mixed hfr1 hlit1, h1,
        unpackShift_packShift _ hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1,
        symNonceAdd_of_mixed hfr hlit, finAdd_add]

theorem symNonceTail_add (n : Fixed SymBytes 24) (k : Nat) :
    symNonceTail (symNonceAdd n k) = symNonceTail n + UInt16.ofNat k := by
  cases hfr : isFreshNonce n.data with
  | true =>
    unfold isFreshNonce at hfr
    cases ha : asAtom? n.data with
    | none => simp [ha] at hfr
    | some a =>
      cases a <;> simp [ha] at hfr
      rename_i s i o
      have h1 := symNonceAdd_of_fresh ha k
      have ha1 : asAtom? (symNonceAdd n k).data = some (.nonce s i (finAdd o k)) := by
        rw [h1, asAtom?_ofAtom]
      rw [symNonceTail_of_fresh ha1, symNonceTail_of_fresh ha]
      simp only [finAdd, uint16_ofNat_mod_nonceMod, uint16_ofNat_add, UInt16.add_assoc]
  | false =>
    cases hlit : isLitBytes n.data with
    | true =>
      cases ht : toLitList? n.data with
      | none => simp [isLitBytes, ht] at hlit
      | some xs =>
        have h1 := symNonceAdd_of_lit ht k
        have ht1 : toLitList? (symNonceAdd n k).data =
            some (BitOps.natToBe 24 ((BitOps.beToNat xs + k) % nonceMod)) := by
          rw [h1, toLitList?_map_lit]
        rw [symNonceTail_of_lit ht1, symNonceTail_of_lit ht, beToNat_natToBe,
          pow256_24_eq_nonceMod, Nat.mod_mod, uint16_ofNat_mod_nonceMod, uint16_ofNat_add]
    | false =>
      have hspec := unpackShift_spec n.size_eq hlit hfr
      have h1 := symNonceAdd_of_mixed hfr hlit k
      have hfr1 : isFreshNonce (symNonceAdd n k).data = false := by
        rw [h1]; exact packShift_not_fresh _ hspec.2.2.1
      have hlit1 : isLitBytes (symNonceAdd n k).data = false := by
        rw [h1]; exact packShift_not_lit _ hspec.2.1
      rw [symNonceTail_of_mixed hfr1 hlit1, h1,
        unpackShift_packShift _ hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1,
        symNonceTail_of_mixed hfr hlit]
      simp only [finAdd, uint16_ofNat_mod_nonceMod, uint16_ofNat_add, UInt16.add_assoc]

theorem symNonceAdd_inj (n : Fixed SymBytes 24) {j k : Nat}
    (hj : j < nonceMod) (hk : k < nonceMod)
    (h : symNonceAdd n j = symNonceAdd n k) : j = k := by
  have hd := congrArg Fixed.data h
  cases hfr : isFreshNonce n.data with
  | true =>
    unfold isFreshNonce at hfr
    cases ha : asAtom? n.data with
    | none => simp [ha] at hfr
    | some a =>
      cases a <;> simp [ha] at hfr
      rename_i s i o
      rw [symNonceAdd_of_fresh ha, symNonceAdd_of_fresh ha] at hd
      have hinj := ofAtom_inj hd
      injection hinj with _ _ hfin
      exact finAdd_inj o hj hk hfin
  | false =>
    cases hlit : isLitBytes n.data with
    | true =>
      cases ht : toLitList? n.data with
      | none => simp [isLitBytes, ht] at hlit
      | some xs =>
        rw [symNonceAdd_of_lit ht, symNonceAdd_of_lit ht] at hd
        have hl := congrArg toLitList? hd
        simp only [toLitList?_map_lit, Option.some.injEq] at hl
        have hb := congrArg BitOps.beToNat hl
        rw [beToNat_natToBe, beToNat_natToBe, pow256_24_eq_nonceMod,
          Nat.mod_mod, Nat.mod_mod] at hb
        exact add_mod_cancel_left hj hk hb
    | false =>
      have hspec := unpackShift_spec n.size_eq hlit hfr
      rw [symNonceAdd_of_mixed hfr hlit, symNonceAdd_of_mixed hfr hlit] at hd
      have hu := congrArg unpackShift hd
      rw [unpackShift_packShift _ hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1,
        unpackShift_packShift _ hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1] at hu
      exact finAdd_inj (unpackShift n.data).2 hj hk (congrArg Prod.snd hu)

/-! ### `Primitives SymBytes SymKey` and `LawfulPrimitives SymBytes SymKey` -/

private def projectByte : SymByte → UInt8
  | .lit b => b
  | .atom a i =>
    let b := (mixHash (atomHash a) (hash i)).toUInt8
    -- Clear the top bit of byte 31 on X25519 public keys, keeping literals intact.
    match a, i with
    | .pub _, 31 => b &&& 0x7f
    | _, _ => b

private def symKeyByte (k : Fixed SymBytes 32) (i : Fin 32) : UInt8 :=
  match k.data[i.val]? with
  | some b => projectByte b
  | none => 0

instance : Primitives SymBytes SymKey where
  publicKey k := ⟨ofAtom (.pub k), by simp [WireBytes.size, Atom.wireLen]⟩
  shared sk pk :=
    match asAtom? pk.data with
    | some (.pub pkSk) => some (SymKey.mkDh sk pkSk)
    | _ => none
  x25519 sk pk :=
    match asAtom? pk.data with
    | some (.pub pkSk) => some (SymKey.mkX25519 sk pkSk)
    | _ => none
  «seal» k n p := ofAtom (.seal k n.data p)
  «open» k n c :=
    match asAtom? c with
    | some (.seal k' n' p) =>
      @ite _ (k = k' ∧ n.data = n') (decKeyBytes k k' n.data n') (some p) none
    | _ => none
  aeadSeal k ad p := ofAtom (.aead k ad p)
  aeadOpen k ad c :=
    match asAtom? c with
    | some (.aead k' ad' p) =>
      @ite _ (k = k' ∧ ad = ad') (decKeyBytes k k' ad ad') (some p) none
    | _ => none
  xchachaSeal k n p := ofAtom (.xchacha k n.data p)
  xchachaOpen k n c :=
    match asAtom? c with
    | some (.xchacha k' n' p) =>
      @ite _ (k = k' ∧ n.data = n') (decKeyBytes k k' n.data n') (some p) none
    | _ => none
  signPublic k := ⟨ofAtom (.signPub k), by simp [WireBytes.size, Atom.wireLen]⟩
  sign k m := ⟨ofAtom (.sign k m), by simp [WireBytes.size, Atom.wireLen]⟩
  verify pk m sig :=
    match asAtom? pk.data, asAtom? sig.data with
    | some (.signPub k), some (.sign k' m') =>
      @decide (k = k' ∧ m = m') (decKeyBytes k k' m m')
    | _, _ => false
  signBoxSecret k := .signBox k
  signBoxPublic pk :=
    match asAtom? pk.data with
    | some (.signPub k) =>
      some ⟨ofAtom (.pub (.signBox k)), by simp [WireBytes.size, Atom.wireLen]⟩
    | _ => none
  sha256 m := ⟨ofAtom (.sha256 m), by simp [WireBytes.size, Atom.wireLen]⟩
  sha512 m := ⟨ofAtom (.sha512 m), by simp [WireBytes.size, Atom.wireLen]⟩
  blake2b m := ⟨ofAtom (.blake2b m), by simp [WireBytes.size, Atom.wireLen]⟩
  noiseInitCk b := (.noiseInit b false, .noiseInit b true)
  noiseMixKey ck dh :=
    ((.noiseMix ck.1 ck.2 dh 0, .noiseMix ck.1 ck.2 dh 1), .noiseMix ck.1 ck.2 dh 2)
  noiseSplit ck := (.noiseSplit ck.1 ck.2 false, .noiseSplit ck.1 ck.2 true)
  mac k m := ⟨ofAtom (.mac k m), by simp [WireBytes.size, Atom.wireLen]⟩
  macVerify k tag m :=
    match asAtom? tag.data with
    | some (.mac k' m') => @decide (k = k' ∧ m = m') (decKeyBytes k k' m m')
    | _ => false
  nonceAdd := symNonceAdd
  nonceTail := symNonceTail
  drawSecret seed idx := .derived seed idx
  randomNonce seed idx :=
    ⟨ofAtom (.nonce seed idx zeroOff), by simp [WireBytes.size, Atom.wireLen]⟩
  drawBytes seed idx n :=
    let arr := Array.ofFn fun (i : Fin n) =>
      (mixHash (mixHash (hash seed) (hash idx)) (hash i.val)).toUInt8
    ⟨⟨arr⟩, by simp [ByteArray.size, arr]⟩
  drawU64 seed idx := mixHash (hash seed) (hash idx)
  xorDistance base a b :=
    BitOps.xorDistanceBy (symKeyByte base) (symKeyByte a) (symKeyByte b)
  sharedPrefixBits a b :=
    if a = b then none
    else
      match BitOps.sharedPrefixBitsBy (symKeyByte a) (symKeyByte b) with
      | some bits => some bits
      | none => some 255
  keyByte := symKeyByte
  keyXor a b i := symKeyByte a i ^^^ symKeyByte b i
  xorChecksum data := BitOps.xorChecksumList (data.map projectByte)
  fingerprint k := BitOps.jenkins32By (symKeyByte k)

instance : LawfulPrimitives SymBytes SymKey where
  seal_size _ _ _ := by simp [WireBytes.size, Primitives.seal, Atom.wireLen]
  open_seal _ _ _ := by simp [Primitives.open, Primitives.seal]
  aeadSeal_size _ _ _ := by simp [WireBytes.size, Primitives.aeadSeal, Atom.wireLen]
  aeadOpen_seal _ _ _ := by simp [Primitives.aeadOpen, Primitives.aeadSeal]
  xchachaSeal_size _ _ _ := by simp [WireBytes.size, Primitives.xchachaSeal, Atom.wireLen]
  xchachaOpen_seal _ _ _ := by simp [Primitives.xchachaOpen, Primitives.xchachaSeal]
  shared_comm a b := by simp [Primitives.shared, Primitives.publicKey, SymKey.mkDh_comm]
  x25519_comm a b := by simp [Primitives.x25519, Primitives.publicKey, SymKey.mkX25519_comm]
  verify_sign _ _ := by simp [Primitives.verify, Primitives.signPublic, Primitives.sign]
  signBoxPublic_signPublic _ := by
    simp [Primitives.signBoxPublic, Primitives.signPublic, Primitives.publicKey,
      Primitives.signBoxSecret]
  macVerify_mac _ _ := by simp [Primitives.macVerify, Primitives.mac]
  nonceAdd_zero := symNonceAdd_zero
  nonceAdd_add := symNonceAdd_add
  nonceTail_add := symNonceTail_add
  nonceAdd_inj := symNonceAdd_inj

/-- Inversion lemma for symbolic `Primitives.open`. -/
theorem sym_open_eq_some {k : SymKey} {n : Fixed SymBytes 24} {c p : SymBytes}
    (h : Primitives.open k n c = some p) : c = ofAtom (.seal k n.data p) := by
  simp only [Primitives.open] at h
  cases ha : asAtom? c with
  | none => simp [ha] at h
  | some a =>
    cases a <;> simp [ha] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    exact asAtom?_eq_some ha

/-- Inversion lemma for symbolic `Primitives.shared`. -/
theorem sym_shared_eq_some {sk out : SymKey} {pk : Fixed SymBytes 32}
    (h : Primitives.shared sk pk = some out) :
    ∃ pkSk, pk.data = ofAtom (.pub pkSk) ∧ out = SymKey.mkDh sk pkSk := by
  simp only [Primitives.shared] at h
  cases ha : asAtom? pk.data with
  | none => simp [ha] at h
  | some a =>
    cases a <;> simp [ha] at h
    exact ⟨_, asAtom?_eq_some ha, h.symm⟩

/-- Inversion lemma for symbolic `Primitives.aeadOpen`. -/
theorem sym_aeadOpen_eq_some {k : SymKey} {ad c p : SymBytes}
    (h : Primitives.aeadOpen k ad c = some p) : c = ofAtom (.aead k ad p) := by
  simp only [Primitives.aeadOpen] at h
  cases ha : asAtom? c with
  | none => simp [ha] at h
  | some a =>
    cases a <;> simp [ha] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    exact asAtom?_eq_some ha

/-- Inversion lemma for symbolic `Primitives.xchachaOpen`. -/
theorem sym_xchachaOpen_eq_some {k : SymKey} {n : Fixed SymBytes 24} {c p : SymBytes}
    (h : Primitives.xchachaOpen k n c = some p) : c = ofAtom (.xchacha k n.data p) := by
  simp only [Primitives.xchachaOpen] at h
  cases ha : asAtom? c with
  | none => simp [ha] at h
  | some a =>
    cases a <;> simp [ha] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    exact asAtom?_eq_some ha

/-- Inversion lemma for symbolic `Primitives.x25519`. -/
theorem sym_x25519_eq_some {sk out : SymKey} {pk : Fixed SymBytes 32}
    (h : Primitives.x25519 sk pk = some out) :
    ∃ pkSk, pk.data = ofAtom (.pub pkSk) ∧ out = SymKey.mkX25519 sk pkSk := by
  simp only [Primitives.x25519] at h
  cases ha : asAtom? pk.data with
  | none => simp [ha] at h
  | some a =>
    cases a <;> simp [ha] at h
    exact ⟨_, asAtom?_eq_some ha, h.symm⟩

/-- Byte 31 of a symbolic X25519 public key has the top bit cleared. -/
theorem sym_publicKey_byte31_lt (sk : SymKey) :
    Primitives.keyByte (Primitives.publicKey (β := SymBytes) sk) ⟨31, by decide⟩ < 128 := by
  simp only [Primitives.keyByte, Primitives.publicKey, symKeyByte, ofAtom, Atom.wireLen,
    List.getElem?_map, List.getElem?_range (by decide : 31 < 32), Option.map_some, projectByte]
  apply UInt8.lt_iff_toNat_lt.mpr
  rw [UInt8.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- Reading a byte from a literal 32-byte key returns the exact literal byte. -/
theorem sym_keyByte_ofLit (b : Bytes 32) (i : Fin 32) :
    Primitives.keyByte (Fixed.ofLit (β := SymBytes) b) i = b.get i.val i.isLt := by
  have hi : i.val < b.data.data.size := by
    change i.val < b.data.size; rw [b.size_eq]; exact i.isLt
  simp only [Primitives.keyByte, symKeyByte, Fixed.ofLit, WireBytes.ofBytesSized,
    List.getElem?_map, Array.getElem?_toList, getElem?_pos b.data.data i.val hi,
    Option.map_some, projectByte, Bytes.get, ByteArray.getElem_eq_getElem_data]

/-- Symbolic public keys are injective in their secret key. -/
theorem sym_publicKey_inj {role : KeyRole} {a b : SymKey}
    (h : (SecretKey.mk (role := role) a).publicKey (β := SymBytes) =
      (SecretKey.mk (role := role) b).publicKey) : a = b := by
  have hd : ofAtom (.pub a) = ofAtom (.pub b) := congrArg (fun k => k.bytes.data) h
  cases ofAtom_inj hd
  rfl

-- Confirm `KeyRing` ordering requirements instantiate on `SymBytes`.
section SymBytesKeyRingCheck
variable {r : BoxRole} {s : KeyRole}

example : Std.TransOrd (CacheKey SymBytes) := inferInstance
example : Std.LawfulEqOrd (CacheKey SymBytes) := inferInstance
example : (KeyRing.empty (β := SymBytes) (σ := SymKey)).FreshIds := KeyRing.freshIds_empty

example {kr : KeyRing SymBytes SymKey} {h : BoxHandle r} {sk : SecretKey SymKey r.toKeyRole}
    (hh : kr.HoldsBox h sk) (peer : PublicKey SymBytes s) (n : Nonce SymBytes) (c : SymBytes) :
    (kr.openRaw h peer n c).2.HoldsBox h sk :=
  KeyRing.holdsBox_openRaw hh peer n c

example {kr : KeyRing SymBytes SymKey} {h : BoxHandle r} {sk : SecretKey SymKey r.toKeyRole}
    (hh : kr.HoldsBox h sk) (peer : PublicKey SymBytes s) (p : SymBytes)
    (e : Entropy SymBytes SymKey) :
    (kr.sealFresh h peer p e).2.1.HoldsBox h sk :=
  KeyRing.holdsBox_sealFresh hh peer p e

end SymBytesKeyRingCheck

end Proof
