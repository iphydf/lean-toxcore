import Tox.Base.Bytes

/-!
Abstract wire-byte interface and fixed-length wire-byte strings.

`WireBytes` holds operations only. Algebraic laws live in `Proof/Laws.lean` so
the engine never imports them. Concrete execution uses `ByteArray`, and `Codec`
reads with a `(pos, stop)` cursor to avoid per-field copies.
-/

namespace Tox

/-- Lexicographic byte comparison for `ByteArray`. -/
def byteArrayCompare (a b : ByteArray) : Ordering :=
  go 0
where
  go (i : Nat) : Ordering :=
    if ha : i < a.size then
      if hb : i < b.size then
        match compare a[i] b[i] with
        | .eq => go (i + 1)
        | o => o
      else .gt
    else if i < b.size then .lt
    else .eq
  termination_by a.size - i

private theorem byteArrayCompare.go_self (a : ByteArray) (i : Nat) :
    byteArrayCompare.go a a i = .eq := by
  rw [byteArrayCompare.go]
  split
  · simpa using byteArrayCompare.go_self a (i + 1)
  · rfl
termination_by a.size - i

/-- Same as `byteArrayCompare`. If we look for a key, we usually find it, so check that first. -/
def byteArrayCompareFast (a b : ByteArray) : Ordering :=
  if a = b then .eq else byteArrayCompare.go a b 0

@[csimp]
theorem byteArrayCompare_eq_fast : @byteArrayCompare = @byteArrayCompareFast := by
  funext a b
  unfold byteArrayCompare byteArrayCompareFast
  split
  · next h => subst h; exact byteArrayCompare.go_self a 0
  · rfl

/-- Operations on the wire-byte representation `β`. -/
class WireBytes (β : Type) extends BEq β, Ord β, Hashable β where
  decEq : DecidableEq β
  empty : β
  emptyWithCapacity : Nat → β := fun _ => empty
  size : β → Nat
  push : β → UInt8 → β
  append : β → β → β
  /-- Half-open slice `[start, stop)`, matching `ByteArray.extract`. -/
  slice : β → Nat → Nat → β
  /-- Embed concrete literal bytes, keeping the byte length. -/
  ofBytesSized : (b : ByteArray) → { w : β // size w = b.size }
  /-- Return `some` when every byte is a concrete literal byte. -/
  toBytes? : β → Option ByteArray
  /-- Return `some b` when `i < size` and byte `i` is the literal byte `b`. -/
  byteAt? : β → Nat → Option UInt8

namespace WireBytes

variable {β : Type} [WireBytes β]

@[inline] def ofBytes (b : ByteArray) : β :=
  (ofBytesSized b).1

@[inline] def isEmpty (b : β) : Bool :=
  size b == 0

@[inline] def zeros (n : Nat) : { w : β // size w = n } :=
  let z := Bytes.zero n
  let r := ofBytesSized (β := β) z.data
  ⟨r.1, r.2.trans z.size_eq⟩

/-- Format wire bytes as lower-case hex, or a placeholder for symbolic bytes. -/
def showHex (b : β) : String :=
  match toBytes? b with
  | some raw => toHex raw
  | none => s!"<sym:{size b}>"

/-- Return the index of the first non-zero literal byte in `[pos, stop)`, or
`none` if all bytes are zero or a symbolic byte appears first. -/
def firstNonZero? (b : β) (pos stop : Nat) : Option (Nat × UInt8) :=
  go (stop - pos) pos
where
  go : Nat → Nat → Option (Nat × UInt8)
    | 0, _ => none
    | k + 1, i =>
      if i < stop then
        match byteAt? b i with
        | some 0 => go k (i + 1)
        | some v => some (i, v)
        | none => none
      else none

end WireBytes

instance (priority := low) [WireBytes β] : DecidableEq β := WireBytes.decEq
instance (priority := low) [WireBytes β] : Append β := ⟨WireBytes.append⟩
instance (priority := low) [WireBytes β] : Inhabited β := ⟨WireBytes.empty⟩

instance : WireBytes ByteArray where
  toBEq := ByteArray.instBEq
  toOrd := ⟨byteArrayCompare⟩
  toHashable := ByteArray.instHashable
  decEq := ByteArray.instDecidableEq
  empty := ByteArray.empty
  emptyWithCapacity := ByteArray.emptyWithCapacity
  size := ByteArray.size
  push := ByteArray.push
  append := ByteArray.append
  slice := ByteArray.extract
  ofBytesSized b := ⟨b, rfl⟩
  toBytes? := some
  byteAt? b i := b[i]?

/-- A wire-byte string of exact length `n`. Erases to `β` at runtime. -/
structure Fixed (β : Type) [WireBytes β] (n : Nat) where
  data : β
  size_eq : WireBytes.size data = n

namespace Fixed

variable {β : Type} [WireBytes β] {n : Nat}

@[ext]
theorem ext {a b : Fixed β n} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq (Fixed β n) := fun a b =>
  match decEq a.data b.data with
  | isTrue h => isTrue (Fixed.ext h)
  | isFalse h => isFalse (fun heq => h (congrArg Fixed.data heq))

instance : Hashable (Fixed β n) := ⟨fun a => hash a.data⟩
instance : Ord (Fixed β n) := ⟨fun a b => compare a.data b.data⟩
instance : Repr (Fixed β n) := ⟨fun a _ => WireBytes.showHex a.data⟩

/-- `n` literal zero bytes. -/
@[inline] def zero (n : Nat) : Fixed β n :=
  let z := WireBytes.zeros (β := β) n
  ⟨z.1, z.2⟩

instance : Inhabited (Fixed β n) := ⟨zero n⟩

/-- Embed concrete fixed-length bytes as literal wire bytes. -/
@[inline] def ofLit (b : Bytes n) : Fixed β n :=
  let r := WireBytes.ofBytesSized (β := β) b.data
  ⟨r.1, r.2.trans b.size_eq⟩

/-- Check that `data` has length `n`. -/
@[inline] def of? (data : β) : Option (Fixed β n) :=
  if h : WireBytes.size data = n then some ⟨data, h⟩ else none

/-- Slice `n` bytes starting at `pos`, returning `none` if fewer are available. -/
@[inline] def slice? (data : β) (pos n : Nat) : Option (Fixed β n) :=
  if pos + n ≤ WireBytes.size data then
    of? (WireBytes.slice data pos (pos + n))
  else none

@[inline] def ofConcrete (b : Bytes n) : Fixed ByteArray n :=
  ⟨b.data, b.size_eq⟩

@[inline] def toConcrete (b : Fixed ByteArray n) : Bytes n :=
  ⟨b.data, b.size_eq⟩

@[inline] def getConcrete (b : Fixed ByteArray n) (i : Nat) (h : i < n := by omega) : UInt8 :=
  b.data[i]'(by have hs := b.size_eq; change b.data.size = n at hs; omega)

end Fixed

end Tox
