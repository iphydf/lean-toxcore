/-! Byte strings with their length in the type. -/

namespace Tox

/-- A byte string of exactly `n` bytes. -/
structure Bytes (n : Nat) where
  data : ByteArray
  size_eq : data.size = n
  deriving DecidableEq, Hashable

namespace Bytes

/-- `n` zero bytes. -/
def zero (n : Nat) : Bytes n :=
  ⟨⟨Array.replicate n 0⟩, by simp [ByteArray.size]⟩

instance : Inhabited (Bytes n) := ⟨zero n⟩

/-- Check that `data` has `n` bytes. -/
def ofByteArray? (data : ByteArray) : Option (Bytes n) :=
  if h : data.size = n then some ⟨data, h⟩ else none

/-- Get the `n` bytes of `data` from `pos`. -/
def slice (data : ByteArray) (pos n : Nat) (h : pos + n ≤ data.size) : Bytes n :=
  ⟨data.extract pos (pos + n), by rw [ByteArray.size_extract]; omega⟩

/-- Get byte `i`. -/
def get (b : Bytes n) (i : Nat) (h : i < n := by omega) : UInt8 :=
  b.data[i]'(by rw [b.size_eq]; exact h)

/-- Compare as big-endian numbers. -/
def compare (a b : Bytes n) : Ordering :=
  go 0
where
  go (i : Nat) : Ordering :=
    if h : i < n then
      match Ord.compare (a.get i) (b.get i) with
      | .eq => go (i + 1)
      | o => o
    else .eq

instance : Ord (Bytes n) := ⟨compare⟩

end Bytes

private def hexDigit (x : UInt8) : Char :=
  Char.ofNat (if x < 10 then 48 + x.toNat else 87 + x.toNat)

private def hexValue? (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87).toUInt8
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55).toUInt8
  else none

/-- Write `data` as lower-case hex. -/
def toHex (data : ByteArray) : String :=
  data.foldl (fun s x => (s.push (hexDigit (x >>> 4))).push (hexDigit (x &&& 15))) ""

/-- Parse hex of either case. -/
def ofHex? (s : String) : Option ByteArray :=
  go s.toList .empty
where
  go : List Char → ByteArray → Option ByteArray
    | [], acc => some acc
    | hi :: lo :: rest, acc => do
      go rest (acc.push ((← hexValue? hi) <<< 4 ||| (← hexValue? lo)))
    | [_], _ => none

instance : Repr (Bytes n) := ⟨fun b _ => toHex b.data⟩

/-- Parse hex of exactly `n` bytes. -/
def Bytes.ofHex? (s : String) : Option (Bytes n) :=
  Tox.ofHex? s >>= Bytes.ofByteArray?

end Tox
