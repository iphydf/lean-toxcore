import Tox.Base.BoundedArray

/-!
Sliding window of numbered packets using 32-bit sequence numbers modulo 2^32.

The window covers the half-open range `[start, stop)` with at most
`windowCapacity` sequence numbers and tracks the total stored byte count.
Named `SeqWindow` so it does not shadow the deadline `Tox.Window`.
-/

namespace Tox.Session

/-- Maximum span of a session send or receive window (peer-enforced). -/
def windowCapacity : Nat := 32768

/-- Number of received packets that can wait for all peers together. -/
def maxUndelivered : Nat := 2 * windowCapacity

/-- Number of received packets that each peer always has room for. -/
def minRoom : Nat := 64

/-- One occupied slot together with its accounted byte size. -/
structure SeqEntry (α : Type) where
  value : α
  bytes : Nat
  deriving DecidableEq, Repr

/-- Bounded sliding window over `[start, stop)` modulo 2^32. -/
structure SeqWindow (α : Type) where
  private mk ::
  start : UInt32
  stop : UInt32
  slots : BoundedMap windowCapacity UInt32 (SeqEntry α)
  bytes : Nat
  span_le : (stop - start).toNat ≤ windowCapacity

namespace SeqWindow

variable {α : Type}

/-- Empty window anchored at `start`. -/
def empty (start : UInt32 := 0) : SeqWindow α :=
  ⟨start, start, .empty, 0, by simp [windowCapacity]⟩

instance : Inhabited (SeqWindow α) := ⟨empty⟩

/-- Empty window spanning `[start, stop)`, or `none` if wider than
`windowCapacity`. -/
def ofRange? (start stop : UInt32) : Option (SeqWindow α) :=
  if h : (stop - start).toNat ≤ windowCapacity then
    some ⟨start, stop, .empty, 0, h⟩
  else none

/-- Proof that the number of stored slots never exceeds `windowCapacity`. -/
theorem size_le (w : SeqWindow α) : w.slots.size ≤ windowCapacity :=
  w.slots.size_le

/-- Number of sequence numbers covered by `[start, stop)`, including gaps. -/
@[inline] def span (w : SeqWindow α) : Nat :=
  (w.stop - w.start).toNat

/-- Number of sequence numbers remaining before the window is full. -/
@[inline] def free (w : SeqWindow α) : Nat :=
  windowCapacity - w.span

/-- Number of occupied slots currently stored. -/
@[inline] def count (w : SeqWindow α) : Nat :=
  w.slots.size

@[inline] def isEmpty (w : SeqWindow α) : Bool :=
  w.start == w.stop

/-- True when at least one sequence number in `[start, stop)` is absent. -/
@[inline] def hasGaps (w : SeqWindow α) : Bool :=
  w.slots.size < w.span

@[inline] def contains (w : SeqWindow α) (number : UInt32) : Bool :=
  w.slots.contains number

@[inline] def get? (w : SeqWindow α) (number : UInt32) : Option α :=
  (w.slots.get? number).map (·.value)

/-- Return the value at `start` when the window is non-empty and occupied. -/
@[inline] def peek? (w : SeqWindow α) : Option α :=
  if w.start == w.stop then none else w.get? w.start

/-- Insert `value` at `number`, advancing `stop` when needed. Returns `none` if
`number` is outside `[start, start + windowCapacity)` or already occupied. -/
def insert (w : SeqWindow α) (number : UInt32) (value : α) (entryBytes : Nat := 0) :
    Option (SeqWindow α) :=
  let off := (number - w.start).toNat
  if off ≥ windowCapacity then none
  else
    let nextStop := if off ≥ w.span then number + 1 else w.stop
    if h : (nextStop - w.start).toNat ≤ windowCapacity then
      let (slots, _) := w.slots.insert number ⟨value, entryBytes⟩
      -- If there aren't more slots now, the number was occupied.
      if slots.size == w.slots.size then none
      else some ⟨w.start, nextStop, slots, w.bytes + entryBytes, h⟩
    else none

/-- Append `value` at `stop` and return the assigned sequence number. -/
def push (w : SeqWindow α) (value : α) (entryBytes : Nat := 0) :
    Option (UInt32 × SeqWindow α) :=
  if w.span ≥ windowCapacity then none
  else (w.insert w.stop value entryBytes).map (w.stop, ·)

/-- Remove and return the value at `start` if it is present. -/
def pop (w : SeqWindow α) : Option (α × SeqWindow α) :=
  if w.start == w.stop then none
  else
    match w.slots.get? w.start with
    | none => none
    | some entry =>
      let nextStart := w.start + 1
      if h : (w.stop - nextStart).toNat ≤ windowCapacity then
        some (entry.value, ⟨nextStart, w.stop, w.slots.erase w.start, w.bytes - entry.bytes, h⟩)
      else none

/-- Update the value at `number` if present, keeping its accounted byte size. -/
def modify (w : SeqWindow α) (number : UInt32) (f : α → α) : SeqWindow α :=
  ⟨w.start, w.stop, w.slots.modify number (fun e => { e with value := f e.value }),
    w.bytes, w.span_le⟩

/-- Remove and return the entry at `number` without changing `start` or `stop`. -/
def takeEntry (w : SeqWindow α) (number : UInt32) : Option (SeqEntry α) × SeqWindow α :=
  match w.slots.get? number with
  | none => (none, w)
  | some entry =>
    (some entry, ⟨w.start, w.stop, w.slots.erase number, w.bytes - entry.bytes, w.span_le⟩)

/-- Drop all slots before `number`, folding `step` over each removed entry in
no particular order. Returns `none` unless `number` is strictly after `start`
and at most `stop`. -/
def dropBeforeFold (w : SeqWindow α) (number : UInt32) (init : γ)
    (step : γ → UInt32 → α → Nat → γ) : Option (SeqWindow α × γ) :=
  let n := (number - w.start).toNat
  if n == 0 || n > w.span then none
  else if h : (w.stop - number).toNat ≤ windowCapacity then
    if w.slots.isEmpty then
      some (⟨number, w.stop, .empty, 0, h⟩, init)
    else if n == w.span then
      let acc := w.slots.foldl (fun acc k e => step acc k e.value e.bytes) init
      some (⟨number, w.stop, .empty, 0, h⟩, acc)
    else if w.slots.size * 2 < n then
      let (toDrop, acc, removedBytes) :=
        w.slots.foldl (init := (#[], init, 0)) fun (ks, acc, rb) k e =>
          if (k - w.start).toNat < n then
            (ks.push k, step acc k e.value e.bytes, rb + e.bytes)
          else (ks, acc, rb)
      let slots := toDrop.foldl BoundedMap.erase w.slots
      some (⟨number, w.stop, slots, w.bytes - removedBytes, h⟩, acc)
    else
      let (slots, bytes, acc) := go n w.start w.slots w.bytes init
      some (⟨number, w.stop, slots, bytes, h⟩, acc)
  else none
where
  go : Nat → UInt32 → BoundedMap windowCapacity UInt32 (SeqEntry α) → Nat → γ →
      BoundedMap windowCapacity UInt32 (SeqEntry α) × Nat × γ
    | 0, _, slots, bytes, acc => (slots, bytes, acc)
    | rem + 1, cur, slots, bytes, acc =>
      match slots.get? cur with
      | none => go rem (cur + 1) slots bytes acc
      | some e => go rem (cur + 1) (slots.erase cur) (bytes - e.bytes) (step acc cur e.value e.bytes)

/-- Advance `stop` to `number` if it lies in `[stop, start + windowCapacity]`. -/
def setStop (w : SeqWindow α) (number : UInt32) : Option (SeqWindow α) :=
  if h : (number - w.start).toNat ≤ windowCapacity then
    if (number - w.stop).toNat ≤ windowCapacity then
      some ⟨w.start, number, w.slots, w.bytes, h⟩
    else none
  else none

/-- Collect up to `limit` keys from `m` in modular sequence order starting at
`start`, without scanning unrelated keys. -/
def takeKeysFrom {cap : Nat} {v : Type} (m : BoundedMap cap UInt32 v)
    (start : UInt32) (limit : Nat) : Array UInt32 :=
  if limit == 0 || m.isEmpty then #[]
  else
    let hi := collectHi limit start #[]
    if hi.size < limit && start > 0 then
      collectLo (limit - hi.size) 0 start hi
    else hi
where
  collectHi : Nat → UInt32 → Array UInt32 → Array UInt32
    | 0, _, acc => acc
    | rem + 1, cur, acc =>
      match m.entries.getEntryGE? cur with
      | none => acc
      | some (k, _) =>
        let acc := acc.push k
        if k == 0xffffffff then acc else collectHi rem (k + 1) acc
  collectLo : Nat → UInt32 → UInt32 → Array UInt32 → Array UInt32
    | 0, _, _, acc => acc
    | rem + 1, cur, bound, acc =>
      match m.entries.getEntryGE? cur with
      | none => acc
      | some (k, _) =>
        if k < bound then collectLo rem (k + 1) bound (acc.push k) else acc

end SeqWindow

end Tox.Session
