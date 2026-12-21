import Std.Data.TreeMap

/-!
Bounded arrays and maps for collections that peers can fill. Insertion returns
the value that did not fit so the caller decides how to handle overflow.
-/

namespace Tox

/-- An array of at most `cap` elements. -/
structure BoundedArray (cap : Nat) (α : Type) where
  items : Array α
  size_le : items.size ≤ cap
  deriving DecidableEq, Repr

namespace BoundedArray

def empty : BoundedArray cap α :=
  ⟨#[], Nat.zero_le _⟩

instance : Inhabited (BoundedArray cap α) := ⟨empty⟩

def size (c : BoundedArray cap α) : Nat := c.items.size
def isEmpty (c : BoundedArray cap α) : Bool := c.items.isEmpty
def isFull (c : BoundedArray cap α) : Bool := c.items.size ≥ cap

/-- Check that `items` fits within `cap`. -/
def ofArray? (items : Array α) : Option (BoundedArray cap α) :=
  if h : items.size ≤ cap then some ⟨items, h⟩ else none

/-- Keep the first `cap` elements. -/
def truncate (items : Array α) : BoundedArray cap α :=
  ⟨items.extract 0 cap, by simp; omega⟩

/-- Append `x` if there is room. Otherwise return `c` unchanged and `some x`. -/
def push (c : BoundedArray cap α) (x : α) : BoundedArray cap α × Option α :=
  if h : c.items.size < cap then
    (⟨c.items.push x, by simp; omega⟩, none)
  else
    (c, some x)

/-- Append `x`, dropping the oldest element when full. Returns the dropped
element, or `some x` when `cap` is 0. -/
def pushEvictOldest (c : BoundedArray cap α) (x : α) : BoundedArray cap α × Option α :=
  if h : c.items.size < cap then
    (⟨c.items.push x, by simp; omega⟩, none)
  else if h0 : 0 < c.items.size then
    let dropped := c.items[0]
    let rest := c.items.extract 1 c.items.size
    (⟨rest.push x, by have := c.size_le; simp [rest]; omega⟩, some dropped)
  else
    (c, some x)

/-- Replace the element at `i` when `i` is in bounds. -/
def setIfInBounds (c : BoundedArray cap α) (i : Nat) (x : α) : BoundedArray cap α :=
  if h : i < c.items.size then
    ⟨c.items.set i x h, by simp [c.size_le]⟩
  else c

/-- Remove elements that do not satisfy `p`. -/
def filter (c : BoundedArray cap α) (p : α → Bool) : BoundedArray cap α :=
  ⟨c.items.filter p, Nat.le_trans Array.size_filter_le c.size_le⟩

/-- Transform each element without changing the length. -/
def map (c : BoundedArray cap α) (f : α → β) : BoundedArray cap β :=
  ⟨c.items.map f, by simp [c.size_le]⟩

/-- Remove the first element equal to `x`. -/
def erase [BEq α] (c : BoundedArray cap α) (x : α) : BoundedArray cap α :=
  ⟨c.items.erase x, Nat.le_trans Array.size_erase_le c.size_le⟩

/-- Remove the element at `i` when `i` is in bounds. -/
def eraseIdx (c : BoundedArray cap α) (i : Nat) : BoundedArray cap α :=
  if h : i < c.items.size then
    ⟨c.items.eraseIdx i h, by have := c.size_le; simp; omega⟩
  else c

def get? (c : BoundedArray cap α) (i : Nat) : Option α := c.items[i]?
def contains [BEq α] (c : BoundedArray cap α) (x : α) : Bool := c.items.contains x
def any (c : BoundedArray cap α) (p : α → Bool) : Bool := c.items.any p
def all (c : BoundedArray cap α) (p : α → Bool) : Bool := c.items.all p
def find? (c : BoundedArray cap α) (p : α → Bool) : Option α := c.items.find? p
def foldl (c : BoundedArray cap α) (f : β → α → β) (init : β) : β := c.items.foldl f init
def toList (c : BoundedArray cap α) : List α := c.items.toList

/-- Sort elements in ascending order of `le` without changing the length. -/
def sort (c : BoundedArray cap α) (le : α → α → Bool) : BoundedArray cap α :=
  ⟨(c.items.toList.mergeSort le).toArray, by simp [c.size_le]⟩

end BoundedArray

/-- An ordered map of at most `cap` entries. -/
structure BoundedMap (cap : Nat) (k v : Type) [Ord k] where
  entries : Std.TreeMap k v
  size_le : entries.size ≤ cap

namespace BoundedMap

variable {cap : Nat} {k v : Type} [Ord k]

def empty : BoundedMap cap k v :=
  ⟨{}, by simp⟩

instance : Inhabited (BoundedMap cap k v) := ⟨empty⟩

def size (m : BoundedMap cap k v) : Nat := m.entries.size
def isEmpty (m : BoundedMap cap k v) : Bool := m.entries.isEmpty
def isFull (m : BoundedMap cap k v) : Bool := m.entries.size ≥ cap
def contains (m : BoundedMap cap k v) (key : k) : Bool := m.entries.contains key
def get? (m : BoundedMap cap k v) (key : k) : Option v := m.entries[key]?
def minEntry? (m : BoundedMap cap k v) : Option (k × v) := m.entries.minEntry?
def maxEntry? (m : BoundedMap cap k v) : Option (k × v) := m.entries.maxEntry?
def foldl (m : BoundedMap cap k v) (f : β → k → v → β) (init : β) : β := m.entries.foldl f init
def toList (m : BoundedMap cap k v) : List (k × v) := m.entries.toList
def toArray (m : BoundedMap cap k v) : Array (k × v) := m.entries.toArray

/-- Insert or replace `key`. If `key` is absent and the map is full, return `m`
unchanged and `some (key, value)`. -/
def insert (m : BoundedMap cap k v) (key : k) (value : v) :
    BoundedMap cap k v × Option (k × v) :=
  let next := m.entries.insert key value
  if h : next.size ≤ cap then
    (⟨next, h⟩, none)
  else
    (m, some (key, value))

/-- Update an existing entry. If `key` is absent, return `m` unchanged. -/
def modify (m : BoundedMap cap k v) (key : k) (f : v → v) : BoundedMap cap k v :=
  match m.entries[key]? with
  | none => m
  | some v => (m.insert key (f v)).1

/-- Remove `key` if present. -/
def erase (m : BoundedMap cap k v) (key : k) : BoundedMap cap k v :=
  let next := m.entries.erase key
  if h : next.size ≤ cap then ⟨next, h⟩ else m

/-- Keep only entries that satisfy `p`. -/
def filter (m : BoundedMap cap k v) (p : k → v → Bool) : BoundedMap cap k v :=
  let next := m.entries.filter p
  if h : next.size ≤ cap then ⟨next, h⟩ else m

end BoundedMap

end Tox
