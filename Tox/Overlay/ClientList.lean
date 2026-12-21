import Tox.Crypto.Key

/-! Fixed-capacity list of the DHT nodes closest to a base key, sorted nearest-first. -/

namespace Tox.Overlay

open Crypto

/-- At most `capacity` nodes sorted nearest-first by XOR distance from `base`.
If `base` is in the list, it comes first. -/
structure ClientList (β : Type) [WireBytes β] (α : Type) where
  base : PublicKey β .node
  capacity : Nat
  entries : Array (PublicKey β .node × α)
  size_le : entries.size ≤ capacity

namespace ClientList

section Basic

variable {β α : Type} [WireBytes β]

def empty (base : PublicKey β .node) (capacity : Nat) : ClientList β α :=
  ⟨base, capacity, #[], Nat.zero_le _⟩

def size (l : ClientList β α) : Nat :=
  l.entries.size

def isFull (l : ClientList β α) : Bool :=
  l.size == l.capacity

def find? (l : ClientList β α) (key : PublicKey β .node) : Option α :=
  (l.entries.find? (·.1 == key)).map (·.2)

def contains (l : ClientList β α) (key : PublicKey β .node) : Bool :=
  l.entries.any (·.1 == key)

/-- Update the value for `key` if it is in the list. -/
def modify (l : ClientList β α) (key : PublicKey β .node) (f : α → α) : ClientList β α :=
  { l with
    entries := l.entries.map fun (k, v) => if k == key then (k, f v) else (k, v)
    size_le := by simpa using l.size_le }

/-- Apply `f` to every stored value. -/
def map (l : ClientList β α) (f : PublicKey β .node → α → α) : ClientList β α :=
  { l with
    entries := l.entries.map fun (k, v) => (k, f k v)
    size_le := by simpa using l.size_le }

/-- Remove `key` if present. -/
def remove (l : ClientList β α) (key : PublicKey β .node) : ClientList β α :=
  { l with
    entries := l.entries.filter (·.1 != key)
    size_le := Nat.le_trans (Array.size_filter_le ..) l.size_le }

end Basic

section Distance

variable {β σ α : Type} [WireBytes β] [Primitives β σ]

/-- True when the list has room or `key` isn't further away than all stored nodes. All keys in the
list are in reach. -/
def inReach (l : ClientList β α) (key : PublicKey β .node) : Bool :=
  l.capacity != 0 &&
    (!l.isFull || l.entries.back?.any (PublicKey.compareDistance l.base key ·.1 != .gt))

/-- True when `key` is absent and `inReach`. We look at the distance first. It's enough for most
keys, and we do this for all searches whenever we hear of a node. -/
def viable (l : ClientList β α) (key : PublicKey β .node) : Bool :=
  l.inReach key && !l.contains key

/-- Add a node or replace an existing value, dropping the furthest node when full. -/
def insert (l : ClientList β α) (key : PublicKey β .node) (value : α) : ClientList β α :=
  if l.contains key then l.modify key fun _ => value
  else
    let closer := l.entries.takeWhile (PublicKey.compareDistance l.base ·.1 key == .lt)
    let further := l.entries.extract closer.size l.entries.size
    { l with
      entries := (closer ++ #[(key, value)] ++ further).extract 0 l.capacity
      size_le := by simp; omega }

end Distance

end ClientList

end Tox.Overlay
