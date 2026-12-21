import Std.Data.TreeMap
import Std.Data.TreeSet
import Tox.Base.Time

/-!
Deadline index with firing windows. Each key stores an earliest eligible time
and a latest deadline. Waking for the soonest latest deadline also runs other
eligible keys so flexible work shares wake-ups.
-/

namespace Tox.Framework

/-- Lexicographic order on `(Time, k)` entries in a schedule. -/
def cmpScheduleEntry [Ord k] (a b : Time × k) : Ordering :=
  (compare a.1 b.1).then (compare a.2 b.2)

/-- Schedule mapping each key to a firing window, indexed by both endpoints. -/
structure Schedule (k : Type) [Ord k] where
  private mk ::
  private windows : Std.TreeMap k Interval := {}
  private byEarliest : Std.TreeSet (Time × k) cmpScheduleEntry := {}
  private byLatest : Std.TreeSet (Time × k) cmpScheduleEntry := {}

namespace Schedule

variable {k : Type} [Ord k]

def empty : Schedule k := {}

instance : Inhabited (Schedule k) := ⟨empty⟩

def size (s : Schedule k) : Nat :=
  s.windows.size

def interval? (s : Schedule k) (key : k) : Option Interval :=
  s.windows[key]?

/-- Remove any scheduled window for `key`. -/
def cancel (s : Schedule k) (key : k) : Schedule k :=
  match s.windows[key]? with
  | none => s
  | some w =>
    { windows := s.windows.erase key
      byEarliest := s.byEarliest.erase (w.earliest, key)
      byLatest := s.byLatest.erase (w.latest, key) }

/-- Set or replace the window for `key`. -/
def set (s : Schedule k) (key : k) (w : Interval) : Schedule k :=
  if s.windows[key]? == some w then s
  else
    let s := s.cancel key
    { windows := s.windows.insert key w
      byEarliest := s.byEarliest.insert (w.earliest, key)
      byLatest := s.byLatest.insert (w.latest, key) }

/-- Set the window for `key`, or cancel it when `w` is `none`. -/
def update (s : Schedule k) (key : k) (w : Option Interval) : Schedule k :=
  match w with
  | some w => s.set key w
  | none => s.cancel key

def «at» (s : Schedule k) (key : k) (t : Time) : Schedule k :=
  s.set key (Interval.at t)

def within (s : Schedule k) (key : k) (earliest latest : Time) : Schedule k :=
  s.set key (Interval.within earliest latest)

/-- Soonest latest deadline across all scheduled keys. -/
def next (s : Schedule k) : Option Time :=
  s.byLatest.min?.map (·.1)

/-- Soonest earliest eligible time across all scheduled keys. -/
def nextEarliest (s : Schedule k) : Option Time :=
  s.byEarliest.min?.map (·.1)

/-- Collect all keys with `earliest <= now` in earliest-start order without
scanning later entries. -/
def eligible (s : Schedule k) (now : Time) : Array k :=
  go s.byEarliest.size s.byEarliest #[]
where
  go : Nat → Std.TreeSet (Time × k) cmpScheduleEntry → Array k → Array k
    | 0, _, acc => acc
    | n + 1, set, acc =>
      match set.min? with
      | some (t, key) =>
        if t ≤ now then go n (set.erase (t, key)) (acc.push key)
        else acc
      | none => acc

end Schedule

end Tox.Framework
