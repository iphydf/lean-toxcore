import Tox.Framework.Program
import Tox.Framework.Schedule

/-!
Declared deadlines and indexed families of timed members.

Each member exposes deadlines as a pure function of the member state. `TimerQueue`
updates the `Schedule` whenever a member is inserted, modified, or removed.
`Timed.handleTimer` snapshots eligible keys once and re-reads state before firing each
kind, so every `(key, kind)` runs at most once per wake-up and termination needs
no fuel.
-/

namespace Tox.Framework

/-- Combined window (minimum earliest and minimum latest) across all `kinds`. -/
def Deadlines.combine (kinds : List κ) (due : κ → μ → Option Interval) (m : μ) : Option Interval :=
  kinds.foldl (fun acc k => Interval.mergeOption acc (due k m)) none

/-- Pure deadline specification for a value of type `μ` with timer kinds `κ`. -/
structure Deadlines (μ κ : Type) where
  kinds : List κ
  due : κ → μ → Option Interval
  /-- Get the combined window. If a value changes with each packet, write a faster version. -/
  intervalOf : μ → Option Interval := Deadlines.combine kinds due
  intervalOf_eq : intervalOf = Deadlines.combine kinds due := by rfl

namespace Deadlines

def latest (d : Deadlines μ κ) (m : μ) : Option Time :=
  (d.intervalOf m).map (·.latest)

def earliest (d : Deadlines μ κ) (m : μ) : Option Time :=
  (d.intervalOf m).map (·.earliest)

def isEligible (d : Deadlines μ κ) (now : Time) (kind : κ) (m : μ) : Bool :=
  (d.due kind m).any (·.eligible now)

end Deadlines

/-- Map of timed members keyed by `k`, kept in sync with a `Schedule`. -/
structure TimerQueue (k μ : Type) [Ord k] {κ : Type} (d : Deadlines μ κ) where
  private mk ::
  private members : Std.TreeMap k μ := {}
  private schedule : Schedule k := .empty

namespace TimerQueue

variable {k μ κ : Type} [Ord k] {d : Deadlines μ κ}

def empty : TimerQueue k μ d := {}

instance : Inhabited (TimerQueue k μ d) := ⟨empty⟩

def size (f : TimerQueue k μ d) : Nat := f.members.size
def isEmpty (f : TimerQueue k μ d) : Bool := f.members.isEmpty
def contains (f : TimerQueue k μ d) (key : k) : Bool := f.members.contains key
def get? (f : TimerQueue k μ d) (key : k) : Option μ := f.members[key]?
def minEntry? (f : TimerQueue k μ d) : Option (k × μ) := f.members.minEntry?

/-- Insert or replace `key` and refresh its schedule entry. -/
def insert (f : TimerQueue k μ d) (key : k) (m : μ) : TimerQueue k μ d :=
  { members := f.members.insert key m
    schedule := f.schedule.update key (d.intervalOf m) }

/-- Remove `key` and cancel its schedule entry. -/
def erase (f : TimerQueue k μ d) (key : k) : TimerQueue k μ d :=
  { members := f.members.erase key
    schedule := f.schedule.cancel key }

/-- Update an existing member and refresh its schedule entry. -/
def modify (f : TimerQueue k μ d) (key : k) (change : μ → μ) : TimerQueue k μ d :=
  match f.members[key]? with
  | some m => f.insert key (change m)
  | none => f

/-- Keep only members satisfying `p`, updating the schedule for removed keys. -/
def filter (f : TimerQueue k μ d) (p : k → μ → Bool) : TimerQueue k μ d :=
  let drop := f.members.foldl (init := #[]) fun acc key m =>
    if p key m then acc else acc.push key
  drop.foldl erase f

def foldl (f : TimerQueue k μ d) (step : α → k → μ → α) (init : α) : α :=
  f.members.foldl step init

def toArray (f : TimerQueue k μ d) : Array (k × μ) := f.members.toArray
def keys (f : TimerQueue k μ d) : Array k := f.members.foldl (fun acc key _ => acc.push key) #[]
def values (f : TimerQueue k μ d) : Array μ := f.members.foldl (fun acc _ m => acc.push m) #[]

/-- Soonest latest deadline across all members. -/
def latest (f : TimerQueue k μ d) : Option Time := f.schedule.next

/-- Soonest earliest eligible time across all members. -/
def earliest (f : TimerQueue k μ d) : Option Time := f.schedule.nextEarliest

/-- Keys with at least one deadline eligible at `now`. -/
def eligible (f : TimerQueue k μ d) (now : Time) : Array k := f.schedule.eligible now

/-- Check that every member matches its indexed window (for tests). -/
def indexValid (f : TimerQueue k μ d) : Bool :=
  let (ok, expected) := f.members.foldl (init := (true, 0)) fun (ok, n) key m =>
    let w := d.intervalOf m
    (ok && f.schedule.interval? key == w, if w.isSome then n + 1 else n)
  ok && f.schedule.size == expected

end TimerQueue

/-- A `TimerQueue` bounded to at most `cap` members. -/
structure BoundedTimerQueue (cap : Nat) (k μ : Type) [Ord k] {κ : Type} (d : Deadlines μ κ) where
  queue : TimerQueue k μ d
  size_le : queue.size ≤ cap

namespace BoundedTimerQueue

variable {cap : Nat} {k μ κ : Type} [Ord k] {d : Deadlines μ κ}

def empty : BoundedTimerQueue cap k μ d :=
  ⟨TimerQueue.empty, by simp [TimerQueue.empty, TimerQueue.size]⟩

instance : Inhabited (BoundedTimerQueue cap k μ d) := ⟨empty⟩

def size (f : BoundedTimerQueue cap k μ d) : Nat := f.queue.size
def isEmpty (f : BoundedTimerQueue cap k μ d) : Bool := f.queue.isEmpty
def isFull (f : BoundedTimerQueue cap k μ d) : Bool := f.queue.size ≥ cap
def contains (f : BoundedTimerQueue cap k μ d) (key : k) : Bool := f.queue.contains key
def get? (f : BoundedTimerQueue cap k μ d) (key : k) : Option μ := f.queue.get? key
def latest (f : BoundedTimerQueue cap k μ d) : Option Time := f.queue.latest
def earliest (f : BoundedTimerQueue cap k μ d) : Option Time := f.queue.earliest
def foldl (f : BoundedTimerQueue cap k μ d) (step : α → k → μ → α) (init : α) : α :=
  f.queue.foldl step init
def toArray (f : BoundedTimerQueue cap k μ d) : Array (k × μ) := f.queue.toArray
def values (f : BoundedTimerQueue cap k μ d) : Array μ := f.queue.values
def keys (f : BoundedTimerQueue cap k μ d) : Array k := f.queue.keys

/-- Insert or replace `key`. Returns `some (key, m)` when full and absent. -/
def insert (f : BoundedTimerQueue cap k μ d) (key : k) (m : μ) :
    BoundedTimerQueue cap k μ d × Option (k × μ) :=
  if f.queue.size < cap || f.queue.contains key then
    let next := f.queue.insert key m
    if h : next.size ≤ cap then (⟨next, h⟩, none)
    else (f, some (key, m))
  else (f, some (key, m))

def erase (f : BoundedTimerQueue cap k μ d) (key : k) : BoundedTimerQueue cap k μ d :=
  let next := f.queue.erase key
  if h : next.size ≤ cap then ⟨next, h⟩ else f

def modify (f : BoundedTimerQueue cap k μ d) (key : k) (change : μ → μ) :
    BoundedTimerQueue cap k μ d :=
  match f.queue.get? key with
  | some m => (f.insert key (change m)).1
  | none => f

def filter (f : BoundedTimerQueue cap k μ d) (p : k → μ → Bool) : BoundedTimerQueue cap k μ d :=
  let next := f.queue.filter p
  if h : next.size ≤ cap then ⟨next, h⟩ else f

end BoundedTimerQueue

/-- Deadlines and firing handler for the members of a timer queue inside layer state `st`. -/
structure Timed (β σ : Type) [WireBytes β] (below : Interface) (ε st k μ κ : Type) where
  deadlines : Deadlines μ κ
  fire : k → κ → Handler β σ below ε st Unit

namespace Timed

variable {β σ : Type} [WireBytes β] {below : Interface} {ε st k μ κ : Type} [Ord k]

/-- Fire every eligible `(key, kind)` once, re-reading state before each kind. Log an
error if a timer violates the `fire` law and stays eligible. -/
def handleTimer [Repr κ] (t : Timed β σ below ε st k μ κ)
    (getF : st → TimerQueue k μ t.deadlines) : Handler β σ below ε st Unit := do
  let now ← Handler.now
  let isDue (s : st) (key : k) (kind : κ) : Bool :=
    ((getF s).get? key).any (t.deadlines.isEligible now kind)
  for key in (getF (← get)).eligible now do
    for kind in t.deadlines.kinds do
      if isDue (← get) key kind then
        t.fire key kind
        if isDue (← get) key kind then
          Handler.log .error s!"timer {repr kind} stayed eligible after it fired"

end Timed

/-- Deadlines and firing handler for a single layer-wide state value. -/
structure SoloTimed (β σ : Type) [WireBytes β] (below : Interface) (ε st κ : Type) where
  deadlines : Deadlines st κ
  fire : κ → Handler β σ below ε st Unit

namespace SoloTimed

variable {β σ : Type} [WireBytes β] {below : Interface} {ε st κ : Type}

def latest (t : SoloTimed β σ below ε st κ) (s : st) : Option Time :=
  t.deadlines.latest s

def earliest (t : SoloTimed β σ below ε st κ) (s : st) : Option Time :=
  t.deadlines.earliest s

/-- Fire every eligible `kind` once. Log an error if a timer violates the `fire` law and
stays eligible. -/
def handleTimer [Repr κ] (t : SoloTimed β σ below ε st κ) : Handler β σ below ε st Unit := do
  let now ← Handler.now
  for kind in t.deadlines.kinds do
    if t.deadlines.isEligible now kind (← get) then
      t.fire kind
      if t.deadlines.isEligible now kind (← get) then
        Handler.log .error s!"timer {repr kind} stayed eligible after it fired"

end SoloTimed

end Tox.Framework
