import Std.Async
import Std.Time
import Tox.Base.Time

/-!
Shared clock, sleep, timing, and selector helpers for the I/O layer and
event loops.
-/

namespace Tox.Io

open Std.Async

@[extern "tox_clock_micros"]
private opaque clockMicros : IO UInt64

/-- Read the current monotonic timestamp. This clock also counts while the device sleeps. -/
def readNow : IO Time :=
  return Time.ofMicros (← clockMicros).toNat

/-- Read the current wall-clock Unix timestamp in whole seconds. -/
def readUnix : IO UnixTime :=
  return UnixTime.ofSeconds (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat

/-- Read both the monotonic and wall-clock timestamps. -/
def readClock : IO Clock :=
  return ⟨← readNow, ← readUnix⟩

/-- Compute sleep time in milliseconds until `due`, rounded up and clamped to
`1..maxMs`. Returns `maxMs` when `due` is `none`. -/
def waitMs (now : Time) (due : Option Time) (maxMs : Nat := 60_000) : Nat :=
  match due with
  | none => maxMs
  | some t =>
    let ms := (Time.ofMicros (t.since now).us).toMillisCeil
    max (min ms maxMs) 1

/-- Running step count and duration totals in nanoseconds. -/
structure StepTiming where
  count : Nat := 0
  totalNs : Nat := 0
  worstNs : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace StepTiming

/-- Record one step that took `elapsedNs` nanoseconds. -/
def record (t : StepTiming) (elapsedNs : Nat) : StepTiming :=
  { count := t.count + 1
    totalNs := t.totalNs + elapsedNs
    worstNs := max t.worstNs elapsedNs }

end StepTiming

/-- Map an infallible action over a selector result. The action runs only after
the selector wins. -/
def mapSelectorM (inner : Selector α) (f : α → BaseIO β) : Selector β :=
  { tryFn := do
      match ← inner.tryFn with
      | some a => return some (← f a)
      | none => return none
    registerFn := fun waiter => do
      let promise ← IO.Promise.new
      inner.registerFn (waiter.withPromise promise)
      discard <| BaseIO.mapTask (sync := true) (t := promise.result?) fun
        | some (.ok a) => do
          waiter.promise.resolve (.ok (← f a))
        | some (.error e) => waiter.promise.resolve (.error e)
        | none => pure ()
    unregisterFn := inner.unregisterFn }

/-- Map a pure function over a selector result. -/
def mapSelector (inner : Selector α) (f : α → β) : Selector β :=
  mapSelectorM inner (fun a => pure (f a))

end Tox.Io
