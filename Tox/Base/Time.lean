/-!
Clocks and durations for the pure core. I/O supplies both clocks once per
step. Monotonic time and Unix time are separate types so they cannot be mixed.
-/

namespace Tox

/-- A length of time in microseconds. -/
structure Duration where
  us : Nat
  deriving DecidableEq, Ord, Hashable, Repr, Inhabited

/-- Monotonic timestamp in microseconds. It never goes backwards. -/
structure Time where
  us : Nat
  deriving DecidableEq, Ord, Hashable, Repr, Inhabited

/-- Wall-clock Unix timestamp in whole seconds. -/
structure UnixTime where
  seconds : Nat
  deriving DecidableEq, Ord, Hashable, Repr, Inhabited

/-- Both clocks captured at the start of a step. -/
structure Clock where
  now : Time
  unix : UnixTime
  deriving DecidableEq, Repr, Inhabited

namespace Duration

def zero : Duration := ⟨0⟩
def micros (n : Nat) : Duration := ⟨n⟩
def millis (n : Nat) : Duration := ⟨n * 1000⟩
def seconds (n : Nat) : Duration := ⟨n * 1_000_000⟩
def minutes (n : Nat) : Duration := seconds (n * 60)
def hours (n : Nat) : Duration := minutes (n * 60)

def toMillis (d : Duration) : Nat := d.us / 1000
def toSeconds (d : Duration) : Nat := d.us / 1_000_000

instance : LT Duration := ⟨fun a b => a.us < b.us⟩
instance : LE Duration := ⟨fun a b => a.us ≤ b.us⟩
instance (a b : Duration) : Decidable (a < b) := inferInstanceAs (Decidable (a.us < b.us))
instance (a b : Duration) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.us ≤ b.us))

instance : Add Duration := ⟨fun a b => ⟨a.us + b.us⟩⟩
instance : Sub Duration := ⟨fun a b => ⟨a.us - b.us⟩⟩
instance : HMul Duration Nat Duration := ⟨fun d n => ⟨d.us * n⟩⟩
instance : HDiv Duration Nat Duration := ⟨fun d n => ⟨d.us / n⟩⟩

def min (a b : Duration) : Duration := if a ≤ b then a else b
def max (a b : Duration) : Duration := if a ≤ b then b else a

/-- Clamp a duration to at least one microsecond so deadlines always advance. -/
@[inline] def positive (d : Duration) : Duration := max d (micros 1)

instance : Min Duration := ⟨min⟩
instance : Max Duration := ⟨max⟩

end Duration

namespace Time

def ofMicros (n : Nat) : Time := ⟨n⟩
def ofMillis (n : Nat) : Time := ⟨n * 1000⟩
def ofSeconds (n : Nat) : Time := ⟨n * 1_000_000⟩

def toMillis (t : Time) : Nat := t.us / 1000

/-- Round up to the next millisecond so a millisecond host never wakes early. -/
def toMillisCeil (t : Time) : Nat := (t.us + 999) / 1000

def toSeconds (t : Time) : Nat := t.us / 1_000_000

instance : LT Time := ⟨fun a b => a.us < b.us⟩
instance : LE Time := ⟨fun a b => a.us ≤ b.us⟩
instance (a b : Time) : Decidable (a < b) := inferInstanceAs (Decidable (a.us < b.us))
instance (a b : Time) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.us ≤ b.us))

instance : HAdd Time Duration Time := ⟨fun t d => ⟨t.us + d.us⟩⟩
instance : HSub Time Duration Time := ⟨fun t d => ⟨t.us - d.us⟩⟩

/-- Elapsed duration from `earlier` to `later`, or zero if `earlier` is later. -/
def since (later earlier : Time) : Duration :=
  ⟨later.us - earlier.us⟩

def min (a b : Time) : Time := if a ≤ b then a else b
def max (a b : Time) : Time := if a ≤ b then b else a

instance : Min Time := ⟨min⟩
instance : Max Time := ⟨max⟩

/-- Return the earlier of two optional timestamps. -/
def earliest : Option Time → Option Time → Option Time
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- Return the later of two optional timestamps. -/
def latest : Option Time → Option Time → Option Time
  | some a, some b => some (max a b)
  | some a, none => some a
  | none, b => b

end Time

namespace UnixTime

def ofSeconds (n : Nat) : UnixTime := ⟨n⟩
def ofMillis (n : Nat) : UnixTime := ⟨n / 1000⟩
def toUInt64 (t : UnixTime) : UInt64 := t.seconds.toUInt64

instance : LT UnixTime := ⟨fun a b => a.seconds < b.seconds⟩
instance : LE UnixTime := ⟨fun a b => a.seconds ≤ b.seconds⟩
instance (a b : UnixTime) : Decidable (a < b) := inferInstanceAs (Decidable (a.seconds < b.seconds))
instance (a b : UnixTime) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.seconds ≤ b.seconds))

instance : HAdd UnixTime Nat UnixTime := ⟨fun t s => ⟨t.seconds + s⟩⟩

end UnixTime

/-- Allowed firing window for a deadline: earliest eligible time and latest
deadline. -/
structure Interval where
  earliest : Time
  latest : Time
  le : earliest ≤ latest
  deriving DecidableEq, Repr

namespace Interval

/-- An exact deadline with no slack. -/
def «at» (t : Time) : Interval :=
  ⟨t, t, Nat.le_refl _⟩

/-- A window from `earliest` to `latest`, clamping `latest` up if needed. -/
def within (earliest latest : Time) : Interval :=
  if h : earliest ≤ latest then ⟨earliest, latest, h⟩
  else ⟨earliest, earliest, Nat.le_refl _⟩

/-- A deadline at `latest` that may fire up to `slack` early, never before
`notBefore`. -/
def before (latest : Time) (slack : Duration) (notBefore : Option Time := none) : Interval :=
  let raw := latest - slack
  let start := match notBefore with
    | some floor => Time.max raw floor
    | none => raw
  within (Time.min start latest) latest

/-- Interval ending at `base + period.positive` that may fire up to `slack`
early, always strictly after `base`. -/
@[inline] def periodic (base : Time) (period slack : Duration) : Interval :=
  let step := period.positive
  before (base + step) slack (some (base + Duration.micros 1))

/-- Combine two windows by taking the minimum earliest and minimum latest time. -/
def merge (a b : Interval) : Interval :=
  within (Time.min a.earliest b.earliest) (Time.min a.latest b.latest)

def mergeOption : Option Interval → Option Interval → Option Interval
  | some a, some b => some (merge a b)
  | some a, none => some a
  | none, b => b

@[simp] theorem mergeOption_none (a : Option Interval) : mergeOption a none = a := by
  cases a <;> rfl

@[simp] theorem none_mergeOption (b : Option Interval) : mergeOption none b = b := by
  cases b <;> rfl

def eligible (w : Interval) (now : Time) : Bool :=
  w.earliest ≤ now

end Interval

/-- Bounded token bucket that refills lazily from monotonic time. A bucket with
`refilled = none` starts full on the first call to `take`. -/
structure TokenBucket where
  tokens : Nat := 0
  refilled : Option Time := none
  deriving DecidableEq, Repr

namespace TokenBucket

/-- Take `count` tokens after refilling up to `burst`. Returns `none` if there are fewer. -/
def take (b : TokenBucket) (burst : Nat) (period : Duration) (now : Time) (count : Nat := 1) :
    Option TokenBucket :=
  let (tokens, refilled) := match b.refilled with
    | none => (burst, now)
    | some last =>
      let step := period.positive.us
      let earned := (now.since last).us / step
      if b.tokens + earned ≥ burst then (burst, now)
      else if earned == 0 then (b.tokens, last)
      else (b.tokens + earned, last + Duration.micros (earned * step))
  if tokens < count then none else some { tokens := tokens - count, refilled := some refilled }

end TokenBucket

end Tox
