import Tox.Base.BoundedArray
import Tox.Base.Time

/-!
How fast we send to a peer. This is the congestion control of the Tox specification.

We measure how fast our packets arrive and how long they need, and send about that fast. Weak
Wi-Fi loses packets while the line is almost empty, and a mobile network gets slower without
losing any. So a lost packet alone doesn't make us slower.

All numbers are whole. Rates are milli-packets per second, and credit is counted in billionths
of a packet, so no fraction gets lost.
-/

namespace Tox.Session

/-- Packet rate in milli-packets per second (1000 equals 1 packet per second). -/
structure Rate where
  milliPps : Nat
  deriving DecidableEq, Ord, Repr, Inhabited

namespace Rate

/-- Milli-packets per second times microseconds for one packet. -/
def scale : Nat := 1_000_000_000

/-- Get the rate of `packets` in this time. -/
def of (packets : Nat) (time : Duration) : Rate := ⟨packets * scale / time.positive.us⟩

/-- Get the credit for this time in billionths of a packet. -/
def over (r : Rate) (time : Duration) : Nat := r.milliPps * time.us

/-- Get the time for one packet. -/
def spacing (r : Rate) : Duration := .micros (scale / max 1 r.milliPps)

/-- Multiply with a fraction. -/
def times (r : Rate) (num den : Nat) : Rate := ⟨r.milliPps * num / den⟩

instance : Max Rate := ⟨fun a b => ⟨max a.milliPps b.milliPps⟩⟩
instance : Min Rate := ⟨fun a b => ⟨min a.milliPps b.milliPps⟩⟩

end Rate

/-- State of the connection when a packet left. -/
structure Departure where
  time : Time
  /-- Number of packets that had arrived. -/
  arrived : Nat
  /-- Time of the last report that something had arrived. -/
  heard : Time
  /-- Time when the newest packet that had arrived left. -/
  newest : Time
  /-- The client had nothing more to send. -/
  idle : Bool
  deriving DecidableEq, Repr

/-- Report of the peer on our packets. -/
structure Report where
  /-- Number of packets that have arrived. -/
  arrived : Nat := 0
  /-- Departure of the newest packet that has arrived. -/
  newest : Option Departure := none
  /-- Departure of the newest one that we sent only once. -/
  once : Option Departure := none
  /-- Number of packets that we have to send again. -/
  lost : Nat := 0
  deriving DecidableEq, Repr

namespace Report

/-- Return the later departure. -/
def later (a b : Option Departure) : Option Departure :=
  match a, b with
  | some x, some y => if y.time < x.time then a else b
  | some _, none => a
  | none, _ => b

/-- Count a packet as arrived. -/
def add (r : Report) (departure : Option Departure) (sentOnce : Bool) : Report :=
  { r with
    arrived := r.arrived + 1
    newest := later r.newest departure
    once := if sentOnce then later r.once departure else r.once }

def append (a b : Report) : Report :=
  { arrived := a.arrived + b.arrived
    newest := later a.newest b.newest
    once := later a.once b.once
    lost := a.lost + b.lost }

instance : Append Report := ⟨append⟩

end Report

/-- Count of our packets on the way to the peer. -/
structure Flight where
  packets : Nat
  /-- Number of packets that we couldn't send yet, for example because the relay is busy. -/
  waiting : Nat := 0
  /-- The peer waits for a packet that got lost. -/
  missing : Bool
  deriving DecidableEq, Repr

/-- Shortest round trip of this period and of the one before. -/
structure Trips where
  since : Time
  current : Duration
  before : Option Duration := none
  deriving DecidableEq, Repr

namespace Trips

def shortest (t : Trips) : Duration :=
  t.before.elim t.current (min t.current)

/-- Add a round trip. Start a new period once this one is so long. -/
def add (period : Duration) (now : Time) (trip : Duration) : Option Trips → Trips
  | none => { since := now, current := trip }
  | some t =>
    if now < t.since + period then { t with current := min t.current trip }
    else if now < t.since + period * 2 then
      { since := now, current := trip, before := some t.current }
    else { since := now, current := trip }

end Trips

/-- How many packets had arrived at some time. -/
structure Mark where
  time : Time
  arrived : Nat
  deriving DecidableEq, Repr

/-- The kind of data that we send to all peers together. -/
inductive Load where
  /-- Files to one peer at most. -/
  | normal
  /-- Files to several peers. -/
  | severalFiles
  /-- Sound or video. -/
  | call
  deriving DecidableEq, Repr

/-- Mode for finding the best speed. The number counts its rounds, the current one included. -/
inductive PaceMode where
  | start
  | steady (rounds : Nat)
  | trying (rounds : Nat)
  deriving DecidableEq, Repr

/-- We never send less than this many packets in a round. -/
def leastPackets : Nat := 8

/-- This many packets may be on the way before we have measured anything. -/
def firstPackets : Nat := 16

/-- Lengths of the periods for the shortest and for recent round trips. -/
def longPeriod : Duration := .seconds 5
def shortPeriod : Duration := .millis 200

/-- We made a longer queue than this ourselves, so we slow down until it's gone. -/
def longQueue : Duration := .millis 20

/-- With a longer queue than this, the line is busy all the time. -/
def tooLongQueue : Duration := .millis 250

/-- If a queue stays longer than this, somebody else may fill it. -/
def standingQueue : Duration := .millis 100

/-- We don't check a longer queue than this, because all packets that we hear about left before we
slowed down. -/
def longestQueue : Duration := .seconds 2

/-- Period for the shortest round trip on the empty line. -/
def lowestPeriod : Duration := .seconds 60

/-- After so much time with unused room, the client has nothing more to send. -/
def idleAfter : Duration := .millis 100

/-- Time that some peers wait before they report a single packet. -/
def reportDelay : Duration := .millis 100

/-- We ask a silent peer again after this time at the latest. -/
def longestSilence : Duration := .seconds 2

/-- We forget the speed after so much time without a measurement. -/
def forgetAfter : Duration := longPeriod * 2

/-- We look at the losses again after this many packets. -/
def lossSample : Nat := 200

/-- Highest usual loss in parts per million. If we always lose more, we always send too fast. -/
def mostUsualLoss : Nat := 50_000

/-- Number of packets that we send at once. A longer burst doesn't fit into a short queue. -/
def burstPackets : Nat := 16

/-- Number of times that we remember the losses for. -/
def lossHistoryLen : Nat := 8

/-- A queue that doesn't go away. -/
structure Standing where
  /-- Somebody else fills it. -/
  isForeign : Bool := false
  /-- Time when we last checked that or had no such queue. -/
  checked : Time
  /-- Time when it was last longer than `standingQueue`. -/
  long : Time
  /-- Since when we send slowly to find out, and how long the queue was then. -/
  slow : Option (Time × Duration) := none
  deriving DecidableEq, Repr

structure Pacing where
  mode : PaceMode := .start
  /-- Best speed of this cycle. -/
  best : Rate := ⟨0⟩
  /-- Best speed of the cycle before. -/
  oldBest : Rate := ⟨0⟩
  /-- Speed to beat in a round of the start or in a try. -/
  toBeat : Rate := ⟨0⟩
  /-- Number of slow rounds of the start or of good tries in a row. -/
  tally : Nat := 0
  /-- End the round with a packet that left after this many had arrived. -/
  roundEnd : Nat := 0
  arrived : Nat := 0
  /-- Time of the last report that something had arrived. -/
  heard : Time
  /-- Departure of the newest packet that has arrived. -/
  newest : Time
  /-- Start of the current wait for a report. -/
  sent : Time
  /-- Number of times that the peer was silent since the last report. -/
  silences : Nat := 0
  /-- We learn nothing about the line from packets that left before this. -/
  since : Time
  /-- The limit is never lower. -/
  least : Nat := leastPackets
  /-- Time of the last measurement that counted. -/
  measured : Time
  shortest : Option Trips := none
  recent : Option Trips := none
  /-- The shortest round trips of the last two minutes. -/
  lowest : Option Trips := none
  average : Option Duration := none
  /-- Shortest round trip of this round. -/
  thisRound : Option Duration := none
  /-- Shortest round trip of the round before. -/
  lastRound : Option Duration := none
  /-- Number of reports in a row that came late. -/
  late : Nat := 0
  /-- Average time between two reports. -/
  interval : Duration := .millis 50
  mark : Mark
  oldMark : Mark
  standing : Standing
  /-- Time when we last compared our speed with a slower line. -/
  followed : Time
  /-- Packets since we last looked at the losses. -/
  lost : Nat := 0
  counted : Nat := 0
  /-- Losses in parts per million, newest first. -/
  losses : BoundedArray lossHistoryLen Nat := .empty
  /-- Credit in billionths of a packet. -/
  saved : Nat := leastPackets * Rate.scale
  refilled : Time
  /-- Time since when there has been room for new packets. -/
  roomSince : Option Time := none
  /-- The client had nothing more to send, until more packets than this have arrived. -/
  idleUntil : Option Nat := none
  load : Load := .normal
  deriving DecidableEq, Repr

namespace Pacing

def init (now : Time) : Pacing :=
  { heard := now, newest := now, sent := now, since := now, measured := now, followed := now
    refilled := now, standing := { checked := now, long := now }
    mark := ⟨now, 0⟩, oldMark := ⟨now, 0⟩ }

def inCall (p : Pacing) : Bool :=
  p.load == .call

def shortestTrip (p : Pacing) : Duration :=
  p.shortest.elim (.millis 100) Trips.shortest

/-- Get the duration of a round without a queue. -/
def roundTime (p : Pacing) : Duration :=
  p.shortestTrip + p.interval

/-- We haven't measured anything yet. -/
def isUnknown (p : Pacing) : Bool :=
  p.best.milliPps == 0 && p.oldBest.milliPps == 0

/-- Get the best speed. -/
def speed (p : Pacing) : Rate :=
  max (Rate.of leastPackets p.roundTime) (max p.best p.oldBest)

/-- Get the time that even the fastest packets have to wait. -/
def queue (p : Pacing) : Duration :=
  p.recent.elim .zero fun t => t.shortest - p.shortestTrip - p.speed.spacing

/-- Check if we should slow down for the queue. -/
def yields (p : Pacing) : Bool :=
  longQueue < p.queue && !p.standing.isForeign

/-- Get the rate at which we send. -/
def rate (p : Pacing) : Rate :=
  if p.standing.slow.isSome then p.speed.times 1 2
  else
    match p.mode with
    | .start => p.speed.times 2 1
    | .trying _ => p.speed.times 5 4
    | .steady _ =>
      let r := if p.yields then p.speed.times 17 20 else p.speed
      if p.inCall then r.times 4 5 else r

/-- Get the number of packets that may be on the way before we send a new one. -/
def limit (p : Pacing) (flight : Flight) : Nat :=
  let packets :=
    if p.isUnknown then firstPackets
    else
      let extra : Duration := if p.inCall then .zero else .millis 50
      -- We hear about later packets when the missing one has arrived.
      let hidden : Duration := if flight.missing then p.roundTime else .zero
      let halves := if p.mode == .start then 4 else if p.standing.isForeign then 3 else 2
      p.speed.over (p.roundTime + extra + hidden) * halves / (2 * Rate.scale)
  max p.least packets

/-- Get the number of packets that we may send now. This is for the missing ones. They don't
wait for the limit. -/
def credit (p : Pacing) : Nat :=
  p.saved / Rate.scale

/-- Get the number of new packets that we may send now. Those that wait go first. -/
def room (p : Pacing) (flight : Flight) : Nat :=
  min p.credit (p.limit flight - flight.packets) - flight.waiting

/-- Get the time when we have credit for the next packets. We wait for a few at once, so that we
don't wake up for each of them. -/
def nextCredit (p : Pacing) : Option Time :=
  let burst := max (burstPackets * Rate.scale) (p.rate.over (.millis 1))
  let few := max Rate.scale (min burst (p.rate.over (.millis 10)))
  let r := max 1 p.rate.milliPps
  if few ≤ p.saved then none else some (p.refilled + Duration.micros ((few - p.saved + r - 1) / r))

/-- Send a missing packet again if we last sent it longer ago than this. It depends on whether we
already sent it again. -/
def resendAfter (p : Pacing) (again : Bool) : Duration :=
  if again then p.average.getD (.seconds 1) else p.shortestTrip

/-- Get the time in which the peer should answer. -/
def patience (p : Pacing) : Duration :=
  p.resendAfter true * 2 + reportDelay

/-- The peer was silent for this time, but only needs longer to answer. If we send a packet again,
we can't measure how long. -/
def bePatient (p : Pacing) : Pacing :=
  { p with average := some p.patience }

/-- Get the time when the peer has been silent for too long. -/
def silentAt (p : Pacing) (flight : Flight) : Option Time :=
  if flight.packets == 0 then none
  else some (max p.heard p.sent + max p.patience (min longestSilence (p.patience * 2 ^ p.silences)))

/-- Get `since` for a report that arrives now. If the peer was silent for too long, that's the
current time. -/
def knownSince (p : Pacing) (now : Time) : Time :=
  if p.silences > 0 || max p.heard p.sent + p.patience < now then now else p.since

/-- Packets that left before this don't count as lost. If they got lost now, the peer would have
told us sooner. -/
def lostSince (p : Pacing) (now : Time) : Time :=
  max (p.knownSince now) (now - p.patience)

/-- Get the time when we have to wake up. If the limit holds us back, we wait for the next
report. -/
def due (p : Pacing) (flight : Flight) (hasUnsent : Bool) : Option Time :=
  let send := if hasUnsent || flight.packets < p.limit flight then p.nextCredit else none
  Time.earliest send (p.silentAt flight)

/-- Save up credit. Call this before asking for `credit` or `room`. -/
def refill (p : Pacing) (now : Time) (load : Load) (flight : Flight) : Pacing :=
  let p := { p with load }
  let p :=
    if !p.isUnknown && p.measured + forgetAfter < now then
      { p with
        mode := .start, best := ⟨0⟩, oldBest := ⟨0⟩, toBeat := ⟨0⟩, tally := 0, idleUntil := none }
    else p
  let most := max (leastPackets * Rate.scale) (p.rate.over (.millis 100))
  let saved := min most (p.saved + p.rate.over (now.since p.refilled))
  let p := { p with saved, refilled := now }
  -- Nobody used the room from the last time.
  let roomSince := if p.room flight > 0 then p.roomSince <|> some now else none
  let idle := roomSince.any (· + idleAfter ≤ now)
  -- While the peer is silent, the limit is higher.
  let usual := { p with least := leastPackets }.limit flight
  let idleUntil := if idle then some (p.arrived + min flight.packets usual) else p.idleUntil
  { p with roomSince, idleUntil }

/-- Note down a packet that leaves now. `flight` doesn't count it yet. -/
def depart (p : Pacing) (now : Time) (flight : Flight) : Departure × Pacing :=
  -- If nothing is on the way, a new measurement starts here. Until the next report, both times
  -- are the same.
  let p := if flight.packets == 0 then { p with heard := now, newest := now } else p
  let departure : Departure :=
    { time := now, arrived := p.arrived, heard := p.heard, newest := p.newest
      idle := p.idleUntil.any (p.arrived ≤ ·) }
  let sent := if p.heard ≤ p.sent then p.sent else now
  let p := { p with saved := p.saved - Rate.scale, sent }
  let isFull := p.room { flight with packets := flight.packets + 1 } == 0
  (departure, if isFull then { p with roomSince := none } else p)

/-- Allow two new packets and wait twice as long for the next report. -/
def silent (p : Pacing) (now : Time) (flight : Flight) : Pacing :=
  { p with sent := now, silences := p.silences + 1, least := flight.packets + 2 }

/-- Start again because the way to the peer changed. Packets that already left still count. -/
def onRouteChanged (p : Pacing) (now : Time) : Pacing :=
  { init now with
    arrived := p.arrived, roundEnd := p.arrived, load := p.load, average := p.average
    mark := ⟨now, p.arrived⟩, oldMark := ⟨now, p.arrived⟩ }

/-- Get how fast packets have arrived in the last 0.4 seconds. -/
def arriving (p : Pacing) (now : Time) : Option Rate :=
  let time := now.since p.oldMark.time
  if time < shortPeriod then none else some (Rate.of (p.arrived - p.oldMark.arrived) time)

/-- Add a new value with a weight of one eighth. -/
private def blend (old new : Duration) : Duration :=
  (old * 7 + new) / 8

/-- Count the packets of a report. -/
private def count (p : Pacing) (now : Time) (r : Report) : Pacing :=
  let arrived := p.arrived + r.arrived
  let isNewMark := p.mark.time + shortPeriod ≤ now
  let since := p.knownSince now
  let p :=
    { p with
      arrived
      lost := p.lost + r.lost
      counted := p.counted + r.lost + r.arrived
      silences := 0
      since
      recent := if p.since < since then none else p.recent
      least := leastPackets
      mark := if isNewMark then ⟨now, arrived⟩ else p.mark
      oldMark := if isNewMark then p.mark else p.oldMark }
  if r.arrived == 0 then p
  else
    let interval :=
      if p.heard == p.newest then p.interval
      else blend p.interval (max (.millis 10) (min (.seconds 1) (now.since p.heard)))
    { p with interval, heard := now, newest := r.newest.elim p.newest (max p.newest ·.time) }

/-- Add the round trip of a packet that we sent only once. If it says nothing about the line, it
only counts for the average. -/
private def addTrip (p : Pacing) (now : Time) (r : Report) : Pacing :=
  r.once.elim p fun d =>
    let trip := (now.since d.time).positive
    let averaged (trip : Duration) : Pacing :=
      { p with average := some (p.average.elim trip (blend · trip)) }
    if d.time < p.since then averaged (min p.patience trip)
    else
      { averaged trip with
        shortest := some (Trips.add longPeriod now trip p.shortest)
        recent := some (Trips.add shortPeriod now trip p.recent)
        lowest := some (Trips.add lowestPeriod now trip p.lowest)
        thisRound := some (p.thisRound.elim trip (min trip))
        late := if p.lastRound.any (· + longQueue < trip) then p.late + 1 else 0 }

/-- Measure the speed with the newest packet that has arrived. -/
private def measure (p : Pacing) (now : Time) (r : Report) : Pacing :=
  r.newest.elim p fun d =>
    let time := max (now.since d.heard) (d.time.since d.newest)
    let measured := Rate.of (p.arrived - d.arrived) time
    -- Don't believe a burst after a gap.
    let measured :=
      if p.mode == .start || p.inCall then measured
      else (p.arriving now).elim measured fun a => min measured (a.times 11 10)
    if time == .zero || (d.idle && measured.milliPps ≤ p.speed.milliPps) then p
    else { p with best := max p.best measured, measured := now }

/-- Find out if somebody else fills the queue. Our own one gets shorter when we send slowly. -/
private def check (p : Pacing) (now : Time) : Pacing :=
  let time : Duration := match p.recent, p.lowest with
    | some recent, some lowest => recent.shortest - lowest.shortest
    | _, _ => .zero
  let old := p.standing
  let standing : Standing :=
    if p.isUnknown || p.mode == .start || p.load != .normal || longestQueue < time then
      { checked := now, long := now }
    else if standingQueue < time then
      match old.slow with
      | some (since, before) =>
        if now < since + Duration.seconds 1 then { old with long := now }
        else
          -- We sent less for a second. That makes our own queue shorter.
          let ours := max (before / 2) (before - Duration.millis 250)
          let isForeign := ours < time && time < before * 13 / 10
          { isForeign, checked := now, long := now }
      | none =>
        let wait : Duration := if old.isForeign then .seconds 10 else .seconds 1
        let slow := if now < old.checked + wait then none else some (now, time)
        { old with long := now, slow }
    else if old.isForeign && now < old.long + Duration.seconds 2 then { old with slow := none }
    else { checked := now, long := now }
  { p with standing }

/-- Lower a rate by 30% for each 0.1 seconds, but not for more than half a second. We multiply with
a factor for each 10 ms, for each millisecond, and for the rest. -/
private def lowered (r : Rate) (time : Duration) : Rate :=
  let us := min 500_000 time.us
  let long := us / 10_000
  let short := us / 1000 % 10
  let rest := 1_000_000_000 - 3567 * (us % 1000)
  ⟨r.milliPps * 964_961 ^ long * 996_440 ^ short * rest
    / (1_000_000 ^ (long + short) * 1_000_000_000)⟩

/-- While the queue is too long, the line is busy, and what arrives is all that it can do. -/
private def follow (p : Pacing) (now : Time) : Pacing :=
  let tooLong := if p.inCall then longQueue else tooLongQueue
  if p.isUnknown || p.standing.isForeign || p.queue ≤ tooLong then { p with followed := now }
  else
    let slower := (p.arriving now).elim p.speed (min p.speed)
    let best := max slower (lowered p.speed (now.since p.followed))
    { p with best, oldBest := ⟨0⟩, followed := now }

/-- Look at the losses once there are enough packets. Returns whether we lost too many. -/
private def judge (p : Pacing) : Bool × Pacing :=
  if p.counted < lossSample then (false, p)
  else
    let loss := p.lost * 1_000_000 / p.counted
    let usual := if p.losses.size < 2 then 0 else p.losses.items.foldl min mostUsualLoss
    ( 3 * usual + 30_000 < loss
    , { p with lost := 0, counted := 0, losses := .truncate (#[loss] ++ p.losses.items) } )

private def steady : PaceMode := .steady 3

/-- End a cycle. The best speed of this one still counts for the next one. -/
private def endCycle (p : Pacing) : Pacing :=
  { p with mode := steady, oldBest := p.best, best := ⟨0⟩ }

private def endRound (p : Pacing) (isIdle : Bool) : Pacing :=
  let (tooMany, p) := p.judge
  let p := { p with roundEnd := p.arrived, lastRound := p.thisRound, thisRound := none }
  if tooMany then
    match p.mode with
    | .start => { p with mode := steady, tally := 0 }
    | _ => { p with mode := steady, tally := 0, best := p.speed.times 7 10, oldBest := ⟨0⟩ }
  else if isIdle then p
  else
    match p.mode with
    | .start =>
      if (p.toBeat.times 5 4).milliPps ≤ p.best.milliPps then
        { p with toBeat := p.best, tally := 0 }
      else if p.tally < 2 && p.late < 2 then { p with tally := p.tally + 1 }
      else { p with mode := steady, tally := 0 }
    | .steady rounds =>
      if rounds > 1 then { p with mode := .steady (rounds - 1) }
      else if p.yields then p.endCycle
      else { p with mode := .trying 2, toBeat := p.speed }
    | .trying rounds =>
      if rounds > 1 then { p with mode := .trying (rounds - 1) }
      else if p.best.milliPps < (p.toBeat.times 11 10).milliPps then { p.endCycle with tally := 0 }
      else if p.tally < 1 then { p.endCycle with tally := 1 }
      else { p with mode := .start, oldBest := p.best, toBeat := p.best, tally := 0 }

/-- Handle a report. -/
def onReport (p : Pacing) (now : Time) (r : Report) : Pacing :=
  if r.arrived == 0 && r.lost == 0 then p
  else
    let next := ((((p.count now r).addTrip now r).measure now r).check now).follow now
    match r.newest with
    | some d => if p.roundEnd ≤ d.arrived then next.endRound d.idle else next
    | none => next

end Pacing

/-- How fast reliable packets arrive from the peer. -/
structure ArrivalRate where
  rate : Rate := ⟨0⟩
  /-- Number of packets in the current sample. -/
  count : Nat := 0
  /-- Start of the current sample. -/
  since : Option Time := none
  deriving DecidableEq, Repr

namespace ArrivalRate

/-- Length of a sample. -/
def sampleTime : Duration := .millis 50

/-- Reset the rate after this time without a packet. -/
def restAfter : Duration := .seconds 1

/-- Lower rates count as 0. -/
def leastRate : Rate := ⟨4000⟩

private def sample (count : Nat) (time : Duration) : Rate :=
  let r := Rate.of count time
  if leastRate.milliPps < r.milliPps then r else ⟨0⟩

/-- End the current sample if it's long enough. -/
def advance (a : ArrivalRate) (now : Time) : ArrivalRate :=
  match a.since with
  | none => a
  | some since =>
    let time := now.since since
    if time < sampleTime then a
    -- A single packet says nothing about the rate. Don't wake up for it.
    else if a.count < 2 || restAfter ≤ time then {}
    else
      let rate := sample a.count time
      { rate, since := if rate.milliPps > 0 then some now else none }

/-- Count a packet. -/
def add (a : ArrivalRate) (now : Time) : ArrivalRate :=
  match a.since with
  | none => { a with count := 1, since := some now }
  | some since =>
    let time := now.since since
    if restAfter ≤ time then { count := 1, since := some now }
    else if sampleTime ≤ time then { rate := sample (a.count + 1) time, since := some now }
    else { a with count := a.count + 1 }

end ArrivalRate

end Tox.Session
