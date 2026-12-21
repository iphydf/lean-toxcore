import Test.Check
import Tox.Session.Pacing

/-!
Check each rule of the congestion control on a line with 400 packets per second.
-/

open Tox Tox.Session Test

namespace PacingTest

private def ms (n : Nat) : Time := .ofMillis (1_000_000 + n)

/-- Flight with this many packets and nothing missing. -/
private def onTheWay (packets : Nat) : Flight := { packets, missing := false }

/-- Simulate a round trip of 0.1 seconds. The peer reports every 0.05 seconds. This many of the 20
packets get lost each time. -/
private def line (lost reports : Nat) (p : Pacing) : Pacing :=
  (List.range reports).foldl (init := p) fun p _ =>
    let now := p.heard + Duration.millis 50
    let before := now - Duration.millis 100
    let left : Departure :=
      { time := before, arrived := p.arrived - (20 - lost), heard := before
        newest := before - Duration.millis 100, idle := false }
    (p.onReport now ⟨20 - lost, some left, some left, lost⟩).refill now .normal (onTheWay 40)

/-- Continue with a report every 0.05 seconds. For each of them, this says how many packets arrive
and how many milliseconds they needed. This many of 100 get lost. -/
private def reports (lost : Nat) (idle : Bool) (arriving : List (Nat × Nat)) (p : Pacing) : Pacing :=
  arriving.foldl (init := p) fun p (count, trip) =>
    let now := p.heard + Duration.millis 50
    let before := now - Duration.millis trip
    let left : Departure :=
      { time := before, arrived := p.arrived + count - 20 * count * trip / 1000, heard := before
        newest := before - Duration.millis trip, idle }
    let lost := count * lost / 100
    (p.onReport now ⟨count, some left, some left, lost⟩).refill now .normal (onTheWay 40)

/-- After two seconds. We never use the credit. -/
private def known : Pacing := line 0 40 (.init (ms 0))

private def steady : Pacing := { known with mode := .steady 3 }

/-- Check that two numbers differ by 1% at most. -/
private def about (name : String) (got want : Nat) : Check :=
  holds s!"{name}: {got} is about {want}" ((max got want - min got want) * 100 ≤ want)

private def seconds (since : Time) (time : Option Time) : Nat :=
  time.elim 0 fun t => (t.since since).toMillis

/-- The example in the specification. -/
private def testSpeed : List Check :=
  let left : Departure :=
    { time := ms 1000, arrived := 200, heard := ms 980, newest := ms 920, idle := false }
  let p := { Pacing.init (ms 0) with arrived := 255 }
  let p := p.onReport (ms 1100) ⟨5, some left, some left, 0⟩
  -- Simulate a gap of 0.15 seconds and a burst after it.
  let burst (p : Pacing) : Nat :=
    let left : Departure :=
      { time := ms 2100, arrived := p.arrived, heard := ms 2100, newest := ms 2090, idle := false }
    (p.onReport (ms 2150) ⟨60, some left, some left, 0⟩).speed.milliPps
  let rateIn (mode : PaceMode) : Nat := { known with mode }.rate.milliPps
  [ about "measures the speed as in the specification" p.best.milliPps 500_000
  , about "finds the speed of the line" known.speed.milliPps 400_000
  , about "knows how long a round takes" known.roundTime.toMillis 150
  , equal "sees no queue" known.queue .zero
  , holds "ends the start" (known.mode != .start)
  , about "sends twice as fast at the start" (rateIn .start) 800_000
  , about "sends as fast as the line" (rateIn (.steady 3)) 400_000
  , about "tries a quarter more" (rateIn (.trying 2)) 500_000
  , about "believes a burst during the start" (burst { steady with mode := .start }) 1_200_000
  , holds "doesn't believe a burst after a gap" (burst steady < 460_000) ]

private def testStart : List Check :=
  let begun := { known with mode := .start, toBeat := known.speed, tally := 0 }
  -- Number of reports until the start ends.
  let lasts (trip : Nat) : Nat :=
    ((List.range 20).takeWhile fun n =>
      (reports 0 false (.replicate n (20, trip)) begun).mode == .start).length
  let growing := [20, 30, 45, 67, 100, 150, 225].map fun n => (n, 100 + n)
  let losing (lost : Nat) :=
    (reports lost true (.replicate 20 (20, 100)) { known with mode := .start }).mode
  -- A round takes two reports.
  [ equal "ends the start after three rounds, or one if the queue grows" (lasts 100, lasts 130) (5, 2)
  , equal "goes on with the start while it helps"
      (reports 0 false growing begun).mode .start
  , equal "ends the start if our own computer is too slow for more, and too much gets lost"
      (losing 0 == .start, losing 50 == .start) (true, false) ]

private def testLimit : List Check :=
  let blocked : Flight := { packets := 1000, missing := true }
  let p := steady.refill (ms 3000) .normal blocked
  let empty := { steady with saved := 0 }
  let woken := empty.refill ((empty.nextCredit).getD (ms 0)) .normal (onTheWay 0)
  let sent := (List.range 1000).foldl (fun p _ => (p.depart (ms 2000) (onTheWay 40)).2) steady
  let slower := { steady with average := some (.millis 300) }
  [ equal "holds back new packets" (p.room blocked) 0
  , holds "doesn't hold back a missing packet" (p.credit > 0)
  , about "allows for the packets behind a missing one"
      (steady.limit { packets := 0, missing := true } - steady.limit (onTheWay 0)) 60
  , equal "keeps credit for 0.1 seconds" (steady.refill (ms 9000) .normal (onTheWay 0)).credit 40
  , equal "wakes up for a few packets at once, and then sleeps"
      (seconds steady.refilled empty.nextCredit, woken.credit, woken.nextCredit) (10, 4, none)
  , equal "doesn't wait for long bursts, and doesn't wake up all the time"
      ([4000, 100_000].map fun pps =>
        seconds steady.refilled { empty with best := ⟨pps * 1000⟩ }.nextCredit) [4, 1]
  , equal "has credit again soon after many messages"
      (sent.credit, (sent.refill (ms 2051) .normal (onTheWay 40)).credit) (0, 20)
  , equal "waits longer before it sends a packet a third time"
      (slower.resendAfter false, slower.resendAfter true) (.millis 100, .millis 300) ]

private def testSilence : List Check :=
  let one := onTheWay 1
  let once := steady.silent (ms 2300) one
  let twice := once.silent (ms 2900) one
  let blocked := onTheWay 1000
  let full := (steady.refill (ms 3000) .normal blocked).silent (ms 3000) blocked
  let sends (count : Nat) : Pacing := (List.range count).foldl (init := steady) fun p n =>
    (p.depart (ms (2050 + 50 * n)) (onTheWay n)).2
  [ equal "waits twice as long each time"
      ([steady, once, twice].map fun p => seconds steady.heard (p.silentAt one)) [300, 900, 2100]
  , equal "expects nothing if nothing is on the way" (steady.silentAt (onTheWay 0)) none
  , equal "more packets after a break don't postpone it"
      ((sends 5).silentAt one) ((sends 1).silentAt one)
  , equal "starts again with a report" (line 0 1 once).silences 0
  , equal "lets two new packets go, whatever the limit is"
      ([1000, 1001, 1002].map (full.room <| onTheWay ·)) [2, 1, 0] ]

private def testSlower : List Check :=
  let calling := steady.refill steady.refilled .call (onTheWay 0)
  -- From now on, 20 packets arrive every 0.2 seconds, and they need longer and longer.
  let slow := (List.range 10).foldl (init := steady) fun p i =>
    let left : Departure :=
      { time := ms (2010 + 10 * i), arrived := steady.arrived, heard := ms 2000, newest := ms 1990
        idle := false }
    p.onReport (ms (2200 + 200 * i)) ⟨20, some left, some left, 0⟩
  let weak := line 2 100 known
  let full := line 8 100 known
  let slowest (p : Pacing) (lost : Nat := 3) : Nat :=
    (List.range 20).foldl (fun best n => min best (line lost (n + 1) p).speed.milliPps) 1_000_000
  [ about "leaves room for a call" calling.rate.milliPps 320_000
  , equal "doesn't count a packet as lost if we only hear about it later"
      (steady.heard.since (steady.lostSince steady.heard)) (.millis 300)
  , about "has a lower limit during a call"
      (steady.limit (onTheWay 0) - calling.limit (onTheWay 0)) 20
  , about "follows a line that gets slower" slow.speed.milliPps 100_000
  , about "gets used to a line that loses packets" weak.speed.milliPps 360_000
  -- Losing 3 of 20 is too much unless the line always loses 2.
  , holds "slows down if more gets lost than usual" (slowest steady < 300_000)
  , holds "doesn't slow down for usual losses" (slowest weak > 324_000)
  , holds "doesn't take it for usual if too much always gets lost" (slowest full 8 < 180_000) ]

/-- Get all states after `steady`. A report arrives every 50 ms. At first, the queue takes this many
milliseconds. The function says by how many it grows in a second if we send at this percentage of
the best speed. -/
private def queueing (load : Load) (grows : Int → Int) (queue : Int) (reports : Nat) :
    List Pacing :=
  let (_, _, states) := (List.range reports).foldl (init := (steady, queue, []))
    fun (p, queue, states) _ =>
      let now := p.heard + Duration.millis 50
      let trip := 100 + queue.toNat
      let before := now - Duration.millis trip
      let left : Departure :=
        { time := before, arrived := p.arrived + 20 - 400 * trip / 1000, heard := before
          newest := before - Duration.millis trip, idle := false }
      let p := (p.onReport now ⟨20, some left, some left, 0⟩).refill now load (onTheWay 40)
      let part := p.rate.milliPps * 100 / p.speed.milliPps
      (p, max 0 (queue + grows part / 20), p :: states)
  states.reverse

private def testQueue : List Check :=
  let isSlow (p : Pacing) := p.standing.slow.isSome
  let isForeign (p : Pacing) := p.standing.isForeign
  -- Somebody else fills the gap.
  let (before, rest) := (queueing .normal (fun _ => 0) 1000 460).span (!isSlow ·)
  let (slow, rest) := rest.span isSlow
  let (foreign, _) := rest.span (!isSlow ·)
  -- Later, the shortest round trip of the last 10 seconds includes this queue.
  let p := foreign.headD steady
  -- Now only half as much arrives.
  let fewer := (List.range 20).foldl (init := p) fun (p : Pacing) _ =>
    let now := p.heard + Duration.millis 50
    let before := now - Duration.millis 1100
    let left : Departure :=
      { time := before, arrived := p.arrived - 210, heard := before
        newest := before - Duration.millis 1100, idle := false }
    p.onReport now ⟨10, some left, some left, 0⟩
  let own := queueing .normal (fun part => 10 * (part - 100)) 1900 400
  let isChecked (queue : Int) := (queueing .normal (fun _ => 0) queue 400).any isSlow
  let short (grows : Int → Int) (queue : Int) := queueing .normal grows queue 120
  -- The phone falls asleep while the queue is a second long.
  let asleep := reports 0 false (.replicate 10 (20, 1100)) steady
  let last (p : Pacing) : Departure :=
    { time := p.heard, arrived := p.arrived, heard := p.heard, newest := p.newest, idle := false }
  let woken := asleep.heard + Duration.seconds 12
  let after := asleep.onReport woken ⟨20, some (last asleep), some (last asleep), 0⟩
  let known (p : Pacing) := (p.shortest, p.lowest, p.late)
  -- We hear about old packets after the way has changed.
  let changed := steady.heard + Duration.millis 10
  let moved := (steady.onRouteChanged changed).onReport (changed + Duration.millis 10)
    ⟨20, some (last steady), some (last steady), 0⟩
  -- The line gets slower while we check.
  let slowLine := queueing .normal (fun part => if part > 50 then 0 else 600) 1000 80
  [ holds "a short burst of packets isn't suspicious" (before.length > 20)
  , equal "sends at half the speed for a second to find out whose queue it is"
      (slow.length, slow.all fun p => p.rate == p.speed.times 1 2) (20, true)
  , holds "knows if somebody else fills the queue" (foreign.all isForeign)
  , equal "checks again after 10 seconds" foreign.length 200
  , holds "doesn't slow down for somebody else's queue" (p.rate.milliPps ≥ p.speed.milliPps)
  , about "allows 1.5 times as many packets then" (p.limit (onTheWay 0))
      (600 * (p.roundTime.toMillis + 50) / 1000)
  , holds "keeps its speed then" (fewer.speed.milliPps > 360_000)
  , equal "goes back to the usual rules when the queue is gone" (isForeign (line 0 60 p)) false
  , equal "knows its own queue" (own.any isSlow, own.any isForeign) (true, false)
  , equal "knows a slower line" (slowLine.any isSlow, slowLine.any isForeign) (true, false)
  , equal "never checks during a call, or if others get files as well"
      ([.call, .severalFiles].any fun load => (queueing load (fun _ => 0) 1000 80).any isSlow) false
  , holds "knows the queue of a second" (Duration.millis 900 < asleep.queue)
  , equal "learns nothing about the line from packets that left before a silence"
      (after.queue, known after) (.zero, known asleep)
  , holds "doesn't wait much longer after a silence" (after.patience < asleep.patience * 2)
  , equal "counts packets again that leave after a silence"
      (asleep.knownSince woken, after.knownSince woken, asleep.knownSince asleep.heard)
      (woken, woken, asleep.since)
  , equal "learns nothing about a new way from packets that left before" moved.shortest none
  , equal "knows whose queue it is if it's shorter"
      ( ((short (fun _ => 0) 200).getLast?.map isForeign)
      , (short (fun part => 10 * (part - 100)) 200).any isForeign
      , (short (fun part => 10 * (part - 100)) 450).any isForeign) (some true, false, false)
  , equal "doesn't check a very short queue, or one of more than 2 seconds"
      (isChecked 90, isChecked 2100) (false, false) ]

private def testIdle : List Check :=
  let one := onTheWay 1
  -- Leave the room unused.
  let quiet := (steady.refill (ms 2050) .normal one).refill (ms 2200) .normal one
  let (left, p) := quiet.depart (ms 2200) one
  let after := p.onReport (ms 2400) ⟨2, some left, some left, 0⟩
  -- The limit holds us back. With each report, there's room for one packet again.
  let nearlyFull := onTheWay (steady.limit (onTheWay 0) - 1)
  let begun := { steady with idleUntil := none, roomSince := none }
  let busy := (List.range 10).foldl (init := (left, begun))
    fun (_, p) i =>
      let now := ms (2070 + 70 * i)
      (p.refill now .normal nearlyFull).depart now nearlyFull
  let many := onTheWay 10_000
  let waiting := ((steady.silent (ms 2200) many).refill (ms 2200) .normal many).refill
    (ms 2400) .normal many
  let later := { steady with idleUntil := some 100_000, roomSince := none }.refill (ms 13_000)
    .normal (onTheWay 0)
  let moved := steady.onRouteChanged (ms 2000)
  [ equal "doesn't take a client with little to send for a slow line"
      (left.idle, after.mode, after.speed) (true, .steady 3, steady.speed)
  , equal "knows that the client is busy if it uses the room at once" busy.1.idle false
  , equal "only marks as many packets as the usual limit allows when the client is idle"
      waiting.idleUntil (some (steady.arrived + steady.limit (onTheWay 0)))
  , equal "forgets the speed after 10 seconds, and on a new way"
      (later.mode, later.idleUntil, later.limit (onTheWay 0), moved.limit (onTheWay 0))
      (.start, none, 16, 16)
  , equal "sleeps while there's nothing to do" (steady.due (onTheWay 0) false) none ]

private def testArrivals : List Check :=
  let a := (List.range 10).foldl (fun a i => ArrivalRate.add a (ms (6 * i))) {}
  [ equal "knows how fast packets arrive" (a.rate.milliPps / 1000) 185
  , equal "ends a sample after 50 ms without a packet" (a.advance (ms 200)).rate ⟨0⟩
  , equal "rests after a single packet" (({} : ArrivalRate).add (ms 0) |>.advance (ms 50)) {} ]

end PacingTest

open PacingTest in
def main : IO UInt32 :=
  run (testSpeed ++ testStart ++ testLimit ++ testSilence ++ testSlower ++ testQueue ++ testIdle
    ++ testArrivals)
