import Tox.Base.Time
import Tox.Base.WireBytes
import Tox.Crypto.Key

/-!
Watches the route of a session. There's a direct route, and one through each relay. We send data on
the current route, and accept it from all of them.

Nobody tells us when a route stops working. If the peer is silent for too long, we ask on all
routes. We take a relay if the peer answers there, and the current route stays silent. A direct
packet always brings us back to the direct route.

One relay can be much closer than another. While we use a relay, we send a cookie request through
each of them now and then. The peer answers at once, so we know how long the whole way takes, and
that the relay delivers our packets. The peer can use another relay than we do. c-toxcore always
takes its first one. So data on other relays says nothing about the current one.
-/

namespace Tox.Session

open Crypto

/-- Time between two reports on another route. -/
def reportInterval : Duration := .millis 50

/-- Nobody has to answer sound and video. If we send them and don't hear the peer on the current
route for so long, we ping. -/
def unheardTime : Duration := .millis 500

/-- A relay may report a peer as online again and again. We only ask a silent peer once in this
interval. -/
def reappearInterval : Duration := .seconds 1

/-- Time between two questions on a relay. -/
def askInterval : Duration := .seconds 120

/-- Cookie request through a relay. -/
structure Question (β : Type) [WireBytes β] where
  relay : PublicKey β .node
  echo : UInt64
  asked : Time
  /-- Time until the answer. -/
  took : Option Duration := none
  deriving DecidableEq, Repr

structure RouteWatch (β : Type) [WireBytes β] where
  /-- Time since when we wait to hear from the peer on the current route. -/
  unheard : Option Time := none
  /-- When we take which relay. The peer answered there since then. -/
  leave : Option (Time × PublicKey β .node) := none
  /-- Last question on each relay. We look for the closest one. -/
  questions : Array (Question β) := #[]
  /-- Questions on all relays since the peer is silent. -/
  checks : Array (Question β) := #[]
  /-- When and on which relay we send the next report. The peer may not hear us on the current
  route. -/
  report : Option (Time × PublicKey β .node) := none
  /-- Time of our last report on another route. -/
  reportedAt : Option Time := none
  /-- Time when we last asked because a relay connects us again. -/
  askedAt : Option Time := none
  /-- Nonce tail of the newest packet. -/
  newest : Option UInt16 := none
  /-- Bits for the last 64 packets. The lowest one stands for the newest packet. -/
  seen : UInt64 := 0
  deriving DecidableEq, Repr

namespace RouteWatch

variable {β : Type} [WireBytes β]

/-- Check if we got a packet for the first time. Somebody else can send old ones again. `start` is
where the receive window starts. The newest packet is never before that, so we count from there. -/
def isNew (w : RouteWatch β) (start nonceTail : UInt16) : Bool × RouteWatch β :=
  match w.newest with
  | none => (true, { w with newest := some nonceTail, seen := 1 })
  | some newest =>
    let bit : UInt64 := 1 <<< (newest - nonceTail).toUInt64
    if newest - start < nonceTail - start then
      let ahead := nonceTail - newest
      let seen := if ahead < 64 then w.seen <<< ahead.toUInt64 ||| 1 else 1
      (true, { w with newest := some nonceTail, seen })
    else if newest - nonceTail < 64 && w.seen &&& bit == 0 then
      (true, { w with seen := w.seen ||| bit })
    else (false, w)

/-- We use another route now. -/
def startAgain (w : RouteWatch β) : RouteWatch β :=
  { newest := w.newest, seen := w.seen, questions := w.questions }

/-- We sent something on the current route, so we should hear the peer there. -/
def await (w : RouteWatch β) (now : Time) : RouteWatch β :=
  { w with unheard := w.unheard <|> some now }

/-- We heard the peer on the current route. -/
def hear (w : RouteWatch β) : RouteWatch β :=
  { w with unheard := none, leave := none, checks := #[] }

/-- The peer confirmed a packet that we only sent on the current route. -/
def confirm (w : RouteWatch β) (departed : Option Time) : RouteWatch β :=
  if departed.any fun t => w.unheard.any (· ≤ t) then w.hear else w

/-- The peer answered on this relay. We take it if the current route stays silent until `time`. -/
def answer (w : RouteWatch β) (time : Time) (relay : PublicKey β .node) : RouteWatch β :=
  { w with leave := w.leave <|> w.unheard.map fun _ => (time, relay) }

/-- Confirm a reliable packet on the relay where it arrived. -/
def reportOn (w : RouteWatch β) (now : Time) (relay : PublicKey β .node) : RouteWatch β :=
  { w with report := some (w.reportedAt.elim now (max now <| · + reportInterval), relay) }

/-- Get the time that the peer needs to answer on this relay. -/
def took? (w : RouteWatch β) (relay : PublicKey β .node) : Option Duration :=
  (w.questions.find? (·.relay == relay)).bind (·.took)

/-- Check if the way through `relay` is shorter than the one through `other`. -/
def isCloser (w : RouteWatch β) (relay other : PublicKey β .node) : Bool :=
  match w.took? relay, w.took? other with
  | some a, some b => a < b
  | _, _ => false

/-- Get the relays where it's time for a question. -/
def toAsk (w : RouteWatch β) (now : Time) (relays : Array (PublicKey β .node)) :
    Array (PublicKey β .node) :=
  relays.filter fun relay =>
    (w.questions.find? (·.relay == relay)).all (·.asked + askInterval ≤ now)

/-- Note down new questions. Forget relays that don't connect us any more. -/
def ask (w : RouteWatch β) (relays : Array (PublicKey β .node)) (new : Array (Question β)) :
    RouteWatch β :=
  let isOld (q : Question β) := relays.contains q.relay && !new.any (·.relay == q.relay)
  { w with questions := new ++ w.questions.filter isOld }

/-- Check if we wait for an answer. -/
def awaitsAnswer (w : RouteWatch β) : Bool :=
  !w.checks.isEmpty || w.questions.any (·.took.isNone)

/-- Note down how long an answer took. -/
def time (w : RouteWatch β) (now : Time) (echo : UInt64) : RouteWatch β :=
  { w with questions := w.questions.map fun q =>
      if q.echo == echo then { q with took := q.took <|> some (now.since q.asked) } else q }

/-- Forget how far away a relay is, because it stopped working. -/
def forget (w : RouteWatch β) (relay : PublicKey β .node) : RouteWatch β :=
  { w with questions := w.questions.map fun q =>
      if q.relay == relay then { q with took := none } else q }

/-- Find the closest relay. It has to save at least a quarter of the time and 20 milliseconds. -/
def closest (w : RouteWatch β) (ours : PublicKey β .node) (others : Array (PublicKey β .node)) :
    Option (PublicKey β .node) := do
  let time ← w.took? ours
  let times := others.filterMap fun relay => (w.took? relay).map fun t => (t, relay)
  let (best, relay) ← times.foldl (init := none) fun best x =>
    if best.all (x.1 < ·.1) then some x else best
  if best * 4 ≤ time * 3 && best + .millis 20 ≤ time then some relay else none

end RouteWatch

end Tox.Session
