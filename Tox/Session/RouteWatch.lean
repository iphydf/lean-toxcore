import Tox.Base.Time
import Tox.Base.WireBytes
import Tox.Crypto.Key

/-!
Watches the route of a session. There's a direct route, and one through each relay. We send data on
the current route, and accept it from all of them.

Nobody tells us when a route stops working. If the peer is silent for too long, we ask on all
routes. We take a relay if the peer answers there, and the current route stays silent. A direct
packet always brings us back to the direct route.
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

structure RouteWatch (β : Type) [WireBytes β] where
  /-- Time since when we wait to hear from the peer on the current route. -/
  unheard : Option Time := none
  /-- When and on which relay the peer answered since then. -/
  answered : Option (Time × PublicKey β .node) := none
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

/-- Check if we got a packet for the first time. Somebody else can send old ones again. -/
def isNew (w : RouteWatch β) (nonceTail : UInt16) : Bool × RouteWatch β :=
  match w.newest with
  | none => (true, { w with newest := some nonceTail, seen := 1 })
  | some newest =>
    let ahead := nonceTail - newest
    let bit : UInt64 := 1 <<< (newest - nonceTail).toUInt64
    if 0 < ahead && ahead < 0x8000 then
      let seen := if ahead < 64 then w.seen <<< ahead.toUInt64 ||| 1 else 1
      (true, { w with newest := some nonceTail, seen })
    else if newest - nonceTail < 64 && w.seen &&& bit == 0 then
      (true, { w with seen := w.seen ||| bit })
    else (false, w)

/-- We use another route now. -/
def startAgain (w : RouteWatch β) : RouteWatch β :=
  { newest := w.newest, seen := w.seen }

/-- We sent something on the current route, so we should hear the peer there. -/
def await (w : RouteWatch β) (now : Time) : RouteWatch β :=
  { w with unheard := w.unheard <|> some now }

/-- We heard the peer on the current route. -/
def hear (w : RouteWatch β) : RouteWatch β :=
  { w with unheard := none, answered := none }

/-- We heard the peer on another route. Confirm reliable packets there. -/
def hearElsewhere (w : RouteWatch β) (now : Time) (relay : PublicKey β .node) (isReliable : Bool) :
    RouteWatch β :=
  { w with
    answered := w.answered <|> w.unheard.map fun _ => (now, relay)
    report := if isReliable then some (w.reportedAt.elim now (max now <| · + reportInterval), relay)
      else w.report }

end RouteWatch

end Tox.Session
