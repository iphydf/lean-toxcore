import Tox.Base.Time
import Tox.Net.Address

/-!
State tracked for one DHT node in a routing list.

Each node keeps optional IPv4 and IPv6 associations with the timestamp of the
last authenticated response. Addresses reported for the list base key are stored
separately from the associations so cross-family reports are preserved.
-/

namespace Tox.Overlay

open Net

/-- Interval ending at `base + period.positive` that may fire up to
`min (step / 5) maxSlack` early, always strictly after `base`. -/
@[inline] def periodicInterval (base : Time) (period maxSlack : Duration) : Interval :=
  Interval.periodic base period (Duration.min (period.positive / 5) maxSlack)

/-- Maximum early-firing slack for periodic DHT node pings. -/
def dhtPingSlack : Duration := .seconds 5

/-- Intervals and timeouts used to query DHT nodes and mark them stale. -/
structure Timing where
  /-- Interval between requests to each known node address. -/
  pingInterval : Duration := .seconds 60
  /-- Timeout after which an unresponsive address is considered bad. -/
  badTimeout : Duration := .seconds 122
  /-- Timeout after which we stop querying an unresponsive address. -/
  expiryTimeout : Duration := .seconds 182
  /-- Interval between nodes requests to a random good node in each list. -/
  nodesRequestInterval : Duration := .seconds 20
  /-- Maximum time to wait for a response. -/
  responseTimeout : Duration := .seconds 5
  /-- Interval between batched pings to unknown nodes. -/
  strangerPingInterval : Duration := .seconds 2
  deriving DecidableEq, Repr

/-- Tracked state for a single node address (IPv4 or IPv6). -/
structure AddressEntry where
  addr : SocketAddr
  /-- Timestamp of the last response from this address. -/
  heard : Time
  /-- Timestamp of the last request sent to this address, or none if never queried. -/
  asked : Option Time
  deriving DecidableEq, Repr

namespace AddressEntry

def isBad (timing : Timing) (now : Time) (a : AddressEntry) : Bool :=
  timing.badTimeout ≤ now.since a.heard

def isExpired (timing : Timing) (now : Time) (a : AddressEntry) : Bool :=
  timing.expiryTimeout ≤ now.since a.heard

/-- Next query window for a unexpired address, or none if expired at `now`. -/
def nextPingInterval (timing : Timing) (now : Time) (a : AddressEntry) : Option Interval :=
  if a.isExpired timing now then none
  else some (match a.asked with
    | some t => periodicInterval t timing.pingInterval dhtPingSlack
    | none => Interval.at now)

/-- True when this address is alive and eligible for another query. -/
def isDue (timing : Timing) (now : Time) (a : AddressEntry) : Bool :=
  (a.nextPingInterval timing now).any (·.eligible now)

/-- Timestamp when this address turns bad, if still strictly after `now`. -/
def nextBadAt (timing : Timing) (now : Time) (a : AddressEntry) : Option Time :=
  let t := a.heard + timing.badTimeout
  if now < t then some t else none

end AddressEntry

/-- One DHT peer entry with dual-stack associations and independent base-key reports. -/
structure Node where
  v4 : Option AddressEntry := none
  v6 : Option AddressEntry := none
  /-- IPv4 address reported by this node for the list base key. -/
  returned4 : Option (SocketAddr × Time) := none
  /-- IPv6 address reported by this node for the list base key. -/
  returned6 : Option (SocketAddr × Time) := none
  deriving DecidableEq, Repr

namespace Node

/-- Create a node entry after receiving a response from `addr`. -/
def new (now : Time) (addr : SocketAddr) : Node :=
  match addr.ip with
  | .v4 _ => { v4 := some { addr, heard := now, asked := none } }
  | .v6 _ => { v6 := some { addr, heard := now, asked := none } }

/-- Stored association in the same IP family as `ip`. -/
def addressEntry? (n : Node) : Ip → Option AddressEntry
  | .v4 _ => n.v4
  | .v6 _ => n.v6

private def setAddressEntry (n : Node) (a : AddressEntry) : Node :=
  match a.addr.ip with
  | .v4 _ => { n with v4 := some a }
  | .v6 _ => { n with v6 := some a }

/-- Record a response from `addr`. A LAN address does not replace a non-LAN
address or fill an empty slot on an existing node. -/
def heardFrom (n : Node) (now : Time) (addr : SocketAddr) : Node :=
  match n.addressEntry? addr.ip with
  | some old =>
    if !old.addr.ip.isLan && addr.ip.isLan then n
    else n.setAddressEntry { old with addr, heard := now }
  | none =>
    if addr.ip.isLan then n
    else n.setAddressEntry { addr, heard := now, asked := none }

/-- Stored associations, IPv6 before IPv4. -/
def addressEntries (n : Node) : List AddressEntry :=
  n.v6.toList ++ n.v4.toList

/-- Record `addr` as reported by this node for the list base key, even when this
node was contacted over the other IP family. -/
def reported (n : Node) (now : Time) (addr : SocketAddr) : Node :=
  match addr.ip with
  | .v4 _ => { n with returned4 := some (addr, now) }
  | .v6 _ => { n with returned6 := some (addr, now) }

private def freshReport (timing : Timing) (now : Time)
    (r : Option (SocketAddr × Time)) : Option SocketAddr :=
  r.bind fun (addr, time) =>
    if now.since time < timing.badTimeout then some addr else none

def freshReturned4 (timing : Timing) (now : Time) (n : Node) : Option SocketAddr :=
  freshReport timing now n.returned4

def freshReturned6 (timing : Timing) (now : Time) (n : Node) : Option SocketAddr :=
  freshReport timing now n.returned6

/-- True when this node recently reported either an IPv4 or an IPv6 address for the base key. -/
def hasFreshReport (timing : Timing) (now : Time) (n : Node) : Bool :=
  (n.freshReturned4 timing now).isSome || (n.freshReturned6 timing now).isSome

/-- True when all stored addresses are bad. -/
def isBad (timing : Timing) (now : Time) (n : Node) : Bool :=
  n.addressEntries.all (·.isBad timing now)

/-- True when either the IPv4 or IPv6 association is good and non-LAN. -/
def hasNonLanGood (timing : Timing) (now : Time) (n : Node) : Bool :=
  n.addressEntries.any fun a => !a.isBad timing now && !a.addr.ip.isLan

/-- True when this node has a good entry matching `addr` exactly. -/
def isGoodAt (timing : Timing) (now : Time) (n : Node) (addr : SocketAddr) : Bool :=
  (n.addressEntry? addr.ip).any fun a => a.addr == addr && !a.isBad timing now

/-- True when this node has a good address in the same IP family as `ip`. -/
def isGoodFor (timing : Timing) (now : Time) (n : Node) (ip : Ip) : Bool :=
  (n.addressEntry? ip).any (!·.isBad timing now)

/-- Most recently heard good address allowed by `toLan` (IPv4 wins a tie). -/
def bestFor? (timing : Timing) (now : Time) (toLan : Bool) (n : Node) : Option AddressEntry :=
  let ok (a : AddressEntry) := !a.isBad timing now && (toLan || !a.addr.ip.isLan)
  match n.v4.filter ok, n.v6.filter ok with
  | some a, some b => some (if b.heard ≤ a.heard then a else b)
  | some a, none | none, some a => some a
  | none, none => none

/-- Most recently heard good address (IPv4 wins a tie). -/
def best? (timing : Timing) (now : Time) (n : Node) : Option AddressEntry :=
  n.bestFor? timing now true

/-- True when either stored address equals `addr`. -/
def hasAddr (n : Node) (addr : SocketAddr) : Bool :=
  -- We ask this for all nodes. Many of them have another port.
  (n.addressEntry? addr.ip).any fun a => a.addr.port == addr.port && a.addr.ip == addr.ip

/-- Mark every due association as queried at `now`, keeping reported addresses. -/
def markAsked (timing : Timing) (now : Time) (n : Node) : Node :=
  let mark (a : AddressEntry) := if a.isDue timing now then { a with asked := some now } else a
  { n with v4 := n.v4.map mark, v6 := n.v6.map mark }

/-- Combined query window across all unexpired address entries. -/
def nextPingInterval (timing : Timing) (now : Time) (n : Node) : Option Interval :=
  Interval.mergeOption (n.v4.bind (·.nextPingInterval timing now)) (n.v6.bind (·.nextPingInterval timing now))

/-- Earliest future time when a currently good association turns bad. -/
def nextBadAt (timing : Timing) (now : Time) (n : Node) : Option Time :=
  Time.earliest (n.v4.bind (·.nextBadAt timing now)) (n.v6.bind (·.nextBadAt timing now))

end Node

end Tox.Overlay
