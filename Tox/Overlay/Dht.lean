import Std.Data.TreeSet
import Tox.Base.Pending
import Tox.Crypto.KeyRing
import Tox.Framework.Timed
import Tox.Io.Interface
import Tox.Overlay.Interface
import Tox.Overlay.KBuckets
import Tox.Overlay.Node
import Tox.Overlay.Wire

/-!
DHT routing, peer search, routed `0x20` requests, and NAT hole punching.

A node enters a routing list only after replying to one of our pending requests
from the expected address and key. Routing-table nodes and active searches are
indexed in `TimerQueue` schedules so wake-ups only inspect eligible entries.
-/

namespace Tox.Overlay

open Crypto Framework Net Wire

/-- Number of random background searches started at initialisation. -/
def randomSearchCount : Nat := 2

/-- Longest time between two rounds of asking nodes while we are offline. We still send less than a
node that is online. -/
def offlineDelay : Duration := .seconds 8

/-- The same if we are online through a relay. -/
def relayedDelay : Duration := .seconds 60

/-- Maximum early-firing slack for periodic DHT random-refresh queries. -/
def dhtRefreshSlack : Duration := .seconds 2

/-- Keep this many named or saved nodes while we are connected. All nodes that we know can lose the
others together with us. -/
def maxAnchors : Nat := 8

/-- Ask one of these nodes this often. -/
def anchorInterval : Duration := .seconds 60

/-- Check if UDP still works after this time without an answer. We ask a random node every 20
seconds. -/
def silenceTimeout : Duration := .seconds 25

/-- Ask all close nodes this many times before we decide that UDP doesn't work. -/
def silenceChecks : Nat := 3

/-- Time between these checks. -/
def silenceCheckInterval : Duration := .seconds 2

/-- Maximum burst of forwarded `0x20` DHT requests. -/
def forwardBurst : Nat := 64

/-- Refill interval for one forwarded `0x20` DHT request token. -/
def forwardRefill : Duration := .millis 10

namespace Dht

/-- Configuration and timing parameters for the DHT. -/
structure Config where
  timing : Timing := {}
  /-- Maximum number of nodes per bucket in the routing table. -/
  bucketSize : Nat := 8
  /-- Maximum number of nodes stored per searched key. -/
  searchSize : Nat := 8
  /-- Maximum number of pending requests of each kind. -/
  pendingSize : Nat := 512
  /-- Maximum number of unknown nodes queued for a batched ping. -/
  maxStrangers : Nat := 32
  /-- Maximum number of candidate nodes queued to bootstrap the routing table. -/
  tableBootstrapSize : Nat := 8
  /-- Number of initial fast random requests before using `nodesRequestInterval`. -/
  bootstrapTimes : Nat := 5
  /-- Positive spacing between initial fast bootstrap requests. -/
  bootstrapInterval : Duration := .millis 50
  /-- Number of saved bootstrap nodes queried per batch. -/
  loadedPerSecond : Nat := 8
  /-- Enable NAT hole punching for searched nodes. -/
  holePunching : Bool := true
  /-- Interval between NAT ping probes and between port-guessing attempts. -/
  punchInterval : Duration := .seconds 3
  /-- Longest interval after many attempts that failed. -/
  maxPunchInterval : Duration := .seconds 120
  /-- Idle duration after which NAT port-guessing offsets reset. -/
  punchReset : Duration := .seconds 240
  /-- Number of ports probed per hole-punching attempt. -/
  punchPorts : Nat := 48
  /-- Attempts around reported ports before also scanning upwards from port 1024. -/
  normalPunches : Nat := 5
  deriving DecidableEq, Repr

/-- Events returned by DHT steps to the overlay layer. -/
inductive Event (β : Type) [WireBytes β] where
  /-- A searched peer responded from `addr`. -/
  | found (key : PublicKey β .node) (addr : SocketAddr)
  /-- Authenticated `0x20` request addressed to this node. -/
  | request (source : SocketAddr) (sender : PublicKey β .node) (body : RequestBody β)
  deriving DecidableEq

/-- NAT hole-punching state for a searched peer. -/
structure Punching where
  pingId : Option UInt64 := none
  pingSent : Option Time := none
  /-- Timestamp of the last NAT ping request received from the peer. -/
  pinged : Option Time := none
  /-- True once the peer answered our NAT ping and we have not yet probed ports. -/
  ready : Bool := false
  punched : Option Time := none
  /-- The IP address of the peer. -/
  ip : Option Ip := none
  tries : Nat := 0
  index : Nat := 0
  index2 : Nat := 0
  deriving DecidableEq, Repr

namespace Punching

/-- Time between two attempts. After many attempts that failed, we double it each time. -/
def interval (p : Punching) (cfg : Config) : Duration :=
  min cfg.maxPunchInterval (cfg.punchInterval * 2 ^ min 8 (p.tries - cfg.normalPunches))

/-- Start with the known ports again. -/
def restart (p : Punching) : Punching :=
  { p with tries := 0, index := 0, index2 := 0 }

end Punching

/-- Timer kinds for one routing-table node. -/
inductive TableKind where
  | badExpiry
  | ping
  deriving DecidableEq, Repr

/-- Indexed deadlines for one routing-table node. -/
structure TableTimer where
  badAt : Option Time := none
  pingAt : Option Interval := none
  deriving DecidableEq, Repr

def tableDeadlines : Deadlines TableTimer TableKind where
  kinds := [.badExpiry, .ping]
  due
    | .badExpiry, t => t.badAt.map Interval.at
    | .ping, t => t.pingAt

/-- Timer kinds for one searched key. -/
inductive SearchKind where
  | badExpiry
  | bootstrap
  | ping
  | randomRequest
  | punchPing
  | punchProbe
  deriving DecidableEq, Repr

/-- Cached deadlines for one searched key, refreshed on every state change. -/
structure SearchTimers where
  badAt : Option Time := none
  bootstrapAt : Option Time := none
  pingAt : Option Interval := none
  randomAt : Option Interval := none
  punchPingAt : Option Time := none
  punchProbeAt : Option Time := none
  /-- True if a node in the list was already bad. -/
  hasBad : Bool := false
  deriving DecidableEq, Repr

/-- State for one searched key and the closest known nodes around it. -/
structure Search (β : Type) [WireBytes β] where
  list : ClientList β Node
  lastRequest : Option Time := none
  requests : Nat := 0
  toBootstrap : BoundedArray maxSentNodes (NodeInfo β) := .empty
  punching : Punching := {}
  isRandom : Bool := false
  userWanted : Bool := false
  lastStrangerPing : Option Time := none
  /-- Addresses where a session with this node failed lately, see `addressFailed`. -/
  failed : List (SocketAddr × Time) := []
  timers : SearchTimers := {}

def searchDeadlines (β : Type) [WireBytes β] : Deadlines (Search β) SearchKind where
  kinds := [.badExpiry, .bootstrap, .ping, .randomRequest, .punchPing, .punchProbe]
  due
    | .badExpiry, s => s.timers.badAt.map Interval.at
    | .bootstrap, s => s.timers.bootstrapAt.map Interval.at
    | .ping, s => s.timers.pingAt
    | .randomRequest, s => s.timers.randomAt
    | .punchPing, s => s.timers.punchPingAt.map Interval.at
    | .punchProbe, s => s.timers.punchProbeAt.map Interval.at

/-- Layer-wide DHT timer kinds. -/
inductive SoloKind where
  | tableBootstrap
  | tableRandom
  | strangers
  | silence
  | loaded
  deriving DecidableEq, Repr

/-- Pick an index in `0 .. size - 1` biased towards index 0 (closer nodes),
mirroring c-toxcore's two-draw formula onto a nearest-first list. -/
def pickCloserIndex (size first second : Nat) : Nat :=
  if size == 0 then 0
  else
    let f := first % size
    let high :=
      if f + 1 == size then f
      else f + second % (size - (f + 1))
    size - 1 - high

end Dht

/-- DHT node state. -/
structure Dht (β : Type) [WireBytes β] where
  config : Dht.Config
  udp : Bool := true
  ipv6 : Bool := true
  handle : BoxHandle .node
  key : PublicKey β .node
  routingTable : KBuckets β Node
  tableTimers : TimerQueue (PublicKey β .node) Dht.TableTimer Dht.tableDeadlines := .empty
  /-- Number of routing-table nodes currently tracked with a future `badAt`. -/
  tableGood : Nat := 0
  tableLastRequest : Option Time := none
  tableRequests : Nat := 0
  tableBootstrap : BoundedArray config.tableBootstrapSize (NodeInfo β) := .empty
  tableBootstrapAt : Option Time := none
  tableRandomAt : Option Interval := none
  searches : TimerQueue (PublicKey β .node) (Dht.Search β) (Dht.searchDeadlines β) := .empty
  randomSearches : BoundedArray randomSearchCount (PublicKey β .node) := .empty
  nodeRequests : Pending config.pendingSize (NodeInfo β)
  pings : Pending config.pendingSize (NodeInfo β)
  strangers : BoundedArray config.maxStrangers (NodeInfo β) := .empty
  lastStrangerPing : Option Time := none
  strangersAt : Option Time := none
  /-- Nodes that can bring us back online. The first ones are those that the client named. While we
  are offline, the nodes of the routing table are here too. -/
  loaded : BoundedArray maxSavedNodes (NodeInfo β) := .empty
  loadedIndex : Nat := 0
  loadedDelay : Duration := .seconds 1
  loadedAt : Option Time := none
  /-- True while a relay works. Contacts can reach us then. -/
  relayed : Bool := false
  /-- Time of the next check if UDP still works, and number of checks since the last answer. -/
  silence : Option (Time × Nat) := none
  /-- Latest monotonic timestamp seen by this DHT, used when saving. -/
  lastNow : Time
  /-- Rate limit for forwarded `0x20` DHT requests. -/
  forwardBucket : TokenBucket := {}

namespace Dht

/-- Transient execution state for running DHT actions and collecting events. -/
structure RunState (β : Type) [WireBytes β] where
  dht : Dht β
  events : Array (Event β) := #[]
  /-- True when a routing list or timer changed in a way that may alter snapshots. -/
  dirty : Bool := false

abbrev M (β σ : Type) [WireBytes β] := Handler β σ (Io.interface β) Empty (RunState β)

section Pure

variable {β : Type} [WireBytes β]

@[inline] def addrAllowed (d : Dht β) (addr : SocketAddr) : Bool :=
  d.ipv6 || addr.ip.isV4

/-- Advance the latest observed monotonic timestamp if `now` is newer. -/
@[inline] def noteTime (d : Dht β) (now : Time) : Dht β :=
  if d.lastNow < now then { d with lastNow := now } else d

private def requestWindow (cfg : Config) (base : Time) (requests : Nat) : Interval :=
  if requests < cfg.bootstrapTimes then Interval.at (base + cfg.bootstrapInterval.positive)
  else periodicInterval base cfg.timing.nodesRequestInterval dhtRefreshSlack

private def tableTimerOf (d : Dht β) (now : Time) (node : Node) : TableTimer :=
  if !d.udp then {}
  else
    { badAt := node.nextBadAt d.config.timing now
      pingAt := node.nextPingInterval d.config.timing now }

private def setTableTimer (d : Dht β) (key : PublicKey β .node) (next : Option TableTimer) : Dht β :=
  let prev := d.tableTimers.get? key
  let wasGood := prev.any (·.badAt.isSome)
  let isGood := next.any (·.badAt.isSome)
  let good := (if wasGood then d.tableGood - 1 else d.tableGood) + (if isGood then 1 else 0)
  let timers := match next with
    | some t => d.tableTimers.insert key t
    | none => d.tableTimers.erase key
  let tableRandomAt := if good == 0 then none else d.tableRandomAt
  { d with tableTimers := timers, tableGood := good, tableRandomAt }

private def armTableRandom (d : Dht β) (now : Time) : Dht β :=
  if !d.udp || d.tableGood == 0 then { d with tableRandomAt := none }
  else if d.tableRandomAt.isSome then d
  else
    let due := match d.tableLastRequest with
      | none => Interval.at now
      | some t =>
        let w := requestWindow d.config t d.tableRequests
        if w.latest ≤ now then Interval.at now else w
    { d with tableRandomAt := some due }

/-- Fresh addresses reported for `key` in the IP family with more reports (IPv6
wins a tie). Returns empty when `key` is already directly reachable. -/
private def reportedAddrsOf (cfg : Config) (ipv6 : Bool) (now : Time)
    (key : PublicKey β .node) (s : Search β) : Array SocketAddr :=
  if (s.list.find? key).any (!·.isBad cfg.timing now) then #[]
  else
    let v4 := s.list.entries.filterMap fun (_, node) => node.freshReturned4 cfg.timing now
    let v6 :=
      if ipv6 then s.list.entries.filterMap fun (_, node) => node.freshReturned6 cfg.timing now
      else #[]
    if v6.size ≥ v4.size then v6 else v4

private def commonIp? (addrs : Array SocketAddr) (threshold : Nat) : Option Ip :=
  (addrs.find? fun a => (addrs.filter (·.ip == a.ip)).size ≥ threshold).map (·.ip)

/-- Reported addresses and quorum when `s` is eligible to send NAT pings. -/
private def punchCandidates? (cfg : Config) (ipv6 : Bool) (now : Time)
    (key : PublicKey β .node) (s : Search β) : Option (Array SocketAddr × Nat) :=
  if !cfg.holePunching || !s.userWanted then none
  else
    let threshold := max 1 (cfg.searchSize / 2)
    let addrs := reportedAddrsOf cfg ipv6 now key s
    if addrs.size < threshold then none else some (addrs, threshold)

/-- Target IP and candidate ports when `s` is eligible to probe NAT ports. -/
private def punchTargetFrom (cfg : Config) (now : Time) (s : Search β)
    (addrs : Array SocketAddr) (threshold : Nat) : Option (Ip × Array UInt16) := do
  let peerActive := s.punching.pinged.any (now.since · ≤ cfg.punchInterval * 2)
  guard (s.punching.ready && peerActive)
  let ip ← commonIp? addrs threshold
  some (ip, (addrs.filter (·.ip == ip)).map (·.port))

/-- Recompute all cached deadlines for one search at `now`. -/
private def refreshSearch (cfg : Config) (udp ipv6 : Bool) (now : Time)
    (key : PublicKey β .node) (s : Search β) : Search β :=
  if !udp then { s with timers := {} }
  else
    let timing := cfg.timing
    let (badAt, pingAt, hasGood, hasBad) :=
      s.list.entries.foldl (init := (none, none, false, false)) fun (b, p, good, bad) (_, node) =>
        let isBad := node.isBad timing now
        ( Time.earliest b (node.nextBadAt timing now)
        , Interval.mergeOption p (node.nextPingInterval timing now)
        , good || !isBad, bad || isBad )
    let bootstrapAt :=
      if s.toBootstrap.isEmpty then none
      else some (s.timers.bootstrapAt.getD now)
    let randomAt :=
      if !hasGood then none
      else match s.lastRequest with
        | none => some (Interval.at now)
        | some t => some (requestWindow cfg t s.requests)
    let candidates := punchCandidates? cfg ipv6 now key s
    let ip := candidates.bind fun (addrs, threshold) => commonIp? addrs threshold
    -- It may work from another network, or if we reached the peer in the meantime.
    let isReached := (s.list.find? key).any (!·.isBad timing now)
    let punching :=
      if isReached || (ip.isSome && ip != s.punching.ip) then { s.punching.restart with ip }
      else s.punching
    let wait := (punching.interval cfg).positive
    -- It only works if both sides try at the same time. If the peer starts, we join in sooner.
    let joinWait := max cfg.punchInterval.positive (wait / 2)
    let isJoining := punching.pinged.any (now.since · ≤ cfg.punchInterval * 2)
      && punching.pingSent.any (· + joinWait ≤ now)
    let (punchPingAt, punchProbeAt) :=
      match candidates with
      | none => (none, none)
      | some (addrs, threshold) =>
        let pPing := if isJoining then some now else some (punching.pingSent.elim now (· + wait))
        let pProbe :=
          if (punchTargetFrom cfg now s addrs threshold).isSome then
            some (punching.punched.elim now (· + joinWait))
          else none
        (pPing, pProbe)
    { s with
      punching
      timers := { badAt, bootstrapAt, pingAt, randomAt, punchPingAt, punchProbeAt, hasBad } }

/-- Store a search with fresh deadlines. -/
private def putSearch (d : Dht β) (now : Time) (key : PublicKey β .node) (s : Search β) : Dht β :=
  { d with searches := d.searches.insert key (refreshSearch d.config d.udp d.ipv6 now key s) }

/-- Try to punch holes from another address. -/
def onNewAddress (d : Dht β) (now : Time) : Dht β :=
  d.searches.keys.foldl (init := d) fun d key =>
    match d.searches.get? key with
    | some s => d.putSearch now key { s with punching := s.punching.restart }
    | none => d

/-- Check if all our nodes stopped answering. -/
def isSilent (d : Dht β) : Bool :=
  d.silence.any (·.2 > silenceChecks)

/-- Check soon if UDP still works. We call this when we lose the route to a contact. -/
def checkSoon (d : Dht β) (now : Time) : Dht β :=
  let sooner (check : Time × Nat) : Time × Nat :=
    if check.2 == 0 then (Time.min check.1 (now + silenceCheckInterval), 0) else check
  { d with silence := d.silence.map sooner }

def soloDeadlines : Deadlines (RunState β) SoloKind where
  -- `silence` can make `loaded` due.
  kinds := [.tableBootstrap, .tableRandom, .strangers, .silence, .loaded]
  due
    | .tableBootstrap, rs =>
      if rs.dht.udp && !rs.dht.tableBootstrap.isEmpty then rs.dht.tableBootstrapAt.map Interval.at
      else none
    | .tableRandom, rs =>
      if rs.dht.udp then rs.dht.tableRandomAt else none
    | .strangers, rs =>
      if rs.dht.udp && !rs.dht.strangers.isEmpty then rs.dht.strangersAt.map Interval.at
      else none
    | .loaded, rs =>
      if rs.dht.udp && !rs.dht.loaded.isEmpty then rs.dht.loadedAt.map Interval.at
      else none
    | .silence, rs =>
      if rs.dht.udp && rs.dht.tableGood > 0 && !rs.dht.isSilent then
        rs.dht.silence.map fun (at_, _) => Interval.at at_
      else none

/-- Soonest latest deadline across all DHT timers. -/
def latest (d : Dht β) : Option Time :=
  if !d.udp then none
  else
    Time.earliest (soloDeadlines.latest { dht := d })
      (Time.earliest d.tableTimers.latest d.searches.latest)

/-- Soonest earliest eligible time across all DHT timers. -/
def earliest (d : Dht β) : Option Time :=
  if !d.udp then none
  else
    Time.earliest (soloDeadlines.earliest { dht := d })
      (Time.earliest d.tableTimers.earliest d.searches.earliest)

/-- True when the routing table contains at least one good node. -/
def isConnected (d : Dht β) (now : Time) : Bool :=
  d.routingTable.any (!·.2.isBad d.config.timing now)

/-- True when the routing table has at least one good non-LAN association (IPv4 or IPv6). -/
def isConnectedBeyondLan (d : Dht β) (now : Time) : Bool :=
  d.routingTable.any fun (_, node) => node.hasNonLanGood d.config.timing now

/-- Summary of current DHT reachability. -/
def reach (d : Dht β) (now : Time) : DhtReach :=
  if d.isSilent then {}
  else { connected := d.isConnected now, beyondLan := d.isConnectedBeyondLan now }

private def goodNodes (d : Dht β) (now : Time) (entries : Array (PublicKey β .node × Node)) :
    Array (NodeInfo β) :=
  entries.filterMap fun (key, node) =>
    (node.best? d.config.timing now).map fun a => ⟨a.addr, key⟩

/-- Local address reported by good close nodes with fresh reports. Prefers a
non-LAN address and respects `ipv6`. -/
def selfAddr (d : Dht β) (now : Time) : Option SocketAddr :=
  let timing := d.config.timing
  let seen := d.routingTable.entries.flatMap fun (_, node) =>
    if node.isBad timing now then #[]
    else
      let r6 := if d.ipv6 then (node.freshReturned6 timing now).toList else []
      let r4 := (node.freshReturned4 timing now).toList
      (r6 ++ r4).toArray
  (seen.find? (!·.ip.isLan)) <|> seen[0]?

/-- Return up to `max` good nodes from the routing table, nearest-first. -/
def closeNodes (d : Dht β) (now : Time) (max : Nat) : Array (NodeInfo β) :=
  (d.goodNodes now d.routingTable.entries).extract 0 max

/-- Return good nodes for onion circuits: those that we found with random keys, and those that are
furthest from us. Anybody who knows our node ID can run nodes close to it. If we used those, one
person could own a whole circuit, and know the address behind our identity key. -/
def randomNodes (d : Dht β) (now : Time) : Array (NodeInfo β) :=
  let found := d.randomSearches.items.flatMap fun key =>
    (d.searches.get? key).elim #[] (·.list.entries)
  (d.goodNodes now (found ++ d.routingTable.farEntries)).foldl (init := #[]) fun acc info =>
    if acc.any (·.key == info.key) then acc else acc.push info

/-- Good addresses of a node that we can use, IPv6 first. -/
private def goodAddrs (d : Dht β) (now : Time) (node : Node) : List SocketAddr :=
  (node.addressEntries.filter fun a => !a.isBad d.config.timing now && d.addrAllowed a.addr).map (·.addr)

/-- Good addresses of all nodes in our own network. -/
def lanAddrs (d : Dht β) (now : Time) : Array SocketAddr :=
  d.routingTable.entries.flatMap fun (_, node) =>
    ((d.goodAddrs now node).filter (·.ip.isLan)).toArray

/-- Good address for a searched node if known (preferring IPv6). -/
def find? (d : Dht β) (now : Time) (key : PublicKey β .node) : Option SocketAddr := do
  (d.goodAddrs now (← (← d.searches.get? key).list.find? key)).head?

private def canQueryLoaded (d : Dht β) (nodes : BoundedArray maxSavedNodes (NodeInfo β)) : Bool :=
  d.udp && d.config.loadedPerSecond > 0
    && nodes.any fun n => d.addrAllowed n.addr && n.key != d.key

/-- Load bootstrap nodes from saved state to query on upcoming wake-ups. -/
def addLoaded (d : Dht β) (now : Time) (nodes : BoundedArray maxSavedNodes (NodeInfo β)) : Dht β :=
  let d := d.noteTime now
  if nodes.isEmpty then d
  else
    let nodes := nodes.map fun n => { n with addr := n.addr.unmap }
    let loadedAt :=
      if d.canQueryLoaded nodes && !d.isConnectedBeyondLan now then some now else none
    { d with loaded := nodes, loadedIndex := 0, loadedDelay := .seconds 1, loadedAt }

/-- Tell the DHT if a relay works. -/
def setRelayed (d : Dht β) (now : Time) (relayed : Bool) : Dht β :=
  if relayed then { d with relayed }
  else
    { d with
      relayed
      loadedDelay := Duration.min d.loadedDelay offlineDelay
      loadedAt := d.loadedAt.map (Time.min · (now + offlineDelay)) }

/-- Collect good nodes to persist in saved state, deduplicated and bounded at
`maxSavedNodes`. Keeps LAN nodes and any remaining loaded bootstrap nodes. During an
outage no node is good, so we keep them all: they are our only way back. -/
def nodesToSave (d : Dht β) (now : Time := d.lastNow) : BoundedArray maxSavedNodes (NodeInfo β) :=
  let timing := d.config.timing
  let offline := !d.isConnectedBeyondLan now
  let pushUnique (st : Array (NodeInfo β) × Std.TreeSet (NodeInfo β)) (n : NodeInfo β) :=
    let (acc, seen) := st
    if acc.size ≥ maxSavedNodes || seen.contains n then st
    else (acc.push n, seen.insert n)
  let addEntries (st : Array (NodeInfo β) × Std.TreeSet (NodeInfo β))
      (entries : Array (PublicKey β .node × Node)) :=
    entries.foldl (init := st) fun st (key, node) =>
      (node.v4.toList ++ node.v6.toList).foldl (init := st) fun st a =>
        if offline || (!a.isBad timing now && !a.isExpired timing now) then
          pushUnique st ⟨a.addr, key⟩
        else st
  let st := addEntries (#[], {}) d.routingTable.entries
  let st := d.randomSearches.items.foldl (init := st) fun st key =>
    match d.searches.get? key with
    | some s => addEntries st s.list.entries
    | none => st
  let (merged, _) := d.loaded.items.foldl pushUnique st
  BoundedArray.truncate merged

/-- Stop a user-requested search for `key`. Background random searches stay active. -/
def removeSearch (d : Dht β) (now : Time) (key : PublicKey β .node) : Dht β :=
  let d := d.noteTime now
  match d.searches.get? key with
  | none => d
  | some s =>
    if s.isRandom then d.putSearch now key { s with userWanted := false, punching := {} }
    else { d with searches := d.searches.erase key }

end Pure

section Crypto

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Insert `node` into a bounded array, keeping the entries closest to `base`. -/
private def addClosest (base : Fixed β 32) (nodes : BoundedArray cap (NodeInfo β))
    (node : NodeInfo β) : BoundedArray cap (NodeInfo β) :=
  match nodes.push node with
  | (nodes', none) => nodes'
  | (_, some _) =>
    let isFurther (a b : NodeInfo β) := compareDistance base a.key.bytes b.key.bytes == .gt
    let furthest? := nodes.foldl (init := none) fun f? n =>
      if f?.all (isFurther n) then some n else f?
    match furthest?.filter (isFurther · node) with
    | some furthest => nodes.map fun n => if n.key == furthest.key then node else n
    | none => nodes

/-- True when a search can accept a new node with `key`: it has room, `key` is close enough, or a
bad node can go. We only look for a bad node if the timers say that there can be one. -/
private def storeOk (timing : Timing) (now : Time) (s : Search β)
    (key : PublicKey β .node) : Bool :=
  s.list.inReach key
    || ((s.timers.hasBad || s.timers.badAt.any (· ≤ now))
      && s.list.entries.any (·.2.isBad timing now))

/-- Record a response from `key` at `addr` in one list. Returns the updated list
and whether any entry changed. If another key used `addr`, that entry is removed
before inserting the new node. -/
private def heardInList (timing : Timing) (now : Time) (addr : SocketAddr)
    (key : PublicKey β .node) (evict : Bool) (l : ClientList β Node) :
    ClientList β Node × Bool :=
  if let some old := l.find? key then
    let updated := old.heardFrom now addr
    if updated == old then (l, false) else (l.modify key (fun _ => updated), true)
  else
    let (l, removed) :=
      match l.entries.find? (·.2.hasAddr addr) with
      | some (oldKey, _) => (l.remove oldKey, true)
      | none => (l, false)
    let (l, droppedBad) :=
      if l.isFull then
        match l.entries.find? (·.2.isBad timing now) with
        | some (bad, _) => (l.remove bad, true)
        | none => (l, false)
      else (l, false)
    if l.isFull && !evict then (l, removed || droppedBad)
    else if l.viable key then (l.insert key (.new now addr), true)
    else (l, removed || droppedBad)

/-- True when the routing table can accept a node with `key`. -/
def tableAddable (d : Dht β) (now : Time) (key : PublicKey β .node) : Bool :=
  key != d.key && d.config.bucketSize != 0
    && (!d.routingTable.bucketFull key
      || (d.routingTable.bucketEntries key).any (·.2.isBad d.config.timing now))

/-- Good address for `key` from its search list or the routing table (preferring IPv6). -/
def knownAddr? (d : Dht β) (now : Time) (key : PublicKey β .node) : Option SocketAddr :=
  d.find? now key <|> (d.routingTable.find? key).bind fun node => (d.goodAddrs now node).head?

/-- Refresh the deadlines of a routing-table node. -/
private def refreshTimer (d : Dht β) (now : Time) (key : PublicKey β .node) : Dht β :=
  d.setTableTimer key ((d.routingTable.find? key).map (d.tableTimerOf now))

/-- Stop using the address of a searched node if it didn't answer there for `timeout`. This is for a
node that still talks to us through a relay. It probably has a new address. We then try the ones that
other nodes report. If it answers at the same address again, only the session can't use it, and we
don't try again for `pingInterval`. -/
def addressFailed (d : Dht β) (now : Time) (key : PublicKey β .node) (timeout : Duration) : Dht β :=
  let timing := d.config.timing
  match d.searches.get? key with
  | none => d
  | some s =>
    let recent := s.failed.filter fun (_, time) => now < time + timing.pingInterval
    let isFailed (a : AddressEntry) : Bool :=
      !a.isBad timing now && a.heard + timeout ≤ now && recent.all (·.1 != a.addr)
    let failed := ((s.list.find? key).elim [] (·.addressEntries)).filter isFailed
    if failed.isEmpty then d
    else
      let fail (a : AddressEntry) : AddressEntry :=
        if isFailed a then { a with heard := now - timing.badTimeout } else a
      d.putSearch now key
        { s with
          failed := failed.map (·.addr, now) ++ recent
          list := s.list.modify key fun n => { n with v4 := n.v4.map fail, v6 := n.v6.map fail } }

/-- Insert or update a responding node across the routing table and all searches. -/
def addToLists (d : Dht β) (now : Time) (addr : SocketAddr) (key : PublicKey β .node) : Dht β :=
  let d := d.noteTime now
  let addr := addr.unmap
  if key == d.key || !d.addrAllowed addr then d
  else
    let timing := d.config.timing
    let (d, routingTable) :=
      match d.routingTable.entries.find? (fun (k, n) => k != key && n.hasAddr addr) with
      | some (oldKey, _) => (d.setTableTimer oldKey none, d.routingTable.remove oldKey)
      | none => (d, d.routingTable)
    let before := routingTable.bucketEntries key
    let routingTable := routingTable.update key fun l => (heardInList timing now addr key false l).1
    let after := routingTable.bucketEntries key
    let d := { d with routingTable }
    let d := before.foldl (init := d) fun d (k, _) =>
      if after.any (·.1 == k) then d else d.setTableTimer k none
    let d := (d.refreshTimer now key).armTableRandom now
    let d :=
      if !addr.ip.isLan && d.loaded.size > maxAnchors
          && (d.routingTable.find? key).any (·.hasNonLanGood timing now) then
        { d with loaded := .truncate (d.loaded.items.extract 0 maxAnchors) }
      else d
    d.searches.foldl (init := d) fun d target s =>
      -- Most nodes are too far away for most searches.
      if !storeOk timing now s key && !s.list.entries.any (·.2.hasAddr addr) then d
      else
        let (list, changed) := heardInList timing now addr key true s.list
        if changed then d.putSearch now target { s with list } else d

/-- Queue a newly discovered node in every list that can accept it and lacks a
good entry for that IP family. Skips the local key, disallowed IP families, and
non-routable addresses (LAN unicast allowed only when `allowLan` is true). -/
private def offer (d : Dht β) (now : Time) (allowLan : Bool) (node : NodeInfo β) : Dht β :=
  let node := { node with addr := node.addr.unmap }
  if !d.udp || node.key == d.key || !d.addrAllowed node.addr || !node.addr.isRoutable allowLan then d
  else
    let timing := d.config.timing
    let d :=
      if d.tableAddable now node.key
          && !d.tableBootstrap.any (·.key == node.key)
          && !(d.routingTable.find? node.key).any (·.isGoodFor timing now node.addr.ip) then
        { d with
          tableBootstrap := addClosest d.key.bytes d.tableBootstrap node
          tableBootstrapAt := some (d.tableBootstrapAt.getD now) }
      else d
    d.searches.foldl (init := d) fun d target s =>
      if storeOk timing now s node.key
          && !s.toBootstrap.any (·.key == node.key)
          && !(s.list.find? node.key).any (·.isGoodFor timing now node.addr.ip) then
        d.putSearch now target { s with toBootstrap := addClosest target.bytes s.toBootstrap node }
      else d

/-- Record that `reporter` returned `node` for the local key or a searched key. -/
private def returned (d : Dht β) (now : Time) (allowLan : Bool) (reporter : PublicKey β .node)
    (node : NodeInfo β) : Dht β :=
  let addr := node.addr.unmap
  if !d.addrAllowed addr || !addr.isRoutable allowLan then d
  else if node.key == d.key then
    { d with routingTable := d.routingTable.modify reporter (·.reported now addr) }
  else
    match (d.searches.get? node.key).filter (·.list.contains reporter) with
    | some s => d.putSearch now node.key { s with list := s.list.modify reporter (·.reported now addr) }
    | none => d

/-- Return up to `maxSentNodes` good nodes closest to `target` across all lists, nearest first.
LAN addresses are included only when `toLan` is true. The requester is not
excluded so peers learn their own observed address. -/
def closest (d : Dht β) (now : Time) (target : Fixed β 32) (toLan : Bool) :
    BoundedArray maxSentNodes (NodeInfo β) :=
  -- We look at all our nodes for every request. Most of them are too far away.
  let consider (acc : ClientList β SocketAddr) (entry : PublicKey β .node × Node) :=
    if !acc.viable entry.1 then acc
    else match entry.2.bestFor? d.config.timing now toLan with
      | some a => acc.insert entry.1 a.addr
      | none => acc
  let nodes := d.routingTable.entries.foldl consider (.empty ⟨target⟩ maxSentNodes)
  let nodes := d.searches.foldl (fun acc _ s => s.list.entries.foldl consider acc) nodes
  .truncate (nodes.entries.map fun (key, addr) => ⟨addr, key⟩)

private def addSearchWith (d : Dht β) (now : Time) (key : PublicKey β .node)
    (isRandom userWanted : Bool) : Dht β :=
  let d := d.noteTime now
  match d.searches.get? key with
  | some s =>
    d.putSearch now key
      { s with isRandom := s.isRandom || isRandom, userWanted := s.userWanted || userWanted }
  | none =>
    let toBootstrap := (d.closest now key.bytes true).filter fun n =>
      n.key != d.key && d.addrAllowed n.addr
    d.putSearch now key { list := .empty key d.config.searchSize, toBootstrap, isRandom, userWanted }

/-- Start a user search for `key`, seeded with the closest known good nodes. -/
def addSearch (d : Dht β) (now : Time) (key : PublicKey β .node) : Dht β :=
  d.addSearchWith now key false true

/-- Create a new DHT state with two random background searches. -/
def init (config : Config) (handle : BoxHandle .node) (key : PublicKey β .node)
    (udp : Bool := true) (ipv6 : Bool := true) :
    Handler β σ (Io.interface β) Empty Unit (Dht β) := do
  let now ← Handler.now
  let mut d : Dht β :=
    { config, udp, ipv6, handle, key
      routingTable := .empty key config.bucketSize
      nodeRequests := .empty config.timing.responseTimeout
      pings := .empty config.timing.responseTimeout
      lastNow := now }
  for _ in [0:randomSearchCount] do
    let random ← Handler.randSecret .node
    let rkey : PublicKey β .node := random.publicKey
    d := d.addSearchWith now rkey true false
    let (rs, _) := d.randomSearches.push rkey
    d := { d with randomSearches := rs }
  return d

private def emitEvent (e : Event β) : M β σ Unit :=
  modify fun rs => { rs with events := rs.events.push e }

private def modifyDht (f : Dht β → Dht β) : M β σ Unit :=
  modify fun rs => { rs with dht := f rs.dht }

private def markDirty : M β σ Unit :=
  modify fun rs => { rs with dirty := true }

private def sendPacket (to : SocketAddr) (packet : DhtPacket β) : M β σ Unit :=
  Handler.askDirect (.send to (Wire.encode packet))

private inductive PendingKind where
  | pings
  | nodes

private def getPending (d : Dht β) : PendingKind → Pending d.config.pendingSize (NodeInfo β)
  | .pings => d.pings
  | .nodes => d.nodeRequests

private def setPending (d : Dht β) (kind : PendingKind)
    (p : Pending d.config.pendingSize (NodeInfo β)) : Dht β :=
  match kind with
  | .pings => { d with pings := p }
  | .nodes => { d with nodeRequests := p }

private def sendPending {α : Type} {s : Span} [Wire β α s] (kind : PendingKind)
    (to : NodeInfo β) (mkBody : RequestId → α)
    (mkPacket : Envelope β α → DhtPacket β) : M β σ Unit := do
  let to := { to with addr := to.addr.unmap }
  let rs ← get
  let d := rs.dht
  if !d.udp || to.key == d.key || !d.addrAllowed to.addr then return
  let now ← Handler.now
  let rand ← Handler.randU64
  let (id, pending) := (getPending d kind).add now rand to
  let some (nonce, payload) ← Handler.keySeal d.handle to.key (mkBody id) | return
  set { rs with dht := (setPending d kind pending).noteTime now }
  sendPacket to.addr (mkPacket ⟨d.key, nonce, payload⟩)

private def sendNodesRequest (to : NodeInfo β) (target : PublicKey β .node) : M β σ Unit :=
  sendPending .nodes to (NodesRequest.mk target) .nodesRequest

private def sendPing (to : NodeInfo β) : M β σ Unit :=
  sendPending .pings to PingRequest.mk .pingRequest

/-- Bootstrap by asking `node` for nodes close to the local key. If the client named it, we ask it
again later, because the packet can get lost and UDP can start to work later. A node can have an
IPv4 and an IPv6 address. We keep both, because maybe only one of them works here. -/
def bootstrap (node : NodeInfo β) (isNamed : Bool := true) : M β σ Unit := do
  let now ← Handler.now
  let key := (← get).dht.key
  if isNamed then
    let isOther (n : NodeInfo β) : Bool :=
      n.key != node.key || n.addr.unmap.ip.isV4 != node.addr.unmap.ip.isV4
    modifyDht fun d => { d with
      loaded := .truncate (#[node] ++ d.loaded.items.filter isOther)
      loadedAt := d.loadedAt <|> some (now + d.loadedDelay.positive) }
  sendNodesRequest node key

/-- Ask `node` for nodes close to `target`. -/
def ask (node : NodeInfo β) (target : PublicKey β .node) : M β σ Unit :=
  sendNodesRequest node target

/-- Pick the best good association to route a DHT request through `node`. -/
private def routeAddressEntry? (d : Dht β) (now : Time) (node : Node) : Option AddressEntry :=
  let timing := d.config.timing
  let good (a : AddressEntry) := !a.isBad timing now && d.addrAllowed a.addr
  let g4 := node.v4.filter good
  let g6 := node.v6.filter good
  let r4 := (node.freshReturned4 timing now).isSome
  let r6 := (node.freshReturned6 timing now).isSome
  if !r4 && !r6 then none
  else
    (if r4 then g4 else none) <|> (if r6 then g6 else none) <|> g4 <|> g6

/-- Encrypt a `0x20` request for `key` that other nodes forward. -/
private def sealRequest (key : PublicKey β .node) (body : RequestBody β) :
    M β σ (Option (DhtPacket β)) := do
  let d := (← get).dht
  let some (nonce, payload) ← Handler.keySeal d.handle key body | return none
  let req : DhtRequest β := ⟨key, d.key, nonce, payload⟩
  return if req.canDeliverLocal then some (.request req) else none

/-- Send a `0x20` request to `key`, directly if it answers us, or through peers that recently
reported it. Sends nothing if `body` is invalid, or if fewer than a quarter of `searchSize`
peers report `key` in one IP family. -/
def routeTo (key : PublicKey β .node) (body : RequestBody β) : M β σ Nat := do
  let d := (← get).dht
  if !d.udp || !DhtRequest.canSendBody body then return 0
  let now ← Handler.now
  let timing := d.config.timing
  let some search := d.searches.get? key | return 0
  if let some addr := d.find? now key then
    let some packet ← sealRequest key body | return 0
    sendPacket addr packet
    return 1
  let (c4, c6, targets) := search.list.entries.foldl (init := (0, 0, #[]))
    fun (c4, c6, acc) (_, node) =>
      match d.routeAddressEntry? now node with
      | none => (c4, c6, acc)
      | some a =>
        let c4 := if (node.freshReturned4 timing now).isSome then c4 + 1 else c4
        let c6 := if (node.freshReturned6 timing now).isSome then c6 + 1 else c6
        (c4, c6, acc.push a)
  if targets.isEmpty || max c4 c6 < d.config.searchSize / 4 then return 0
  let some packet ← sealRequest key body | return 0
  for a in targets do
    sendPacket a.addr packet
  return targets.size

/-- Route a `0x20` request to `key` through one random node that recently reported it. -/
private def routeOne (key : PublicKey β .node) (body : RequestBody β) : M β σ Bool := do
  let d := (← get).dht
  if !d.udp || !DhtRequest.canSendBody body then return false
  let now ← Handler.now
  let some search := d.searches.get? key | return false
  let knowing := search.list.entries.flatMap fun (_, node) =>
    if node.hasFreshReport d.config.timing now then (d.goodAddrs now node).toArray else #[]
  let some addr := knowing[← Handler.randBelow knowing.size]? | return false
  let some packet ← sealRequest key body | return false
  sendPacket addr packet
  return true

private def storeSearch (now : Time) (key : PublicKey β .node) (s : Search β) : M β σ Unit :=
  modifyDht (·.putSearch now key s)

/-- Handle an incoming NAT ping request or response from a searched peer. -/
private def handleNatPing (sender : PublicKey β .node) (data : β) : M β σ Unit := do
  let d := (← get).dht
  if !d.config.holePunching then return
  let some search := d.searches.get? sender | return
  let some (kind, id) := (natPingCodec (β := β)).decode data | return
  let now ← Handler.now
  if kind == 0 then
    discard <| routeOne sender (natPingBody 1 id)
    storeSearch now sender { search with punching := { search.punching with pinged := some now } }
  else if kind == 1 && search.punching.pingId == some id then
    storeSearch now sender
      { search with punching := { search.punching with pingId := none, ready := true } }

private def wantsStranger (d : Dht β) (now : Time) (node : NodeInfo β) : Bool :=
  let timing := d.config.timing
  let byClose := d.tableAddable now node.key
    && !(d.routingTable.find? node.key).any (·.isGoodAt timing now node.addr)
  let bySearch := d.searches.foldl (init := false) fun acc _ s =>
    acc || (storeOk timing now s node.key
      && !(s.list.find? node.key).any (·.isGoodAt timing now node.addr))
  byClose || bySearch

/-- Queue an unknown requester for a batched ping if the routing table or any
search can accept it. A searched peer missing a good entry at `node.addr` gets
an immediate ping, at most once per `strangerPingInterval`, even when its
routing-table bucket is full. -/
private def addStranger (node : NodeInfo β) : M β σ Unit := do
  let node := { node with addr := node.addr.unmap }
  let d := (← get).dht
  if !d.udp || node.key == d.key || !d.addrAllowed node.addr then return
  let now ← Handler.now
  if let some s := d.searches.get? node.key then
    if s.userWanted && !(s.list.find? node.key).any (·.isGoodAt d.config.timing now node.addr) then
      let step := d.config.timing.strangerPingInterval.positive
      if s.lastStrangerPing.all (step ≤ now.since ·) then
        storeSearch now node.key { s with lastStrangerPing := some now }
        sendPing node
      return
  if !d.wantsStranger now node then return
  if d.strangers.any (·.key == node.key) then return
  let step := d.config.timing.strangerPingInterval.positive
  let due := d.lastStrangerPing.elim now fun t => Time.max now (t + step)
  modifyDht fun d => { d with
    strangers := addClosest d.key.bytes d.strangers node
    strangersAt := some (d.strangersAt.getD due) }

private def handleResponse {α : Type} {s : Span} [Wire β α s] (kind : PendingKind)
    (now : Time) (source : SocketAddr) (e : Envelope β α) (getId : α → RequestId)
    (after : α → Dht β → Dht β := fun _ d => d) : M β σ Unit := do
  -- The request ID lives inside the encrypted payload, so decrypt first, then
  -- peek and erase only after both sender key and source address match.
  let d := (← get).dht
  let sender := e.sender
  let some resp ← Handler.keyOpen d.handle sender e.nonce e.payload | return
  let id := getId resp
  let some node := (getPending d kind).peek? now id | return
  if node != ⟨source, sender⟩ then return
  modifyDht fun d =>
    { after resp ((setPending d kind ((getPending d kind).erase id)).addToLists now source sender) with
      silence := some (now + silenceTimeout, 0) }
  markDirty
  if (d.searches.get? sender).any (·.userWanted) then
    emitEvent (.found sender source)

/-- Handle one decoded DHT packet received from `source`. -/
def handlePacket (source : SocketAddr) (packet : DhtPacket β) : M β σ Unit := do
  let now ← Handler.now
  modifyDht (·.noteTime now)
  let source := source.unmap
  let d := (← get).dht
  if !d.udp || !d.addrAllowed source then return
  let sender := packet.sender
  if sender == d.key then return
  match packet with
  | .pingRequest e =>
    let some req ← Handler.keyOpen d.handle sender e.nonce e.payload | return
    if let some (nonce, payload) ← Handler.keySeal d.handle sender (PingResponse.mk req.id) then
      sendPacket source (.pingResponse ⟨d.key, nonce, payload⟩)
    addStranger ⟨source, sender⟩
  | .pingResponse e =>
    handleResponse .pings now source e (·.id)
  | .nodesRequest e =>
    let some req ← Handler.keyOpen d.handle sender e.nonce e.payload | return
    let nodes := d.closest now req.target.bytes source.ip.isLan
    if !nodes.isEmpty then
      if let some (nonce, payload) ←
          Handler.keySeal d.handle sender (NodesResponse.mk nodes req.id) then
        sendPacket source (.nodesResponse ⟨d.key, nonce, payload⟩)
    addStranger ⟨source, sender⟩
  | .nodesResponse e =>
    let allowLan := source.ip.isLan
    handleResponse .nodes now source e (·.id) fun resp d =>
      resp.nodes.items.foldl (fun d n => (d.offer now allowLan n).returned now allowLan sender n) d
  | .request r =>
    -- Check the destination before calling `keyOpen` so forwarded packets never trigger DH.
    if r.to == d.key then
      if !r.canDeliverLocal then return
      let some body ← Handler.keyOpen d.handle sender r.nonce r.payload | return
      if WireBytes.isEmpty body.data then return
      if body.id == PacketType.innerNatPing then
        handleNatPing sender body.data
      else
        emitEvent (.request source sender body)
    else
      if !r.canForward || r.to == r.sender then return
      if let some node := d.routingTable.find? r.to then
        let timing := d.config.timing
        let target := node.addressEntries.find? fun a =>
          d.addrAllowed a.addr
            && !a.isBad timing now
            && !a.isExpired timing now
            && a.addr != source
            && a.addr.isRoutable source.ip.isLan
        if let some a := target then
          let some bucket := d.forwardBucket.take forwardBurst forwardRefill now | return
          modifyDht ({ · with forwardBucket := bucket })
          sendPacket a.addr packet

/-- Send a random nodes request for `base` chosen from `good` (nearest-first),
biased towards closer nodes. -/
private def sendBiasedRandom (base : PublicKey β .node) (good : Array (NodeInfo β)) : M β σ Unit := do
  if good.isEmpty then return
  let first ← Handler.randBelow good.size
  let second ←
    if first + 1 == good.size then pure 0
    else Handler.randBelow (good.size - (first + 1))
  if let some node := good[pickCloserIndex good.size first second]? then
    sendNodesRequest node base

/-- Addresses of all nodes in `entries` that satisfy `p`. -/
private def addressesWhere (entries : Array (PublicKey β .node × Node))
    (p : AddressEntry → Bool) : Array (NodeInfo β) :=
  entries.flatMap fun (key, node) =>
    ((node.addressEntries.filter p).map fun a => ⟨a.addr, key⟩).toArray

/-- No node answers any more. Each node that we know can be our way back, so we now ask all of them
again and again. -/
private def lostNetwork (d : Dht β) (now : Time) : Dht β :=
  let nodes := (addressesWhere d.routingTable.entries fun _ => true).filter (!d.loaded.contains ·)
  { d with
    loaded := .truncate (d.loaded.items ++ nodes)
    loadedIndex := 0
    loadedDelay := .seconds 1
    loadedAt := some now }

/-- Get the nodes to ask in the next round while we are offline, and the index for the round after
it. The client named half of them. After a long outage, most of the others can be gone. -/
private def nextRound (d : Dht β) : Array (NodeInfo β) × Nat :=
  let half := d.config.loadedPerSecond / 2
  let start := maxAnchors + d.loadedIndex
  let others := d.loaded.items.extract start (start + half)
  let named := d.loaded.items.extract 0 maxAnchors
  let count := d.config.loadedPerSecond - others.size
  -- Take the first and the last ones in turn.
  let first := if d.loadedIndex / half % 2 == 0 then 0 else named.size - count
  let next := if start + half < d.loaded.size then d.loadedIndex + half else 0
  (named.extract first (first + count) ++ others, next)

private def fireTableNode (key : PublicKey β .node) (kind : TableKind) : M β σ Unit := do
  let now ← Handler.now
  let d := (← get).dht
  match kind with
  | .badExpiry =>
    modifyDht (·.refreshTimer now key)
    markDirty
    -- We usually notice the silence before. But if the device slept, all nodes are bad at once.
    if (← get).dht.tableGood == 0 && !d.isSilent then
      modifyDht (·.lostNetwork now)
  | .ping =>
    let timing := d.config.timing
    modifyDht fun d =>
      { d with routingTable := d.routingTable.modify key (·.markAsked timing now) }.refreshTimer now key
    for a in ((d.routingTable.find? key).elim [] (·.addressEntries)).filter (·.isDue timing now) do
      sendNodesRequest ⟨a.addr, key⟩ d.key

/-- Ping `key` on candidate ports around those reported for its NAT. -/
private def punch (key : PublicKey β .node) (ip : Ip) (ports : Array UInt16)
    (punching : Punching) : M β σ Punching := do
  let some first := ports[0]? | return punching
  let cfg := (← get).dht.config
  let mut p := punching
  if ports.all (· == first) then
    if first != 0 then
      sendPing ⟨⟨ip, first⟩, key⟩
  else
    for i in [0:cfg.punchPorts] do
      let n := i + p.index
      let delta := n / (2 * ports.size)
      let base := (ports[(n / 2) % ports.size]?.getD first).toNat
      if n % 2 == 0 then
        let port := base + delta
        if 0 < port && port ≤ 65535 then
          sendPing ⟨⟨ip, port.toUInt16⟩, key⟩
      else if delta != 0 && delta < base then
        sendPing ⟨⟨ip, (base - delta).toUInt16⟩, key⟩
    p := { p with index := p.index + cfg.punchPorts }
  if p.tries > cfg.normalPunches then
    for i in [0:cfg.punchPorts] do
      let port := (1024 + i + p.index2).toUInt16
      if port != 0 then
        sendPing ⟨⟨ip, port⟩, key⟩
    p := { p with index2 := p.index2 + cfg.punchPorts / 2 }
  return { p with tries := p.tries + 1 }

private def fireSearch (key : PublicKey β .node) (kind : SearchKind) : M β σ Unit := do
  let now ← Handler.now
  let d := (← get).dht
  let some s := d.searches.get? key | return
  let cfg := d.config
  match kind with
  | .badExpiry =>
    storeSearch now key s
    if s.isRandom then markDirty
  | .bootstrap =>
    let batch := s.toBootstrap.items
    storeSearch now key { s with toBootstrap := .empty, timers := { s.timers with bootstrapAt := none } }
    for node in batch do
      sendNodesRequest node key
  | .ping =>
    storeSearch now key { s with list := s.list.map fun _ => Node.markAsked cfg.timing now }
    for node in addressesWhere s.list.entries (·.isDue cfg.timing now) do
      sendNodesRequest node key
  | .randomRequest =>
    let good := addressesWhere s.list.entries (!·.isBad cfg.timing now)
    if good.isEmpty then
      storeSearch now key s
    else
      storeSearch now key { s with lastRequest := some now, requests := s.requests + 1 }
      sendBiasedRandom key good
  | .punchPing =>
    if (punchCandidates? cfg d.ipv6 now key s).isNone then
      storeSearch now key s
    else
      let id ← match s.punching.pingId with
        | some id => pure id
        | none => Handler.randU64
      storeSearch now key { s with punching := { s.punching with pingId := some id, pingSent := some now } }
      discard <| routeTo key (natPingBody 0 id)
  | .punchProbe =>
    let target := (punchCandidates? cfg d.ipv6 now key s).bind fun (addrs, threshold) =>
      punchTargetFrom cfg now s addrs threshold
    match target with
    | some (ip, ports) =>
      let mut p := s.punching
      if p.punched.all (cfg.punchReset ≤ now.since ·) then
        p := p.restart
      p ← punch key ip ports p
      storeSearch now key { s with punching := { p with punched := some now, ready := false } }
    | none =>
      storeSearch now key s

private def fireSolo (kind : SoloKind) : M β σ Unit := do
  let now ← Handler.now
  let d := (← get).dht
  match kind with
  | .tableBootstrap =>
    let batch := d.tableBootstrap.items
    modifyDht ({ · with tableBootstrap := .empty, tableBootstrapAt := none })
    for node in batch do
      sendNodesRequest node d.key
  | .tableRandom =>
    let good := addressesWhere d.routingTable.entries (!·.isBad d.config.timing now)
    if good.isEmpty then
      modifyDht ({ · with tableRandomAt := none })
    else
      let tableRequests := d.tableRequests + 1
      modifyDht ({ · with
        tableLastRequest := some now, tableRequests
        tableRandomAt := some (requestWindow d.config now tableRequests) })
      sendBiasedRandom d.key good
  | .strangers =>
    let batch := d.strangers.items
    modifyDht ({ · with strangers := .empty, strangersAt := none, lastStrangerPing := some now })
    for node in batch do
      if (← get).dht.wantsStranger now node then
        sendPing node
  | .silence =>
    let some (_, checks) := d.silence | return
    modifyDht ({ · with silence := some (now + silenceCheckInterval, checks + 1) })
    if checks < silenceChecks then
      for node in d.closeNodes now d.config.bucketSize do
        sendNodesRequest node d.key
    else
      modifyDht (·.lostNetwork now)
      markDirty
  | .loaded =>
    if (d.reach now).beyondLan then
      let index := if d.loadedIndex < d.loaded.size then d.loadedIndex else 0
      modifyDht ({ · with
        loadedIndex := index + 1
        loadedDelay := .seconds 1
        loadedAt := some (now + anchorInterval) })
      if let some node := d.loaded.get? index then
        sendNodesRequest node d.key
    else if !d.canQueryLoaded d.loaded
        || (d.isConnected now && d.loaded.all (·.addr.ip.isLan)) then
      -- We found our LAN, and don't know anybody outside. `lostNetwork` starts this again.
      modifyDht ({ · with loadedAt := none })
    else
      let (nodes, loadedIndex) := d.nextRound
      let longest := if d.relayed then relayedDelay else offlineDelay
      let loadedDelay :=
        if loadedIndex == 0 then Duration.min (d.loadedDelay * 2) longest else d.loadedDelay
      modifyDht ({ · with
        loadedIndex
        loadedDelay
        loadedAt := some (now + loadedDelay.positive) })
      for node in nodes do
        sendNodesRequest node d.key

private def tableTimed : Timed β σ (Io.interface β) Empty (RunState β)
    (PublicKey β .node) TableTimer TableKind where
  deadlines := tableDeadlines
  fire := fireTableNode

private def searchTimed : Timed β σ (Io.interface β) Empty (RunState β)
    (PublicKey β .node) (Search β) SearchKind where
  deadlines := searchDeadlines β
  fire := fireSearch

private def soloTimed : SoloTimed β σ (Io.interface β) Empty (RunState β) SoloKind where
  deadlines := soloDeadlines
  fire := fireSolo

/-- Fire all eligible DHT timers. -/
def handleTimer : M β σ Unit := do
  let now ← Handler.now
  modifyDht (·.noteTime now)
  if (← get).dht.udp then
    tableTimed.handleTimer (·.dht.tableTimers)
    soloTimed.handleTimer
    searchTimed.handleTimer (·.dht.searches)

end Crypto

end Dht

end Tox.Overlay
