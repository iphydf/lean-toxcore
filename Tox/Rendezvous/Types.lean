import Tox.Base.BoundedArray
import Tox.Base.Pending
import Tox.Base.Time
import Tox.Base.WireBytes
import Tox.Crypto.Key
import Tox.Crypto.KeyRing
import Tox.Framework.Metrics
import Tox.Framework.Timed
import Tox.Overlay.Interface
import Tox.Rendezvous.Circuit
import Tox.Wire.Common

/-!
Core state types, gate flags, and pure deadline declarations for the
`Rendezvous` layer.
-/

namespace Tox.Rendezvous

open Crypto Framework Wire

/-- Delay before the first periodic query to a newly added self-announce node
when no immediate announce was sent. -/
def newNodeDelay : Duration := .seconds 1

/-- Maximum `runCount` kept for exponential lookup backoff (2^12 >= 3600). -/
def maxRunCount : Nat := 14

/-- Stop increasing the delay between packets with our node ID after this many. -/
def maxNodeIdTries : Nat := 5

/-- Time between two requests for contacts. When we start, we look for all of them at once. Routers
drop packets if we send thousands in the same moment. 100 contacts take about 3 seconds like this. -/
def requestSpacing : Duration := .millis 4

/-- We search with a new key after this time. Otherwise, the nodes near the key of a contact would
see that it's still us. Once we search rarely, each of them sees a new key every time. -/
def searchKeyLifetime : Duration := .seconds 60

/-- We ask a node about a contact again at least this often, with this many contacts. This makes
about 24 requests an hour for a contact, or 2400 for all of them if we have more than 100. We don't
search more often for some contacts, because the nodes near them must not find out that we met them
recently. -/
def longestContactInterval (contacts : Nat) : Duration :=
  max (.seconds 600) (min (.seconds 3600) (.seconds (6 * contacts)))

/-- Requests that we send at once while we look for a circuit that works. If as many get no answer,
we look for another one. -/
def requestsAtOnce : Nat := 6

/-- In a small network, we wait for this long until we ask the node where the circuit starts. At the
start, a node in our own network often answers before all others. -/
def smallNetworkWait : Duration := .seconds 5

/-- Whether one of our circuits works. -/
inductive CircuitSearch where
  /-- We look for one. These are the times of our first and last requests. -/
  | looking (asked : Option (Time × Time) := none)
  /-- Somebody answered. Since then, we sent this many announcements, and the last one at this time.
  We count up to `requestsAtOnce`. -/
  | found (silence : Option (Nat × Time) := none)
  deriving DecidableEq, Repr

namespace CircuitSearch

def isFound : CircuitSearch → Bool
  | .found _ => true
  | .looking _ => false

/-- Check if we have looked for other nodes for long enough. See `smallNetworkWait`. -/
def hasWaited : CircuitSearch → Bool
  | .looking times => times.any fun (first, last) => smallNetworkWait ≤ last.since first
  | .found _ => true

/-- Remember that we sent an announcement. -/
def expectAnswer (now : Time) : CircuitSearch → CircuitSearch
  | .found none => .found (some (1, now))
  | .found (some (count, time)) =>
    .found (some (if count < requestsAtOnce then (count + 1, now) else (count, time)))
  | s => s

/-- Remember that we asked some nodes, or couldn't ask any. -/
def asked (now : Time) : CircuitSearch → CircuitSearch
  | .looking times => .looking (some (times.elim now (·.1), now))
  | s => s

/-- Get the time when we look again, or for the first time. While nobody answers, we ask less and
less often. -/
def nextLook (cfg : Config) (started : Time) : CircuitSearch → Option Time
  | .looking none => some started
  | .looking (some (first, last)) =>
    some (last + max (.seconds 1) (min cfg.announceStored (last.since first / 4)))
  | .found (some (count, time)) =>
    if count ≥ requestsAtOnce then some (time + cfg.circuitTimeout) else none
  | .found none => none

end CircuitSearch

/-- Announce status reported by a node for a list's target key. -/
inductive Stored where
  | no
  | found
  | announced
  deriving DecidableEq, Repr

/-- Entry for a node close to an announced or searched key. -/
structure ClientNode (β : Type) [WireBytes β] where
  node : NodeInfo β
  cookie : Tag32 β
  dataKey : Option (PublicKey β .data) := none
  stored : Stored
  added : Time
  /-- Earliest time for the first periodic query after insertion. -/
  pingAfter : Option Time := none
  lastPinged : Option Time := none
  /-- Unanswered requests sent since the last response. -/
  pings : Nat := 0
  /-- ID of the circuit used by the last response. -/
  circuit : Option UInt32 := none
  /-- True if this node got the last packet with our node ID. -/
  hasNodeId : Bool := false
  deriving DecidableEq, Repr

/-- Identifier of the node list owning a pending announce request. -/
inductive ListId (β : Type) [WireBytes β] where
  | self
  | contact (key : PublicKey β .identity)
  | group (chatId : SignPublicKey β .group)
  deriving DecidableEq, Repr

/-- Metadata stored for a pending announce request. -/
structure Sent (β σ : Type) [WireBytes β] where
  list : ListId β
  node : NodeInfo β
  circuit : UInt32
  /-- Opens the answer to a search. We may use a new key by then. -/
  shared : Option (SharedKey σ)

/-- Debounced self-announce connectivity state. -/
inductive AnnounceState where
  | down
  | up
  | falling (since : Time)
  deriving DecidableEq, Repr

def AnnounceState.isUp : AnnounceState → Bool
  | .up | .falling _ => true
  | .down => false

def AnnounceState.label : AnnounceState → String
  | .down => "down"
  | .up => "up"
  | .falling _ => "falling"

/-- Layer-wide flags that gate contact and group deadlines. Passed into
`contactDeadlines` and `groupDeadlines` so member records carry no cached
deadlines or copies of global flags. -/
structure Gates where
  canBuild : Bool := false
  searching : Bool := false
  dhtConnected : Bool := false
  deriving DecidableEq, Repr

/-- Shared onion lookup state for a watched contact or a public group search. -/
structure Lookup (β σ : Type) [WireBytes β] where
  /-- Key searched in the DHT (contact identity key, or the chat ID of a group). -/
  target : PublicKey β .identity
  /-- Ephemeral key pair used only to encrypt lookup requests. -/
  search : SecretKey σ .identity
  /-- When we made this key. -/
  searchSince : Time
  /-- The number of our first hop for all requests. See `FirstHops`. -/
  hop : Nat
  /-- When this lookup started or was last reset for a prompt search. -/
  startedAt : Time
  nodes : BoundedArray maxContactNodes (ClientNode β) := .empty
  lastPopulated : Option Time := none
  lastPinged : Option Time := none
  /-- Time of the most recent failed send attempt, if still backing off. -/
  lastFail : Option Time := none
  /-- Completed lookup rounds used for exponential backoff. -/
  runCount : Nat := 0
  /-- We ask a node again at least this often. -/
  longest : Duration := .seconds 3600
  pings : Nat := 0
  /-- When it's our turn, if other contacts are first. See `requestSpacing`. -/
  turn : Option Time := none
  recent : Recent β := {}

/-- State for one watched contact identity key. -/
structure Contact (β σ : Type) [WireBytes β] where
  lookup : Lookup β σ
  nodeId : Option (PublicKey β .node) := none
  online : Bool := false
  lastNoReplay : UInt64 := 0
  lastSentNoReplay : UInt64 := 0
  lastNodeIdOnion : Option Time := none
  lastNodeIdOnionFail : Option Time := none
  lastNodeIdDht : Option Time := none
  /-- Number of packets with our node ID since we were offline, over circuits and over the DHT. -/
  nodeIdTries : Nat := 0
  nodeIdDhtTries : Nat := 0
  /-- Time and backoff exponent (0..4) of the most recent failed DHT send. -/
  nodeIdDhtFail : Option (Time × Nat) := none
  /-- Last `dataReady` state reported upward (or returned by `watch`). -/
  dataReady : Bool := false

/-- State for one public group member search. -/
structure GroupSearch (β σ : Type) [WireBytes β] where
  lookup : Lookup β σ
  /-- Encoded `PublicAnnounce`, or empty when searching without announcing. -/
  groupData : β := WireBytes.empty

/-- Layer-wide timer kinds, ordered so earlier kinds precede any kind they arm. -/
inductive SoloKind where
  | selfExpiry
  | announce
  | announced
  deriving DecidableEq, Repr

/-- Per-contact timer kinds, ordered so expiry and lookup precede node ID sends. -/
inductive ContactKind where
  | expiry
  | lookup
  | nodeIdOnion
  | nodeIdDht
  deriving DecidableEq, Repr

/-- Per-group timer kinds. -/
inductive GroupKind where
  | expiry
  | lookup
  deriving DecidableEq, Repr

/-! ### Time and window helpers -/

@[inline] def elapsed (now : Time) (t : Option Time) (d : Duration) : Bool :=
  t.all (d ≤ now.since ·)

@[inline] private def maxWith (t : Time) : Option Time → Time
  | some f => Time.max t f
  | none => t

@[inline] private def clampFloor (w : Interval) : Option Time → Interval
  | none => w
  | some f => Interval.within (Time.max w.earliest f) (Time.max w.latest f)

/-- Slack allowed for periods of at least 15 seconds. -/
@[inline] private def periodicSlack (d : Duration) : Duration :=
  if d ≥ .seconds 15 then min (.seconds 10) (d / 10) else .zero

/-- Interval starting after `base` for a period `d` (with slack when
`d >= 15 s`), guaranteed to have `earliest > base`. -/
private def periodicInterval (base : Time) (d : Duration) : Interval :=
  let step := d.positive
  Interval.periodic base step (periodicSlack step)

@[inline] private def retryAfter (cfg : Config) (lastFail : Option Time) : Option Time :=
  lastFail.map fun t => t + cfg.announceNew.positive

@[inline] def keepActiveFail (cfg : Config) (now : Time)
    (lastFail : Option Time) : Option Time :=
  lastFail.filter fun t => now < t + cfg.announceNew.positive

/-! ### Member predicates and pure deadlines -/

section MemberDeadlines

variable {β σ : Type} [WireBytes β]

def nodeTimedOut (cfg : Config) (now : Time) (n : ClientNode β) : Bool :=
  n.pings ≥ cfg.nodeMaxPings && elapsed now n.lastPinged cfg.nodeTimeout

/-- Drop nodes that didn't answer. -/
def liveNodes {cap : Nat} (cfg : Config) (now : Time) (nodes : BoundedArray cap (ClientNode β)) :
    BoundedArray cap (ClientNode β) :=
  nodes.filter (!nodeTimedOut cfg now ·)

/-- When the first node times out. -/
def nodesExpiry (cfg : Config) (nodes : Array (ClientNode β)) : Option Interval :=
  let t? := nodes.foldl (init := none) fun acc n =>
    if n.pings ≥ cfg.nodeMaxPings then
      match n.lastPinged with
      | some lp => Time.earliest acc (some (lp + cfg.nodeTimeout))
      | none => acc
    else acc
  t?.map Interval.at

private def nodesHaveQuorum (nodes : Array (ClientNode β)) : Bool :=
  !nodes.isEmpty && (nodes.filter (·.stored != .no)).size ≥ (nodes.size - 1) / 4 + 1

/-- Nodes forget a group announcement after a minute. We ask half of our nodes in this interval. -/
def groupLookupInterval : Duration := .seconds 25

def lookupInterval (cfg : Config) (lk : Lookup β σ) : Duration :=
  if lk.runCount ≤ 5 then cfg.announceNew
  else .min lk.longest (.seconds (2 ^ min 12 (lk.runCount - 2)))

/-- Time between two requests for the same contact or group. -/
def lookupSpacing (cfg : Config) (lk : Lookup β σ) : Duration :=
  (lookupInterval cfg lk).positive / (maxContactNodes / 2)

/-- Clear exponential backoff and failure state on a lookup. -/
def resetLookupBackoff (lk : Lookup β σ) : Lookup β σ :=
  { lk with runCount := 0, pings := 0, lastFail := none }

/-- Search for a contact as if we just came online. -/
def Contact.searchSoon (f : Contact β σ) : Contact β σ :=
  { f with lookup := resetLookupBackoff f.lookup, nodeIdTries := 0, nodeIdDhtTries := 0 }

private def contactLookupActive (gates : Gates) (f : Contact β σ) : Bool :=
  !f.online && gates.searching

/-- Check that we can send our node ID over circuits. Timed-out nodes are pruned by
`.expiry` before this fires. -/
private def canSendNodeIdOnion (gates : Gates) (f : Contact β σ) : Bool :=
  contactLookupActive gates f && gates.canBuild && nodesHaveQuorum f.lookup.nodes.items

private def canSendNodeIdDht (gates : Gates) (f : Contact β σ) : Bool :=
  contactLookupActive gates f && gates.dhtConnected && f.nodeId.isSome

def lookupNodeDue (cfg : Config) (lk : Lookup β σ) (n : ClientNode β) : Option Interval :=
  if n.pings ≥ cfg.nodeMaxPings then none
  else
    let period := (lookupInterval cfg lk).positive
    let nodeAt : Option Time := Time.latest n.pingAfter (n.lastPinged.map fun t => t + period)
    let spaceAt : Option Time := lk.lastPinged.map fun t => t + lookupSpacing cfg lk
    let floor := Time.latest (Time.latest spaceAt n.pingAfter) (retryAfter cfg lk.lastFail)
    let latest := maxWith ((Time.latest nodeAt spaceAt).getD lk.startedAt) floor
    let slack := if n.lastPinged.isSome then periodicSlack period else .zero
    let notBefore :=
      match n.lastPinged with
      | some lp => Time.latest floor (some (lp + (period - slack).positive))
      | none => floor
    some (Interval.before latest slack notBefore)

def lookupPopulateDue (cfg : Config) (lk : Lookup β σ) : Option Interval :=
  let count := lk.nodes.size
  if lk.nodes.isFull then none
  else
    let period := lookupInterval cfg lk
    let delay :=
      if count ≤ maxContactNodes / 2 then min period cfg.populateInterval
      else cfg.populateInterval
    match lk.lastPopulated with
    | none => some (Interval.at lk.startedAt)
    | some t => some (periodicInterval t delay)

private def lookupDue (cfg : Config) (active : Bool) (lk : Lookup β σ) : Option Interval :=
  if !active then none
  else
    let fromNodes := lk.nodes.foldl (init := none) fun acc n =>
      Interval.mergeOption acc (lookupNodeDue cfg lk n)
    (Interval.mergeOption fromNodes (lookupPopulateDue cfg lk)).map (clampFloor · lk.turn)

/-- Get the delay until we send our node ID again. This is 3, 6, 12 seconds and so on, up to
`longest`. The first packets get lost if the contact just got a new address. -/
def nodeIdInterval (cfg : Config) (tries : Nat) (longest : Duration) : Duration :=
  (min longest (cfg.announceNew * 2 ^ (tries - 1))).positive

/-- Get the time when we send our node ID to all nodes that know the contact. -/
def nextNodeIdOnion (cfg : Config) (f : Contact β σ) : Time :=
  f.lastNodeIdOnion.elim f.lookup.startedAt
    (· + nodeIdInterval cfg f.nodeIdTries cfg.nodeIdOnionInterval)

private def nodeIdOnionDue (cfg : Config) (gates : Gates) (f : Contact β σ) : Option Interval :=
  if !canSendNodeIdOnion gates f then none
  else
    -- Don't wait with nodes that we found later.
    let isNew (n : ClientNode β) := n.dataKey.isSome && !n.hasNodeId
    let due := if f.lookup.nodes.any isNew then f.lookup.startedAt else nextNodeIdOnion cfg f
    some (clampFloor (Interval.at due) (retryAfter cfg f.lastNodeIdOnionFail))

private def nodeIdDhtDue (cfg : Config) (gates : Gates) (f : Contact β σ) : Option Interval :=
  if !canSendNodeIdDht gates f then none
  else
    let base :=
      match f.lastNodeIdDht with
      | none => Interval.at f.lookup.startedAt
      | some t => Interval.at (t + nodeIdInterval cfg f.nodeIdDhtTries cfg.nodeIdDhtInterval)
    let retry := f.nodeIdDhtFail.map fun (t, exp) =>
      -- It fails until the DHT has found the contact, which takes less than a second.
      let backoff := min cfg.nodeIdDhtInterval (Duration.seconds 1 * (2 ^ min 4 exp))
      t + backoff.positive
    some (clampFloor base retry)

def contactDeadlines (cfg : Config) (gates : Gates) : Deadlines (Contact β σ) ContactKind where
  kinds := [.expiry, .lookup, .nodeIdOnion, .nodeIdDht]
  due
    | .expiry, f => nodesExpiry cfg f.lookup.nodes.items
    | .lookup, f => lookupDue cfg (contactLookupActive gates f) f.lookup
    | .nodeIdOnion, f => nodeIdOnionDue cfg gates f
    | .nodeIdDht, f => nodeIdDhtDue cfg gates f

def groupDeadlines (cfg : Config) (gates : Gates) : Deadlines (GroupSearch β σ) GroupKind where
  kinds := [.expiry, .lookup]
  due
    | .expiry, g => nodesExpiry cfg g.lookup.nodes.items
    | .lookup, g => lookupDue cfg gates.searching g.lookup

end MemberDeadlines

/-- Inner `Rendezvous` state indexed by the fixed `Config` and current `Gates`. -/
structure Core (β σ : Type) [WireBytes β] (cfg : Config) (gates : Gates) where
  nodeHandle : BoxHandle .node
  nodePub : PublicKey β .node
  idHandle : BoxHandle .identity
  idPub : PublicKey β .identity
  /-- Temporary key pair used to decrypt incoming `0x86` onion data. -/
  dataSecret : SecretKey σ .data
  dataPub : PublicKey β .data
  started : Time
  reach : Overlay.DhtReach := {}
  relays : Array (NodeInfo β) := #[]
  onionRelays : Array (NodeInfo β) := #[]
  contacts : TimerQueue (PublicKey β .identity) (Contact β σ) (contactDeadlines cfg gates) := .empty
  groups : TimerQueue (SignPublicKey β .group) (GroupSearch β σ) (groupDeadlines cfg gates) := .empty
  announceNodes : BoundedArray maxAnnounceNodes (ClientNode β) := .empty
  lastAnnounce : Option Time := none
  lastPopulated : Option Time := none
  populateBoost : Bool := false
  /-- Time of the most recent failed or deferred self-announce pass. -/
  lastAnnounceFail : Option Time := none
  selfCircuits : CircuitTable β σ := .empty
  contactCircuits : CircuitTable β σ := .empty
  triedCircuits : TriedCircuits β σ := {}
  search : CircuitSearch := .looking
  firstHops : FirstHops β := .empty
  /-- When we can send the next request for a contact. -/
  nextRequest : Time := ⟨0⟩
  /-- They answered us or the DHT, or a circuit worked with them. -/
  circuitNodes : NodeRing β := {}
  /-- They worked before the last outage. -/
  oldNodes : NodeRing β := {}
  bootstrapNodes : NodeRing β := {}
  pending : Pending maxPending (Sent β σ)
  recent : Recent β := {}
  /-- We were announced since we were last offline. -/
  wasAnnounced : Bool := false
  state : AnnounceState := .down
  /-- Packet counts for onion kinds `0x83..0x88` and DHT-routed `nodeIdDataId`. -/
  counts : PacketCounts := {}

/-- State of the `Rendezvous` layer. -/
structure State (β σ : Type) [WireBytes β] where
  config : Config
  gates : Gates
  core : Core β σ config gates
  /-- Window of `soloDeadlines`. It takes long to compute, and most packets don't concern us. -/
  soloDue : Option Interval := none

/-! ### Layer-wide predicates and pure deadlines -/

section Predicates

variable {β σ : Type} [WireBytes β] {cfg : Config} {gates : Gates}

/-- Check if our circuits start with UDP instead of TCP. -/
def usesUdp (s : Core β σ cfg gates) : Bool :=
  startsWithUdp s.reach s.onionRelays

/-- Get the nodes for circuits. If fewer than three work, the nodes of our relays do as well. Then
we also need some that may be gone. -/
def nodesForCircuits (s : Core β σ cfg gates) : CircuitNodes β :=
  let reachable := reachableNodes s.reach s.onionRelays
  let nodes : CircuitNodes β :=
    { direct := usesUdp s, relays := s.onionRelays
      working := reachable s.circuitNodes.items.items }
  if nodes.working.size ≥ circuitLength then nodes
  else
    let isRelay (n : NodeInfo β) : Bool := (s.relays ++ s.onionRelays).any (·.key == n.key)
    let isNew (n : NodeInfo β) : Bool := !nodes.working.any (·.key == n.key)
    let known := distinctNodes (s.oldNodes.items.items ++ s.bootstrapNodes.items.items)
    let (relays, unknown) := (reachable known |>.filter isNew).partition isRelay
    let working := nodes.working ++ relays
    { nodes with
      working, unknown
      isSmall := working.size + unknown.size < circuitLength && s.search.hasWaited }

def canBuildCircuit (s : Core β σ cfg gates) : Bool :=
  (nodesForCircuits s).canBuild cfg

def gatesOf (s : Core β σ cfg gates) : Gates :=
  let canBuild := canBuildCircuit s
  { canBuild, searching := canBuild && s.search.isFound, dhtConnected := s.reach.connected }

def contactCanSendData (s : Core β σ cfg gates) (now : Time) (f : Contact β σ) : Bool :=
  canBuildCircuit s && nodesHaveQuorum (liveNodes cfg now f.lookup.nodes).items

private def looksConnectedOf (s : Core β σ cfg gates) (live : Array (ClientNode β)) : Bool :=
  let stored := (live.filter (·.stored != .no)).size
  let working := (nodesForCircuits s).working.size
  s.search.isFound
    && working > 0
    && stored != 0
    && live.size / 2 ≤ stored
    && min working maxAnnounceNodes / 2 ≤ live.size

def looksConnected (s : Core β σ cfg gates) (now : Time) : Bool :=
  looksConnectedOf s (liveNodes cfg now s.announceNodes).items

private def selfCircuitSlot (s : Core β σ cfg gates) (number : UInt32) : Option (Circuit β σ) :=
  (s.selfCircuits.get? (number.toNat % maxCircuits)).filter fun p =>
    p.number == number && p.usable cfg (usesUdp s) s.onionRelays

private def isNodeCircuitStable (cfg : Config) (t : Time) (n : ClientNode β) (p : Circuit β σ) : Bool :=
  cfg.timeToStable ≤ t.since n.added
    && !(n.pings > 0 && elapsed t n.lastPinged cfg.nodeTimeout)
    && cfg.timeToStable ≤ t.since p.created
    && !(p.uses > 0 && cfg.circuitTimeout ≤ t.since p.lastUsed)

private def isSelfNodeStableAt (s : Core β σ cfg gates) (t : Time) (n : ClientNode β) : Bool :=
  n.stored != .no && (n.circuit.bind (selfCircuitSlot s)).any fun p =>
    !p.timedOut cfg t && isNodeCircuitStable cfg t n p

def selfNodeDue (s : Core β σ cfg gates) (n : ClientNode β) : Option Interval :=
  if n.pings ≥ cfg.nodeMaxPings then none
  else
    let circuit? := if n.stored != .no then n.circuit.bind (selfCircuitSlot s) else none
    let own : Interval :=
      match n.lastPinged with
      | none => Interval.at s.started
      | some lp =>
        let tNew := lp + cfg.announceNew.positive
        match circuit? with
        | none => Interval.at tNew
        | some p =>
          let circuitGone := Interval.at (Time.max (p.expiresAt cfg) tNew)
          let storedWin := periodicInterval lp cfg.announceStored
          let stableFrom := Time.max (n.added + cfg.timeToStable) (p.created + cfg.timeToStable)
          if stableFrom ≤ storedWin.earliest then
            let tStored := lp + cfg.announceStored.positive
            let base := Interval.merge (periodicInterval lp cfg.announceStable) circuitGone
            let base :=
              if n.pings > 0 then
                Interval.merge base (Interval.at (Time.max (lp + cfg.nodeTimeout.positive) tStored))
              else base
            if p.uses > 0 then
              Interval.merge base (Interval.at (Time.max (p.lastUsed + cfg.circuitTimeout.positive) tStored))
            else base
          else
            Interval.merge storedWin circuitGone
    let keepalive : Interval :=
      match s.lastAnnounce with
      | none => Interval.at s.started
      | some la => periodicInterval la cfg.nodeTimeout
    let floor := Time.latest n.pingAfter (retryAfter cfg s.lastAnnounceFail)
    some (clampFloor (Interval.merge own keepalive) floor)

def selfPopulateDue (s : Core β σ cfg gates) : Option Interval :=
  let nodes := s.announceNodes.items
  if s.announceNodes.isFull then none
  else
    match s.lastPopulated with
    | none => some (Interval.at s.started)
    | some lp =>
      let healthy := looksConnectedOf s nodes
      let delay :=
        if s.populateBoost || !healthy then cfg.announceNew
        else if nodes.size ≤ maxAnnounceNodes / 2 then
          let checkAt := lp + cfg.announceStored.positive
          if nodes.all (isSelfNodeStableAt s checkAt) then cfg.announceStable
          else cfg.announceStored
        else cfg.populateInterval
      some (periodicInterval lp delay)

def announceDue (s : Core β σ cfg gates) : Option Interval :=
  if !canBuildCircuit s then none
  else
    let look := (s.search.nextLook cfg s.started).map Interval.at
    if !s.search.isFound then look
    else
      let fromNodes := s.announceNodes.foldl (init := look) fun acc n =>
        Interval.mergeOption acc (selfNodeDue s n)
      Interval.mergeOption fromNodes (selfPopulateDue s)

def soloDeadlines : Deadlines (State β σ) SoloKind where
  kinds := [.selfExpiry, .announce, .announced]
  due
    | .selfExpiry, s => nodesExpiry s.config s.core.announceNodes.items
    | .announce, s => announceDue s.core
    | .announced, s =>
      match s.core.state with
      | .falling since => some (Interval.at (since + s.config.downDelay))
      | .down | .up => none

end Predicates

end Tox.Rendezvous
