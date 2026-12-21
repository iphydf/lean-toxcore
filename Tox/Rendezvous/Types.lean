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

/-- Disconnection period after which contact and group backoff resets. -/
def reconnectResetDelay : Duration := .seconds 10

/-- Delay before the first periodic query to a newly added self-announce node
when no immediate announce was sent. -/
def newNodeDelay : Duration := .seconds 1

/-- Maximum `runCount` kept for exponential lookup backoff (2^12 >= 3600). -/
def maxRunCount : Nat := 14

/-- Stop increasing the delay between packets with our node ID after this many. -/
def maxNodeIdTries : Nat := 5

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
structure Sent (β : Type) [WireBytes β] where
  list : ListId β
  node : NodeInfo β
  circuit : UInt32
  deriving DecidableEq, Repr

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
  | offline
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
    let spacing := period / (maxContactNodes / 2)
    let nodeAt : Option Time := Time.latest n.pingAfter (n.lastPinged.map fun t => t + period)
    let spaceAt : Option Time := lk.lastPinged.map fun t => t + spacing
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
    Interval.mergeOption fromNodes (lookupPopulateDue cfg lk)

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
  circuitNodes : NodeRing β := {}
  bootstrapNodes : NodeRing β := {}
  pending : Pending maxPending (Sent β)
  recent : Recent β := {}
  lastPacket : Option Time := none
  /-- True when `lastPacket` is within `offlineTimeout` and not yet expired. -/
  circuitsActive : Bool := false
  lastHealthy : Option Time := none
  state : AnnounceState := .down
  /-- Packet counts for onion kinds `0x83..0x88` and DHT-routed `nodeIdDataId`. -/
  counts : PacketCounts := {}

/-- State of the `Rendezvous` layer. -/
structure State (β σ : Type) [WireBytes β] where
  config : Config
  gates : Gates
  core : Core β σ config gates

/-! ### Layer-wide predicates and pure deadlines -/

section Predicates

variable {β σ : Type} [WireBytes β] {cfg : Config} {gates : Gates}

def gatesOfParts (cfg : Config) (reach : Overlay.DhtReach)
    (circuitNodes bootstrapNodes : NodeRing β) (onionRelays : Array (NodeInfo β))
    (circuitsActive : Bool) : Gates :=
  let canBuild := canBuildCircuitFrom cfg reach.connected circuitNodes bootstrapNodes onionRelays
  { canBuild
    searching := canBuild && !circuitNodes.isEmpty && circuitsActive
    dhtConnected := reach.connected }

def canBuildCircuit (s : Core β σ cfg gates) : Bool :=
  canBuildCircuitFrom cfg s.reach.connected s.circuitNodes s.bootstrapNodes s.onionRelays

def gatesOf (s : Core β σ cfg gates) : Gates :=
  gatesOfParts cfg s.reach s.circuitNodes s.bootstrapNodes s.onionRelays s.circuitsActive

def circuitsLive (s : Core β σ cfg gates) (now : Time) : Bool :=
  match s.lastPacket with
  | none => false
  | some t => now.since t < cfg.offlineTimeout

def contactCanSendData (s : Core β σ cfg gates) (now : Time) (f : Contact β σ) : Bool :=
  canBuildCircuit s && nodesHaveQuorum (liveNodes cfg now f.lookup.nodes).items

private def looksConnectedOf (live : Array (ClientNode β))
    (circuitNodeCount : Nat) (active : Bool) : Bool :=
  let stored := (live.filter (·.stored != .no)).size
  active
    && circuitNodeCount > 0
    && !live.isEmpty
    && stored != 0
    && live.size / 2 ≤ stored
    && min circuitNodeCount maxAnnounceNodes / 2 ≤ live.size

def looksConnected (s : Core β σ cfg gates) (now : Time) : Bool :=
  looksConnectedOf (liveNodes cfg now s.announceNodes).items s.circuitNodes.size (circuitsLive s now)

private def selfCircuitSlot (s : Core β σ cfg gates) (number : UInt32) : Option (Circuit β σ) :=
  (s.selfCircuits.get? (number.toNat % maxCircuits)).filter fun p =>
    p.number == number && p.usable cfg s.reach.connected s.onionRelays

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
  if s.announceNodes.isFull || (s.circuitNodes.isEmpty && s.bootstrapNodes.isEmpty) then none
  else
    match s.lastPopulated with
    | none => some (Interval.at s.started)
    | some lp =>
      let healthy := looksConnectedOf nodes s.circuitNodes.size s.circuitsActive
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
    let fromNodes := s.announceNodes.foldl (init := none) fun acc n =>
      Interval.mergeOption acc (selfNodeDue s n)
    Interval.mergeOption fromNodes (selfPopulateDue s)

def soloDeadlines : Deadlines (State β σ) SoloKind where
  kinds := [.selfExpiry, .offline, .announce, .announced]
  due
    | .selfExpiry, s => nodesExpiry s.config s.core.announceNodes.items
    | .offline, s =>
      if s.core.circuitsActive then
        s.core.lastPacket.map fun t => Interval.at (t + s.config.offlineTimeout)
      else none
    | .announce, s => announceDue s.core
    | .announced, s =>
      match s.core.state with
      | .falling since => some (Interval.at (since + s.config.downDelay))
      | .down | .up => none

end Predicates

end Tox.Rendezvous
