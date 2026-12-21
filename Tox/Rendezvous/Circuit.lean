import Tox.Base.BoundedArray
import Tox.Base.Codec
import Tox.Base.Time
import Tox.Base.WireBytes
import Tox.Crypto.Key
import Tox.Crypto.KeyRing
import Tox.Crypto.Primitives
import Tox.Framework.Program
import Tox.Net.Address
import Tox.Overlay.Interface
import Tox.Rendezvous.Interface
import Tox.Rendezvous.Wire
import Tox.Wire.Common
import Tox.Wire.Onion

/-!
Configuration limits, bounded circuit-node rings, recently-pinged ring buffers, and
circuit construction and wrapping for the `Rendezvous` layer.
-/

namespace Tox.Rendezvous

open Crypto Framework Net Wire

/-- Nodes in a circuit. -/
def circuitLength : Nat := 3

/-- Nodes in the self announce list (as many as in c-toxcore). -/
def maxAnnounceNodes : Nat := 12

/-- Announce nodes stored per contact or group lookup. -/
def maxContactNodes : Nat := 8

/-- First hops that we keep. If one stops working, we can use the others. -/
def firstHopCount : Nat := 3

/-- Circuits per table. We have one table for self announces and one for lookups. -/
def maxCircuits : Nat := 6

/-- New circuits that we remember while we look for one that works. On a slow connection, an answer
can take longer than the next requests. -/
def maxTriedCircuits : Nat := 48

/-- Cached nodes used to build circuits. We keep as many bootstrap nodes. -/
def maxCircuitNodes : Nat := 32

/-- Pending onion announce requests. We ask 8 nodes about each contact, often at the same time. -/
def maxPending : Nat := 1024

/-- Recently queried node IDs remembered per lookup list. -/
def maxRecentlyPinged : Nat := 9

/-- Timeouts for the onion client. Defaults match c-toxcore. -/
structure Config where
  /-- Whether direct UDP first hops may use IPv6 addresses. -/
  ipv6 : Bool := true
  responseTimeout : Duration := .seconds 10
  /-- How long a node stays live after `nodeMaxPings` unanswered requests. -/
  nodeTimeout : Duration := .seconds 15
  nodeMaxPings : Nat := 3
  /-- Timeout for an unanswered circuit before its first response. -/
  circuitFirstTimeout : Duration := .seconds 4
  /-- Timeout for an unanswered circuit after its first response. -/
  circuitTimeout : Duration := .seconds 10
  circuitMaxLifetime : Duration := .seconds 1200
  /-- Unanswered uses required before a circuit can time out. -/
  circuitMaxUses : Nat := 4
  /-- Minimum interval between candidate pings to the same node. -/
  minPingTime : Duration := .seconds 10
  /-- Announce interval for unstored nodes and initial lookups. -/
  announceNew : Duration := .seconds 3
  /-- Announce interval for stored nodes that are not yet stable. -/
  announceStored : Duration := .seconds 15
  /-- Announce interval for stable stored nodes. -/
  announceStable : Duration := .seconds 120
  /-- Age after which a node and circuit count as stable. -/
  timeToStable : Duration := .seconds 90
  /-- Interval for refilling a node list that stays below capacity. -/
  populateInterval : Duration := .seconds 600
  /-- Interval for sending the local node ID to a contact over circuits. -/
  nodeIdOnionInterval : Duration := .seconds 30
  /-- Interval for sending the local node ID to a contact over the DHT. -/
  nodeIdDhtInterval : Duration := .seconds 20
  /-- We are only offline after we looked disconnected for this long. -/
  downDelay : Duration := .seconds 60
  deriving DecidableEq, Repr

/-- At most `cap` items. When it's full, a new item replaces the oldest one. -/
structure Ring (cap : Nat) (α : Type) where
  items : BoundedArray cap α := .empty
  next : Nat := 0
  deriving DecidableEq, Repr

namespace Ring

variable {cap : Nat} {α : Type}

@[inline] def size (r : Ring cap α) : Nat := r.items.size
@[inline] def isEmpty (r : Ring cap α) : Bool := r.items.isEmpty

def push (r : Ring cap α) (x : α) : Ring cap α :=
  let items :=
    match r.items.push x with
    | (items, none) => items
    | (_, some _) => r.items.setIfInBounds r.next x
  { items, next := (r.next + 1) % cap }

/-- Return up to `limit` items, newest first. -/
def newestFirst (r : Ring cap α) (limit : Nat) : Array α :=
  (Array.range (min limit r.size)).filterMap fun i =>
    r.items.get? ((r.next + r.size - (1 + i)) % r.size)

end Ring

/-- Unique DHT nodes used to build circuits. -/
abbrev NodeRing (β : Type) [WireBytes β] := Ring maxCircuitNodes (NodeInfo β)

/-- Keep only the first node with each key. -/
def distinctNodes {β : Type} [WireBytes β] (nodes : Array (NodeInfo β)) : Array (NodeInfo β) :=
  nodes.foldl (init := #[]) fun acc n => if acc.any (·.key == n.key) then acc else acc.push n

namespace NodeRing

variable {β : Type} [WireBytes β]

/-- Add all nodes that we don't have yet. Also returns if there were any. -/
def addAll (r : NodeRing β) (nodes : Array (NodeInfo β)) : NodeRing β × Bool :=
  nodes.foldl (init := (r, false)) fun (r, added) node =>
    if r.items.any (·.key == node.key) then (r, added) else (r.push node, true)

end NodeRing

/-- Select up to `maxSavedCircuitNodes` nodes for savedata. Takes the newest
`circuitNodes` and `oldNodes` first, then fills remaining slots from `bootstrapNodes` without
duplicating keys. -/
def nodesToSave {β : Type} [WireBytes β] (circuitNodes oldNodes bootstrapNodes : NodeRing β) :
    BoundedArray maxSavedCircuitNodes (NodeInfo β) :=
  .truncate <| distinctNodes <| circuitNodes.newestFirst maxSavedCircuitNodes
    ++ oldNodes.newestFirst maxSavedCircuitNodes ++ bootstrapNodes.items.items

/-- Recently queried node IDs and when we queried them. -/
abbrev Recent (β : Type) [WireBytes β] := Ring maxRecentlyPinged (PublicKey β .node × Time)

/-- Record a query of `key` at `now`. Returns `none` if the last one was less than
`minPingTime` ago. -/
def Recent.allow {β : Type} [WireBytes β] (r : Recent β) (minPingTime : Duration) (now : Time)
    (key : PublicKey β .node) : Option (Recent β) :=
  if r.items.any fun (k, t) => k == key && now.since t < minPingTime then none
  else some (r.push (key, now))

/-- Encode `slot` into a random `UInt32` without wrapping. -/
def encodeCircuitNumber (random : UInt32) (slot : Nat) : UInt32 :=
  let number := random.toNat / maxCircuits * maxCircuits + slot
  (if number < 2 ^ 32 then number else slot).toUInt32

/-- One ephemeral intermediate or exit hop in a circuit. -/
structure CircuitHop (β σ : Type) [WireBytes β] where
  addr : SocketAddr
  key : PublicKey β .node
  shared : SharedKey σ
  shown : PublicKey β .onion

/-- First hop of a circuit. UDP circuits seal hop 1 through the node ID handle;
TCP relay circuits need no outer onion layer because the relay connection is encrypted. -/
inductive FirstHop (β : Type) [WireBytes β] where
  | node (info : NodeInfo β)
  | relay (key : PublicKey β .node)
  deriving DecidableEq, Repr

/-- A first hop that we keep. Only this node sees our address. If it works together with the node
that gets the packet, they can link our address to us or to the contact that we search for. With new
first hops for every circuit, we would pick a bad one sooner or later. -/
structure KeptHop (β : Type) [WireBytes β] where
  node : NodeInfo β
  isRelay : Bool
  /-- When we sent a request since its last answer, and in which circuit. -/
  unanswered : Array (Time × UInt32) := #[]

/-- By number. All requests for a contact start at the same one, so a bad one can only learn about a
third of our contacts. -/
abbrev FirstHops (β : Type) [WireBytes β] := BoundedMap firstHopCount Nat (KeptHop β)

/-- What a circuit is for. -/
inductive CircuitUse where
  | announce
  /-- With the number of our first hop for this contact or group. -/
  | lookup (hop : Nat)
  deriving DecidableEq, Repr

/-- A three-hop circuit. -/
structure Circuit (β σ : Type) [WireBytes β] where
  first : FirstHop β
  b : CircuitHop β σ
  c : CircuitHop β σ
  /-- Random ID encoding the slot index modulo `maxCircuits`. -/
  number : UInt32
  created : Time
  lastSuccess : Time
  lastUsed : Time
  /-- Number of uses since the last authenticated response. -/
  uses : Nat

/-- Circuits by slot. -/
abbrev CircuitTable (β σ : Type) [WireBytes β] := BoundedMap maxCircuits Nat (Circuit β σ)

/-- Circuits that haven't worked yet. See `maxTriedCircuits`. -/
abbrev TriedCircuits (β σ : Type) [WireBytes β] := Ring maxTriedCircuits (Circuit β σ)

@[inline] private def allowsHop1 {β : Type} [WireBytes β] (cfg : Config) (n : NodeInfo β) : Bool :=
  cfg.ipv6 || n.addr.ip.isV4

namespace Circuit

variable {β σ : Type} [WireBytes β]

def timeoutFor (cfg : Config) (p : Circuit β σ) : Duration :=
  if p.lastSuccess == p.created then cfg.circuitFirstTimeout else cfg.circuitTimeout

def expiresAt (cfg : Config) (p : Circuit β σ) : Time :=
  let life := p.created + cfg.circuitMaxLifetime
  if p.uses ≥ cfg.circuitMaxUses then Time.min (p.lastUsed + p.timeoutFor cfg) life else life

def timedOut (cfg : Config) (now : Time) (p : Circuit β σ) : Bool :=
  (p.uses ≥ cfg.circuitMaxUses && p.timeoutFor cfg ≤ now.since p.lastUsed)
    || cfg.circuitMaxLifetime ≤ now.since p.created

def usable (cfg : Config) (direct : Bool) (onionRelays : Array (NodeInfo β))
    (p : Circuit β σ) : Bool :=
  match p.first with
  | .node info => direct && allowsHop1 cfg info
  | .relay key => onionRelays.any (·.key == key)

def firstKey (p : Circuit β σ) : PublicKey β .node :=
  match p.first with
  | .node info => info.key
  | .relay key => key

end Circuit

/-- The number of the first hop for the circuit in a slot. -/
def hopOf (slot : Nat) : Nat := slot % firstHopCount

namespace KeptHop

variable {β : Type} [WireBytes β]

/-- It had time to answer, but didn't in two different circuits. One silent circuit isn't enough: a
later node in it could make us choose a new first hop until we get a bad one. -/
def isSilent (cfg : Config) (now : Time) (hop : KeptHop β) : Bool :=
  let late := hop.unanswered.filter fun (t, _) => cfg.circuitFirstTimeout ≤ now.since t
  late.size ≥ cfg.circuitMaxUses && late.any fun (_, a) => late.any fun (_, b) => a != b

/-- Remember a request. We need at most `circuitMaxUses` for each circuit. Nobody answers our data
packets, so they don't tell us if the first hop is gone. -/
def expectAnswer (cfg : Config) (now : Time) (number : UInt32) (hop : KeptHop β) : KeptHop β :=
  if (hop.unanswered.filter (·.2 == number)).size ≥ cfg.circuitMaxUses then hop
  else { hop with unanswered := hop.unanswered.push (now, number) }

def startsAt (hop : KeptHop β) (first : FirstHop β) : Bool :=
  match first with
  | .node info => !hop.isRelay && info.key == hop.node.key
  | .relay key => hop.isRelay && key == hop.node.key

end KeptHop

section Reach

variable {β : Type} [WireBytes β]

/-- Check if we can only reach nodes in our own network. Some networks block UDP. Then we need a
relay outside. -/
def isOnlyLan (reach : Overlay.DhtReach) (onionRelays : Array (NodeInfo β)) : Bool :=
  !reach.beyondLan && onionRelays.all (·.addr.ip.isLan)

/-- Check if our circuits start with UDP instead of TCP. -/
def startsWithUdp (reach : Overlay.DhtReach) (onionRelays : Array (NodeInfo β)) : Bool :=
  reach.connected && (reach.beyondLan || isOnlyLan reach onionRelays)

/-- Get the nodes outside of our own network, because these can't reach the others. If we can't
reach anybody outside, get the ones in our own network. -/
def reachableNodes (reach : Overlay.DhtReach) (onionRelays : Array (NodeInfo β))
    (nodes : Array (NodeInfo β)) : Array (NodeInfo β) :=
  nodes.filter (·.addr.ip.isLan == isOnlyLan reach onionRelays)

end Reach

/-- Nodes that we can use for circuits. -/
structure CircuitNodes (β : Type) [WireBytes β] where
  /-- Circuits start with UDP instead of TCP. -/
  direct : Bool := false
  /-- Nodes that work. -/
  working : Array (NodeInfo β) := #[]
  /-- Nodes that may be gone. We only need them if fewer than three others answered. -/
  unknown : Array (NodeInfo β) := #[]
  /-- Circuits can start at these relays. -/
  relays : Array (NodeInfo β) := #[]
  /-- We don't know three nodes, and have waited long enough for others. -/
  isSmall : Bool := false

namespace CircuitNodes

variable {β : Type} [WireBytes β]

/-- Get the nodes that work, and also the others if these aren't enough for a circuit. -/
def all (nodes : CircuitNodes β) : Array (NodeInfo β) :=
  if nodes.working.size ≥ circuitLength then nodes.working else nodes.working ++ nodes.unknown

/-- Get the nodes that we can ask. Our relays know our address, so we only ask them if there is no
other node. -/
def toAsk (nodes : CircuitNodes β) : Array (NodeInfo β) :=
  let others := nodes.all.filter fun n => !nodes.relays.any (·.key == n.key)
  if others.isEmpty then nodes.all else others

/-- Get the nodes where a circuit can start. Also returns if these are relays. -/
def starts (cfg : Config) (nodes : CircuitNodes β) : Array (NodeInfo β) × Bool :=
  let near := if nodes.direct then nodes.working.filter (allowsHop1 cfg) else #[]
  if near.isEmpty then (nodes.relays, true) else (near, false)

def canBuild (cfg : Config) (nodes : CircuitNodes β) : Bool :=
  !(nodes.starts cfg).1.isEmpty && !(nodes.working.isEmpty && nodes.unknown.isEmpty)

/-- Check if a circuit to `dest` can start at `start`. It must not be the same node, because that
one would know our address and what we ask for. In a small network, there may be no other way. -/
def isApart (nodes : CircuitNodes β) (dest start : PublicKey β .node) : Bool :=
  start != dest || nodes.isSmall

/-- Check if all our circuits start at this node. We never ask it then. This happens if we only have
one relay. -/
def isOnlyStart (cfg : Config) (nodes : CircuitNodes β) (key : PublicKey β .node) : Bool :=
  let (starts, _) := nodes.starts cfg
  !starts.isEmpty && starts.all (!nodes.isApart key ·.key)

end CircuitNodes

/-- Keep one node of each host if there are enough hosts. One person can run many nodes on a
host. -/
private def spread {β : Type} [WireBytes β] (nodes : Array (NodeInfo β)) : Array (NodeInfo β) :=
  let hosts := nodes.foldl (init := #[]) fun acc n =>
    if acc.any (·.addr.ip.sameHost n.addr.ip) then acc else acc.push n
  if hosts.size ≥ circuitLength then hosts else nodes

/-- Pick a random node from `endpoint`, avoiding the nodes in `avoid` and their hosts when possible.
When all nodes appear in `avoid`, prefer avoiding the first (previous hop). -/
private def pickNode {β σ ε st : Type} [WireBytes β] [Primitives β σ]
    (endpoint : Array (NodeInfo β)) (avoid : List (NodeInfo β)) :
    Handler β σ (Overlay.netInterface β) ε st (Option (NodeInfo β)) := do
  let fresh := endpoint.filter fun n => avoid.all (·.key != n.key)
  let apart := fresh.filter fun n => avoid.all (!·.addr.ip.sameHost n.addr.ip)
  let choices :=
    if !apart.isEmpty then apart
    else if !fresh.isEmpty then fresh
    else
      match avoid with
      | prev :: _ =>
        let noPrev := endpoint.filter (·.key != prev.key)
        if noPrev.isEmpty then endpoint else noPrev
      | [] => endpoint
  if choices.isEmpty then return none
  return choices[← Handler.randBelow choices.size]?

/-- Get the first hop for the circuits in a slot, unless we need a new one. -/
private def keptHop {β : Type} [WireBytes β] (cfg : Config) (now : Time) (nodes : CircuitNodes β)
    (hops : FirstHops β) (slot : Nat) : Option (KeptHop β) :=
  let (starts, isRelay) := nodes.starts cfg
  -- When we only knew one node, we took it for all circuits.
  let hasOthers := starts.size ≥ if isRelay then firstHopCount else 2 * circuitLength
  let isCopy (hop : KeptHop β) : Bool :=
    hasOthers && (List.range (hopOf slot)).any fun i =>
      (hops.get? i).any (·.node.key == hop.node.key)
  (hops.get? (hopOf slot)).filter fun hop =>
    !hop.isSilent cfg now && hop.isRelay == isRelay && !isCopy hop
      && if isRelay then starts.any (·.key == hop.node.key) else allowsHop1 cfg hop.node

/-- Build a circuit for a slot, with two of the nodes in `through` after the first hop. Never
derives a shared key for hop 1, so TCP relay circuits perform no unused key agreement. Also returns
the first hops, because we may need a new one. -/
private def buildCircuit {β σ ε st : Type} [WireBytes β] [Primitives β σ]
    (cfg : Config) (hops : FirstHops β) (nodes : CircuitNodes β) (through : Array (NodeInfo β))
    (dest : PublicKey β .node) (slot : Nat) :
    Handler β σ (Overlay.netInterface β) ε st (FirstHops β × Option (Circuit β σ)) := do
  let now ← Handler.now
  let (starts, isRelay) := nodes.starts cfg
  let kept := keptHop cfg now nodes hops slot
  let through := spread through
  -- Prefer nodes on other hosts than our first hops, including the one that we replace.
  let some a ← match kept with
      | some hop => pure (some hop.node)
      | none =>
        let starts := if isRelay then starts else spread starts
        pickNode (starts.filter (nodes.isApart dest ·.key)) (hops.toList.map (·.2.node))
    | return (hops, none)
  let some b ← pickNode through [a] | return (hops, none)
  let some c ← pickNode through [b, a] | return (hops, none)
  let secretB ← Handler.randSecret .onion
  let secretC ← Handler.randSecret .onion
  let random ← Handler.randU64
  let some sharedB := secretB.shared b.key | return (hops, none)
  let some sharedC := secretC.shared c.key | return (hops, none)
  let hops := if kept.isSome then hops else (hops.insert (hopOf slot) { node := a, isRelay }).1
  return (hops, some
    { first := if isRelay then .relay a.key else .node a
      b := ⟨b.addr, b.key, sharedB, secretB.publicKey⟩
      c := ⟨c.addr, c.key, sharedC, secretC.publicKey⟩
      number := encodeCircuitNumber random.toUInt32 slot
      created := now
      lastSuccess := now
      lastUsed := now
      uses := cfg.circuitMaxUses / 2 })

/-- Get all slots from this one on. -/
private def slotsFrom (start : Nat) : List Nat :=
  (List.range maxCircuits).map fun i => (start + i) % maxCircuits

/-- Pick or build a circuit in `table` for `number` (or a random slot when `none`). It doesn't start
at `dest`. Also returns the first hops, because we may need a new one. -/
def selectCircuit {β σ ε st : Type} [WireBytes β] [Primitives β σ]
    (cfg : Config) (use : CircuitUse) (hops : FirstHops β) (table : CircuitTable β σ)
    (nodes : CircuitNodes β) (dest : PublicKey β .node) (number : Option UInt32) :
    Handler β σ (Overlay.netInterface β) ε st
      (FirstHops β × CircuitTable β σ × Option (Circuit β σ)) := do
  if !nodes.canBuild cfg then return (hops, table, none)
  let now ← Handler.now
  let start ←
    match number with
    | some n => pure (n.toNat % maxCircuits)
    | none => Handler.randBelow maxCircuits
  let (ours, others) :=
    match use with
    | .announce => (slotsFrom start, [])
    | .lookup hop => (slotsFrom start).partition (hopOf · == hopOf hop)
  let works (p : Circuit β σ) : Bool :=
    !p.timedOut cfg now && p.usable cfg nodes.direct nodes.relays
  let kept := keptHop cfg now nodes hops
  -- Send both requests of an announcement through the same circuit. Otherwise, the node doesn't
  -- store us.
  let same := (table.get? start).filter fun p =>
    some p.number == number && works p && nodes.isApart dest p.firstKey
  let slot? := if same.isSome then some start
    else (ours ++ others).find? fun i => (kept i).all (nodes.isApart dest ·.node.key)
  let some slot := slot? | return (hops, table, none)
  let live := same <|> (table.get? slot).filter fun p =>
    works p && (kept slot).any (·.startsAt p.first)
  let (hops, circuit?) ←
    match live with
    | some p => pure (hops, some p)
    | none => buildCircuit cfg hops nodes nodes.all dest slot
  let some circuit := circuit? | return (hops, table, none)
  let updated :=
    { circuit with
      lastUsed := if circuit.uses < cfg.circuitMaxUses then now else circuit.lastUsed
      uses := circuit.uses + 1 }
  return (hops, (table.insert slot updated).1, some updated)

/-- Build a new circuit through some of these nodes to find out if they work. It doesn't start at
`dest`. -/
def tryCircuit {β σ ε st : Type} [WireBytes β] [Primitives β σ]
    (cfg : Config) (hops : FirstHops β) (tried : TriedCircuits β σ) (nodes : CircuitNodes β)
    (through : Array (NodeInfo β)) (dest : PublicKey β .node) :
    Handler β σ (Overlay.netInterface β) ε st
      (FirstHops β × TriedCircuits β σ × Option (Circuit β σ)) := do
  let now ← Handler.now
  let isApart (slot : Nat) : Bool :=
    (keptHop cfg now nodes hops slot).all (nodes.isApart dest ·.node.key)
  let some slot := (slotsFrom tried.next).find? isApart | return (hops, tried, none)
  let (hops, circuit) ← buildCircuit cfg hops nodes through dest slot
  return (hops, circuit.elim tried tried.push, circuit)

/-- Mark circuit `number` as working after an authenticated response and add its UDP hop nodes to
`circuitNodes`. Returns the updated first hops, table, ring, and `some number` if the circuit is in
its slot now. One that we tried takes the slot unless another one works there. -/
def markCircuitWorked {β σ : Type} [WireBytes β] (cfg : Config) (now : Time) (hops : FirstHops β)
    (table : CircuitTable β σ) (tried : TriedCircuits β σ) (circuitNodes : NodeRing β)
    (number : UInt32) : FirstHops β × CircuitTable β σ × NodeRing β × Option UInt32 :=
  let slot := number.toNat % maxCircuits
  let inSlot := table.get? slot
  match inSlot.toList ++ tried.items.toList |>.find? (·.number == number) with
  | none => (hops, table, circuitNodes, none)
  | some p =>
    let isTaken := inSlot.any fun other =>
      other.number != number && other.lastSuccess != other.created && !other.timedOut cfg now
    let first := match p.first with | .node info => #[info] | .relay _ => #[]
    let nodes := first ++ #[⟨p.b.addr, p.b.key⟩, ⟨p.c.addr, p.c.key⟩]
    let answered (hop : KeptHop β) : KeptHop β :=
      if hop.startsAt p.first then { hop with unanswered := #[] } else hop
    (hops.modify (hopOf slot) answered,
      if isTaken then table else (table.insert slot { p with lastSuccess := now, uses := 0 }).1,
      (circuitNodes.addAll nodes).1, if isTaken then none else some number)

/-- Wrap `query` for `dest` along `circuit` using a single freshly random nonce and
send it through the overlay. Returns `some encodedQuerySize` only when the
overlay accepts the packet. -/
def sendQueryOnCircuit {β σ ε st : Type} [WireBytes β] [Primitives β σ]
    (nodeHandle : BoxHandle .node) (nodePub : PublicKey β .node)
    (circuit : Circuit β σ) (dest : SocketAddr) (query : OnionQuery β) :
    Handler β σ (Overlay.netInterface β) ε st (Option Nat) := do
  let queryBytes : β := Wire.encode query
  let querySize := WireBytes.size queryBytes
  if querySize > maxOnionQuerySize then return none
  let step3 : β := Wire.encode (⟨dest, queryBytes⟩ : Hop β)
  let wrap2 (c3 : β) : β :=
    let innerC : Inner β := ⟨circuit.c.shown, ⟨c3⟩⟩
    Wire.encode (⟨circuit.c.addr, Wire.encode innerC⟩ : Hop β)
  let mkHop1 (c2 : β) : Hop β :=
    let innerB : Inner β := ⟨circuit.b.shown, ⟨c2⟩⟩
    ⟨circuit.b.addr, Wire.encode innerB⟩
  let ok ←
    match circuit.first with
    | .node hop1 =>
      let some (nonce, c1) ←
        Handler.keySealOnion3 nodeHandle hop1.key circuit.b.shared circuit.c.shared
          step3 wrap2 (fun c2 => Wire.encode (mkHop1 c2))
        | return none
      let req : OnionRequest β 0 :=
        ⟨nonce, nodePub.asOnion, ⟨c1⟩, Fixed.zero (returnSize * 0)⟩
      let pkt : β := Wire.encode (OnionPacket.request0 req)
      if WireBytes.size pkt > maxOnionPacket then return none
      Handler.ask (Overlay.NetOp.sendDatagram hop1.addr pkt)
    | .relay relayKey =>
      let (nonce, c2) ← Handler.sealOnion2 circuit.b.shared circuit.c.shared step3 wrap2
      let hop1 := mkHop1 c2
      Handler.ask (Overlay.NetOp.sendOnion relayKey nonce (Wire.encode hop1))
  return if ok then some querySize else none

end Tox.Rendezvous
