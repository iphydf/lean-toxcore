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

/-- Nodes in the self announce list (as many as in c-toxcore). -/
def maxAnnounceNodes : Nat := 12

/-- Announce nodes stored per contact or group lookup. -/
def maxContactNodes : Nat := 8

/-- Circuits per table. We have one table for self announces and one for lookups. -/
def maxCircuits : Nat := 6

/-- Cached nodes used to build circuits. We keep as many bootstrap nodes. -/
def maxCircuitNodes : Nat := 32

/-- Pending onion announce requests. -/
def maxPending : Nat := 256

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
  /-- Silence without a valid announce response before going offline. -/
  offlineTimeout : Duration := .seconds 75
  /-- We are only offline after we looked disconnected for this long. -/
  downDelay : Duration := .seconds 3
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

namespace NodeRing

variable {β : Type} [WireBytes β]

/-- Add all nodes that we don't have yet. Also returns if there were any. -/
def addAll (r : NodeRing β) (nodes : Array (NodeInfo β)) : NodeRing β × Bool :=
  nodes.foldl (init := (r, false)) fun (r, added) node =>
    if r.items.any (·.key == node.key) then (r, added) else (r.push node, true)

end NodeRing

/-- Select up to `maxSavedCircuitNodes` nodes for savedata. Takes the newest
`circuitNodes` first, then fills remaining slots from `bootstrapNodes` without
duplicating keys. -/
def nodesToSave {β : Type} [WireBytes β] (circuitNodes bootstrapNodes : NodeRing β) :
    BoundedArray maxSavedCircuitNodes (NodeInfo β) :=
  let newest := circuitNodes.newestFirst maxSavedCircuitNodes
  .truncate <| newest ++ bootstrapNodes.items.items.filter fun n => !newest.any (·.key == n.key)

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

end Circuit

/-- True when a fresh circuit can be built from the current reachability and
node endpoints. Falls back to TCP onion relays when no direct first hop is
available. -/
def canBuildCircuitFrom {β : Type} [WireBytes β] (cfg : Config) (direct : Bool)
    (circuitNodes bootstrapNodes : NodeRing β) (onionRelays : Array (NodeInfo β)) : Bool :=
  (direct && circuitNodes.items.any (allowsHop1 cfg))
    || (!onionRelays.isEmpty && (circuitNodes.size ≥ 2 || !bootstrapNodes.isEmpty))

/-- Pick a random node from `endpoint`, avoiding keys in `avoid` when possible.
When all nodes appear in `avoid`, prefer avoiding the first (previous hop). -/
private def pickNode {β σ ε st : Type} [WireBytes β]
    (endpoint : Array (NodeInfo β)) (avoid : List (PublicKey β .node)) :
    Handler β σ (Overlay.netInterface β) ε st (Option (NodeInfo β)) := do
  let fresh := endpoint.filter fun n => !avoid.contains n.key
  let choices :=
    if !fresh.isEmpty then fresh
    else
      match avoid with
      | prev :: _ =>
        let noPrev := endpoint.filter (·.key != prev)
        if noPrev.isEmpty then endpoint else noPrev
      | [] => endpoint
  if choices.isEmpty then return none
  return choices[← Handler.randBelow choices.size]?

/-- Pick or build a circuit in `table` for `number` (or a random slot when `none`).
Never derives a shared key for hop 1, so TCP relay circuits perform no unused key
agreement. -/
def selectCircuit {β σ ε st : Type} [WireBytes β] [Primitives β σ]
    (cfg : Config) (table : CircuitTable β σ) (direct : Bool)
    (circuitNodes bootstrapNodes : NodeRing β) (onionRelays : Array (NodeInfo β))
    (number : Option UInt32) :
    Handler β σ (Overlay.netInterface β) ε st (CircuitTable β σ × Option (Circuit β σ)) := do
  if !canBuildCircuitFrom cfg direct circuitNodes bootstrapNodes onionRelays then
    return (table, none)
  let now ← Handler.now
  let slot ←
    match number with
    | some n => pure (n.toNat % maxCircuits)
    | none => Handler.randBelow maxCircuits
  let existing := (table.get? slot).filter fun p =>
    !p.timedOut cfg now && p.usable cfg direct onionRelays
  let (slot, circuit) ←
    match existing with
    | some p => pure (slot, p)
    | none =>
      let hop1Endpoint := if direct then circuitNodes.items.items.filter (allowsHop1 cfg) else #[]
      let useDirect := !hop1Endpoint.isEmpty
      let endpoint :=
        if useDirect || circuitNodes.size ≥ 2 then circuitNodes.items.items
        else bootstrapNodes.items.items
      let some a ← pickNode (if useDirect then hop1Endpoint else onionRelays) []
        | return (table, none)
      let some b ← pickNode endpoint [a.key] | return (table, none)
      let some c ← pickNode endpoint [b.key, a.key] | return (table, none)
      let reused := table.toArray.find? fun (_, p) =>
        useDirect && !p.timedOut cfg now && now.since p.lastSuccess < cfg.circuitTimeout
          && match p.first with
            | .node info => allowsHop1 cfg info && info.addr == c.addr
            | .relay _ => false
      match reused with
      | some found => pure found
      | none =>
        let secretB ← Handler.randSecret .onion
        let secretC ← Handler.randSecret .onion
        let random ← Handler.randU64
        let some sharedB := secretB.shared b.key | return (table, none)
        let some sharedC := secretC.shared c.key | return (table, none)
        let built : Circuit β σ :=
          { first := if useDirect then .node a else .relay a.key
            b := ⟨b.addr, b.key, sharedB, secretB.publicKey⟩
            c := ⟨c.addr, c.key, sharedC, secretC.publicKey⟩
            number := encodeCircuitNumber random.toUInt32 slot
            created := now
            lastSuccess := now
            lastUsed := now
            uses := cfg.circuitMaxUses / 2 }
        pure (slot, built)
  let updated :=
    { circuit with
      lastUsed := if circuit.uses < cfg.circuitMaxUses then now else circuit.lastUsed
      uses := circuit.uses + 1 }
  return ((table.insert slot updated).1, some updated)

/-- Mark circuit `number` as working after an authenticated response and add its
UDP hop nodes to `circuitNodes`. Returns the updated table, ring, and `some number`
if the circuit was still in its slot. -/
def markCircuitWorked {β σ : Type} [WireBytes β] (now : Time) (table : CircuitTable β σ)
    (circuitNodes : NodeRing β) (number : UInt32) :
    CircuitTable β σ × NodeRing β × Option UInt32 :=
  let slot := number.toNat % maxCircuits
  match (table.get? slot).filter (·.number == number) with
  | none => (table, circuitNodes, none)
  | some p =>
    let first := match p.first with | .node info => #[info] | .relay _ => #[]
    let hops := first ++ #[⟨p.b.addr, p.b.key⟩, ⟨p.c.addr, p.c.key⟩]
    ((table.insert slot { p with lastSuccess := now, uses := 0 }).1, (circuitNodes.addAll hops).1,
      some number)

/-- Wrap `query` for `dest` along `circuit` using a single freshly random nonce and
send it through the overlay. Returns `some encodedQuerySize` only when the
overlay accepts the packet. -/
def sendQueryOnCircuit {β σ ε st : Type} [WireBytes β]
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
