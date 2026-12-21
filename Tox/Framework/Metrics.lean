import Std.Data.TreeMap

/-!
Counters and collection sizes recorded by the node and layers.
-/

namespace Tox.Framework

/-- Identifier for each layer in the node, plus the external client. -/
inductive LayerId where
  | io
  | overlay
  | relayServer
  | onionRouter
  | rendezvous
  | session
  | messaging
  | conference
  | group
  | api
  | client
  deriving DecidableEq, Ord, Hashable, Repr

/-- Current size and limit of one collection in a layer. -/
structure Size where
  name : String
  count : Nat
  limit : Option Nat
  bytes : Option Nat := none
  deriving DecidableEq, Repr

/-- Packet and byte totals for one packet type. -/
structure PacketCount where
  packets : Nat := 0
  bytes : Nat := 0
  deriving DecidableEq, Repr

namespace PacketCount

def add (c : PacketCount) (bytes : Nat) : PacketCount :=
  { packets := c.packets + 1, bytes := c.bytes + bytes }

end PacketCount

/-- Packet counts indexed by wire packet type. -/
abbrev PacketCounts := Std.TreeMap UInt8 PacketCount

namespace PacketCounts

def record (counts : PacketCounts) (type : UInt8) (bytes : Nat) : PacketCounts :=
  counts.alter type fun prev => some ((prev.getD {}).add bytes)

end PacketCounts

/-- Number of layers, including the client. -/
def LayerId.count : Nat := 11

private theorem LayerId.ctorIdx_lt (l : LayerId) : l.ctorIdx < LayerId.count := by
  cases l <;> decide

/-- A number for each pair of layers. We count several times per packet, so this is a flat table. -/
structure LayerPairs where
  private counts : Vector Nat (LayerId.count * LayerId.count) := .replicate _ 0

namespace LayerPairs

private def index (a b : LayerId) : Fin (LayerId.count * LayerId.count) :=
  ⟨a.ctorIdx * LayerId.count + b.ctorIdx, by
    have := a.ctorIdx_lt
    have := b.ctorIdx_lt
    simp only [LayerId.count] at *
    omega⟩

def get (p : LayerPairs) (a b : LayerId) : Nat :=
  p.counts[index a b]

def add (p : LayerPairs) (a b : LayerId) (n : Nat) : LayerPairs :=
  let i := index a b
  ⟨p.counts.set i (p.counts[i] + n)⟩

/-- Get all pairs that aren't 0. -/
def toList (p : LayerPairs) : List (LayerId × LayerId × Nat) :=
  (List.range p.counts.size).filterMap fun i =>
    let n := p.counts[i]?.getD 0
    if n == 0 then none else some (.ofNat (i / LayerId.count), .ofNat (i % LayerId.count), n)

end LayerPairs

/-- Runtime counters collected by the node across steps. -/
structure Metrics where
  calls : LayerPairs := {}
  events : LayerPairs := {}
  wakeups : Std.TreeMap LayerId Nat := {}
  datagramsIn : PacketCounts := {}
  datagramsOut : PacketCounts := {}

namespace Metrics

def recordCall (m : Metrics) (caller callee : LayerId) : Metrics :=
  { m with calls := m.calls.add caller callee 1 }

def recordEvent (m : Metrics) (source target : LayerId) (n : Nat := 1) : Metrics :=
  { m with events := m.events.add source target n }

def recordWakeup (m : Metrics) (layer : LayerId) : Metrics :=
  { m with wakeups := m.wakeups.insert layer (m.wakeups[layer]?.getD 0 + 1) }

def recordDatagramIn (m : Metrics) (type : UInt8) (bytes : Nat) : Metrics :=
  { m with datagramsIn := m.datagramsIn.record type bytes }

def recordDatagramOut (m : Metrics) (type : UInt8) (bytes : Nat) : Metrics :=
  { m with datagramsOut := m.datagramsOut.record type bytes }

def callCount (m : Metrics) (caller callee : LayerId) : Nat :=
  m.calls.get caller callee

def eventCount (m : Metrics) (source target : LayerId) : Nat :=
  m.events.get source target

def wakeupCount (m : Metrics) (layer : LayerId) : Nat :=
  m.wakeups[layer]?.getD 0

end Metrics

end Tox.Framework
