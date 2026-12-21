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
  let prev := counts[type]?.getD {}
  counts.insert type (prev.add bytes)

end PacketCounts

/-- Ordering for pairs of layer identifiers. -/
def cmpLayerPair (a b : LayerId × LayerId) : Ordering :=
  (compare a.1 b.1).then (compare a.2 b.2)

/-- Runtime counters collected by the node across steps. -/
structure Metrics where
  calls : Std.TreeMap (LayerId × LayerId) Nat cmpLayerPair := {}
  events : Std.TreeMap (LayerId × LayerId) Nat cmpLayerPair := {}
  wakeups : Std.TreeMap LayerId Nat := {}
  datagramsIn : PacketCounts := {}
  datagramsOut : PacketCounts := {}

namespace Metrics

def recordCall (m : Metrics) (caller callee : LayerId) : Metrics :=
  let key := (caller, callee)
  { m with calls := m.calls.insert key (m.calls[key]?.getD 0 + 1) }

def recordEvent (m : Metrics) (source target : LayerId) (n : Nat := 1) : Metrics :=
  if n == 0 then m
  else
    let key := (source, target)
    { m with events := m.events.insert key (m.events[key]?.getD 0 + n) }

def recordWakeup (m : Metrics) (layer : LayerId) : Metrics :=
  { m with wakeups := m.wakeups.insert layer (m.wakeups[layer]?.getD 0 + 1) }

def recordDatagramIn (m : Metrics) (type : UInt8) (bytes : Nat) : Metrics :=
  { m with datagramsIn := m.datagramsIn.record type bytes }

def recordDatagramOut (m : Metrics) (type : UInt8) (bytes : Nat) : Metrics :=
  { m with datagramsOut := m.datagramsOut.record type bytes }

def callCount (m : Metrics) (caller callee : LayerId) : Nat :=
  m.calls[(caller, callee)]?.getD 0

def eventCount (m : Metrics) (source target : LayerId) : Nat :=
  m.events[(source, target)]?.getD 0

def wakeupCount (m : Metrics) (layer : LayerId) : Nat :=
  m.wakeups[layer]?.getD 0

end Metrics

end Tox.Framework
