import Tox.Crypto.KeyRing
import Tox.Framework.Interface
import Tox.Wire.Common
import Tox.Wire.Packet

/-!
Interface of the `Overlay` layer: DHT discovery, TCP relay endpoints, route selection,
and raw datagram dispatch by packet type.
-/

namespace Tox.Overlay

open Crypto Framework Net Wire

/-- Kind of endpoint managed by the overlay. -/
inductive EndpointRole where
  | node
  | member
  deriving DecidableEq, Ord, Hashable, Repr

def EndpointRole.toBoxRole : EndpointRole → BoxRole
  | .node => .node
  | .member => .member

abbrev EndpointRole.toKeyRole (r : EndpointRole) : KeyRole :=
  r.toBoxRole.toKeyRole

/-- Identifier for one overlay endpoint, tagged with its key role. -/
structure EndpointId (role : EndpointRole) where
  id : Nat
  deriving DecidableEq, Ord, Hashable, Repr

/-- Routing parameters configured for one endpoint. -/
structure EndpointParams where
  /-- How long a direct address stays active after an authenticated packet. -/
  directTimeout : Duration
  /-- Minimum interval between direct UDP probes while relayed. -/
  probeInterval : Duration
  /-- Maximum data packet size eligible to probe UDP (`none` allows any size). -/
  probeMaxSize : Option Nat
  /-- Alternate setup packets between direct UDP and relay on successive attempts. -/
  alternateSetup : Bool
  /-- Track separate IPv4 and IPv6 addresses (true for the node endpoint). -/
  dualStack : Bool
  /-- Ask for a knock instead of probing with data. Without a relay, we do both. -/
  knocks : Bool
  /-- Change to another relay when the peer does. Otherwise, the layer above tells us with
  `useRelay`. Then we stay connected to one relay for each peer in case the direct route stops
  working. -/
  choosesRelay : Bool
  deriving DecidableEq, Repr

/-- Default routing parameters for the node endpoint used by `Session`. -/
def nodeEndpointParams : EndpointParams where
  directTimeout := .seconds 8
  probeInterval := .seconds 4
  probeMaxSize := some 95
  alternateSetup := false
  dualStack := true
  knocks := false
  choosesRelay := false

/-- Default routing parameters for a group member endpoint used by `Group`. -/
def groupEndpointParams : EndpointParams where
  directTimeout := .seconds 16
  probeInterval := .seconds 1
  probeMaxSize := none
  alternateSetup := true
  dualStack := false
  knocks := true
  choosesRelay := true

/-- Purpose of an outgoing packet, controlling route selection. -/
inductive Purpose where
  | setup
  | data
  deriving DecidableEq, Repr

/-- Routes that accepted an outgoing packet. -/
structure SentRoutes where
  direct : Bool := false
  relay : Bool := false
  relayFull : Bool := false
  /-- Address for a knock. The caller sends it. -/
  knock : Option SocketAddr := none
  deriving DecidableEq, Repr

def SentRoutes.any (s : SentRoutes) : Bool := s.direct || s.relay

/-- Concrete route on which a packet arrived or should be sent. -/
inductive Route (β : Type) [WireBytes β] (role : EndpointRole) where
  | direct (addr : SocketAddr)
  | relay (relay : PublicKey β .node) (peer : PublicKey β role.toKeyRole)
  | oob (relay : PublicKey β .node) (peer : PublicKey β role.toKeyRole) (tied : Bool)
  deriving DecidableEq, Repr

/-- DHT reachability summary. -/
structure DhtReach where
  /-- At least one good close node is known (including LAN). -/
  connected : Bool := false
  /-- At least one good non-LAN close node is known. -/
  beyondLan : Bool := false
  deriving DecidableEq, Repr

/-- Initial snapshot returned when opening a group endpoint. -/
structure EndpointSnapshot (β : Type) [WireBytes β] where
  selfAddr : Option SocketAddr
  endpointRelays : Array (NodeInfo β)
  sharedRelays : Array (NodeInfo β)
  deriving DecidableEq, Repr

/-- Maximum DHT nodes persisted in save section 2 (peer-enforced). -/
def maxSavedNodes : Nat := 2080

/-- Maximum TCP relays persisted in save section 10 (peer-enforced). -/
def maxSavedRelays : Nat := 8

/-- Saved state of the overlay layer. -/
structure Saved (β : Type) [WireBytes β] where
  nodes : BoundedArray maxSavedNodes (NodeInfo β) := .empty
  relays : BoundedArray maxSavedRelays (NodeInfo β) := .empty
  deriving DecidableEq, Repr

/-- Overlay operations on one endpoint, tagged by `EndpointRole`. -/
inductive EndpointOp (β : Type) [WireBytes β] : EndpointRole → Type → Type where
  | openEndpoint (key : BoxHandle .member) (pub : PublicKey β .member) (params : EndpointParams) :
      EndpointOp β .member (EndpointId .member × EndpointSnapshot β)
  | closeEndpoint (endpoint : EndpointId .member) : EndpointOp β .member Unit
  | addPeer {r : EndpointRole} (endpoint : EndpointId r) (peer : PublicKey β r.toKeyRole)
      (addr : Option SocketAddr) : EndpointOp β r (Option Transport)
  | removePeer {r : EndpointRole} (endpoint : EndpointId r) (peer : PublicKey β r.toKeyRole) : EndpointOp β r Unit
  | setPeerAddr {r : EndpointRole} (endpoint : EndpointId r) (peer : PublicKey β r.toKeyRole)
      (addr : SocketAddr) (replace : Bool) : EndpointOp β r (Option Transport)
  | peerAddr {r : EndpointRole} (endpoint : EndpointId r) (peer : PublicKey β r.toKeyRole) :
      EndpointOp β r (Option SocketAddr)
  | addPeerRelay {r : EndpointRole} (endpoint : EndpointId r) (peer : PublicKey β r.toKeyRole)
      (relay : NodeInfo β) : EndpointOp β r Bool
  /-- Connect to a relay even if it sleeps. Peers can then reach us there. -/
  | listenOn (endpoint : EndpointId .member) (relay : NodeInfo β) : EndpointOp β .member Unit
  | send {r : EndpointRole} (endpoint : EndpointId r) (peer : PublicKey β r.toKeyRole)
      (purpose : Purpose) (data : β) : EndpointOp β r SentRoutes
  | sendOn {r : EndpointRole} (endpoint : EndpointId r) (route : Route β r) (data : β) : EndpointOp β r Bool
  | authenticated {r : EndpointRole} (endpoint : EndpointId r) (peer : PublicKey β r.toKeyRole)
      (route : Route β r) : EndpointOp β r (Option Transport)
  /-- Use another relay for a peer that doesn't acknowledge our packets. Returns `false` if there is
  none. -/
  | peerSilent {r : EndpointRole} (endpoint : EndpointId r) (peer : PublicKey β r.toKeyRole) :
      EndpointOp β r Bool
  /-- Get all routes that may reach the peer. `send` uses the first one for data. -/
  | routes {r : EndpointRole} (endpoint : EndpointId r) (peer : PublicKey β r.toKeyRole) :
      EndpointOp β r (Array (Route β r))
  /-- Send data to the peer through this relay until we hear the peer directly. -/
  | useRelay {r : EndpointRole} (endpoint : EndpointId r) (peer : PublicKey β r.toKeyRole)
      (relay : PublicKey β .node) : EndpointOp β r (Option Transport)
  /-- Check the relays of a peer that hasn't answered for this long. Our own network may have
  changed. -/
  | checkRelays {r : EndpointRole} (endpoint : EndpointId r) (peer : PublicKey β r.toKeyRole)
      (patience : Duration) : EndpointOp β r Unit
  | endpointRelays {r : EndpointRole} (endpoint : EndpointId r) : EndpointOp β r (Array (NodeInfo β))

/-- Shared overlay operations that do not act on a specific endpoint. -/
inductive NetOp (β : Type) [WireBytes β] : Type → Type where
  | addSharedRelay (relay : NodeInfo β) : NetOp β Unit
  | sharedRelays : NetOp β (Array (NodeInfo β))
  | selfAddr : NetOp β (Option SocketAddr)
  | dhtReach : NetOp β DhtReach
  | nodeId : NetOp β (PublicKey β .node)
  | closeNodes (max : Nat) : NetOp β (Array (NodeInfo β))
  | randomNodes : NetOp β (Array (NodeInfo β))
  /-- Get the addresses of all nodes in our own network. -/
  | lanAddrs : NetOp β (Array SocketAddr)
  | closest (target : Fixed β 32) (toLan : Bool) : NetOp β (BoundedArray maxSentNodes (NodeInfo β))
  | sendDatagram (to : SocketAddr) (data : β) : NetOp β Bool
  | askNode (node : NodeInfo β) (target : PublicKey β .node) : NetOp β Unit
  | routeDhtRequest (to : PublicKey β .node) (body : RequestBody β) : NetOp β Nat
  | setOnionRelaysWanted (wanted : Bool) : NetOp β (Array (NodeInfo β))
  | sendOnion (relay : PublicKey β .node) (nonce : Nonce β) (hop : β) : NetOp β Bool

/-- Full operation family answered by the `Overlay` layer. -/
abbrev Op (β : Type) [WireBytes β] (α : Type) : Type :=
  NetOp β α ⊕ EndpointOp β .node α ⊕ EndpointOp β .member α

inductive Event (β : Type) [WireBytes β] where
  | datagram (owner : PacketType.Owner) (type : UInt8) (source : SocketAddr)
      (guess : Option (PublicKey β .node)) (data : β)
  | nodeRelayed (route : Route β .node) (data : β)
  | groupRelayed (endpoint : EndpointId .member) (route : Route β .member) (data : β)
  | onionResponse (data : β)
  | dhtRequest (source : SocketAddr) (sender : PublicKey β .node) (body : RequestBody β)
  /-- Forwarded from `Io.Event.bootstrap` even when UDP is disabled. -/
  | bootstrap (node : NodeInfo β)
  | nodePeerRoute (peer : PublicKey β .node) (route : Option Transport) (addr : Option SocketAddr)
  | groupPeerRoute (endpoint : EndpointId .member) (peer : PublicKey β .member) (route : Option Transport)
  | nodePeerWritable (peer : PublicKey β .node)
  | groupPeerWritable (endpoint : EndpointId .member) (peer : PublicKey β .member)
  | selfAddr (addr : Option SocketAddr)
  | sharedRelays (connected : Array (NodeInfo β)) (onion : Array (NodeInfo β))
  | groupRelays (endpoint : EndpointId .member) (connected : Array (NodeInfo β))
  | dhtReach (reach : DhtReach)
  | randomNodes (count : Nat)
  deriving DecidableEq

/-- Overlay interface without endpoint access (for `OnionRouter` and `Rendezvous`). -/
def netInterface (β : Type) [WireBytes β] : Interface := ⟨NetOp β, Event β⟩

/-- Overlay interface granting access only to the node endpoint (for `Session`). -/
def nodeInterface (β : Type) [WireBytes β] : Interface :=
  ⟨fun α => NetOp β α ⊕ EndpointOp β .node α, Event β⟩

/-- Overlay interface granting access only to member endpoints (for `Group`). -/
def memberInterface (β : Type) [WireBytes β] : Interface :=
  ⟨fun α => NetOp β α ⊕ EndpointOp β .member α, Event β⟩

/-- Full overlay interface implemented by `Overlay.layer`. -/
def interface (β : Type) [WireBytes β] : Interface := ⟨Op β, Event β⟩

section InterfaceInstances

variable {β : Type} [WireBytes β]

instance : HasOp (netInterface β) (NetOp β) := ⟨id⟩

instance : HasOp (nodeInterface β) (NetOp β) := ⟨Sum.inl⟩
instance : HasOp (nodeInterface β) (EndpointOp β .node) := ⟨Sum.inr⟩

instance : HasOp (memberInterface β) (NetOp β) := ⟨Sum.inl⟩
instance : HasOp (memberInterface β) (EndpointOp β .member) := ⟨Sum.inr⟩

instance : HasOp (interface β) (Op β) := ⟨id⟩
instance : HasOp (interface β) (NetOp β) := ⟨Sum.inl⟩
instance : HasOp (interface β) (EndpointOp β .node) := ⟨fun op => .inr (.inl op)⟩
instance : HasOp (interface β) (EndpointOp β .member) := ⟨fun op => .inr (.inr op)⟩

@[inline] def liftNet {α : Type} (op : (netInterface β).Op α) : Op β α := .inl op

@[inline] def liftNode {α : Type} : (nodeInterface β).Op α → Op β α
  | .inl op => .inl op
  | .inr op => .inr (.inl op)

@[inline] def liftMember {α : Type} : (memberInterface β).Op α → Op β α
  | .inl op => .inl op
  | .inr op => .inr (.inr op)

end InterfaceInstances

end Tox.Overlay
