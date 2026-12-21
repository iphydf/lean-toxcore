import Std.Data.TreeMap
import Std.Data.TreeSet
import Tox.Framework.Timed
import Tox.Overlay.Interface
import Tox.Session.Session
import Tox.Rendezvous.Interface
import Tox.Wire.Common

/-!
Types, state, secondary indices, and deadline definitions for the `Session` layer.
-/

namespace Tox.Session

open Crypto Framework Net Wire

/-- Combined lower interface used by `Session`. -/
abbrev Below (β : Type) [WireBytes β] : Interface := Overlay.nodeInterface β ⊞ Rendezvous.interface β

/-- Number of TCP relays sent in each `dataShareRelays` packet (peer-enforced). -/
def sharedRelayBatch : Nat := 3

/-- Maximum TCP relays remembered per peer (matches c-toxcore). -/
def maxStoredRelays : Nat := 24

/-- Number of stored relays assigned immediately when adding a peer to the endpoint, and
the cap on `addSharedRelay` calls per peer before a node ID is known. -/
def initialPeerRelays : Nat := 3

/-- Maximum pending Noise initiators with the same IP tried when a direct UDP
`0x1c` response does not match the overlay address guess. -/
def maxNoiseReplyProbes : Nat := 8

/-- Maximum unverified peers allowed to share an outgoing claim on one node ID. -/
def maxDhtClaimants : Nat := 4

/-- Try another relay if a peer doesn't answer this many setup packets. -/
def relayAnswerTries : Nat := 3

/-- Configuration for the `Session` layer. -/
structure Config where
  handshakeMode : HandshakeMode := .preferNoise
  udp : Bool := true
  sendInterval : Duration := .seconds 1
  idleKeepalive : Duration := .seconds 2
  maxTries : Nat := 8
  pingInterval : Duration := .seconds 8
  pingTimeout : Duration := .seconds 32
  relayShareInterval : Duration := .seconds 120
  nodeIdTimeout : Duration := .seconds 122
  deriving DecidableEq, Repr

def Config.toSession (cfg : Config) : SessionConfig where
  sendInterval := cfg.sendInterval
  idleKeepalive := cfg.idleKeepalive
  udp := cfg.udp

/-- Reason periodic relay sharing is paused waiting for an event. -/
inductive RelayWait where
  | none
  | noRelays
  | noWindow
  deriving DecidableEq, Repr

/-- Liveness, relay-sharing, and deferred window-notification state for an
established session. -/
structure LiveState where
  pingSent : Time
  pingReceived : Time
  pingWaitingWindow : Bool := false
  relaysSent : Option Time := none
  relaysWaiting : RelayWait := .none
  /-- Deferred `.window` notification scheduled when `Op.send` unblocks sends. -/
  windowNotifyAt : Option Time := none
  /-- Most recent transport observed on this session. -/
  lastRoute : Transport
  deriving DecidableEq, Repr

/-- A peer DHT node ID paired with the time it was last learned or confirmed. -/
structure KnownNode (β : Type) [WireBytes β] where
  key : PublicKey β .node
  seenAt : Time
  /-- True once confirmed by a verified handshake. -/
  verified : Bool := false
  deriving DecidableEq, Repr

/-- A peer socket address paired with the time it was last observed. -/
structure KnownAddr where
  addr : SocketAddr
  seenAt : Time
  deriving DecidableEq, Repr

/-- Extra per-session state carried only once `Session` is `established`. -/
abbrev LiveSlot {β σ : Type} [WireBytes β] : Session β σ → Type
  | .established _ => LiveState
  | _ => Unit

/-- An active session together with its epoch, peer node ID, and liveness
state when established. -/
structure ActiveSession (β σ : Type) [WireBytes β] where
  epoch : Epoch
  node : PublicKey β .node
  state : Session β σ
  live : LiveSlot state

namespace ActiveSession

variable {β σ : Type} [WireBytes β]

@[inline] def established? : ActiveSession β σ → Option (Established β σ × LiveState)
  | ⟨_, _, .established e, live⟩ => some (e, live)
  | _ => none

@[inline] def withEstablished (a : ActiveSession β σ) (e : Established β σ) (live : LiveState) :
    ActiveSession β σ :=
  ⟨a.epoch, a.node, .established e, live⟩

/-- Replace `state` while keeping `live` for an already established session. -/
def replaceSame (a : ActiveSession β σ) (s' : Session β σ) : ActiveSession β σ :=
  match s', a with
  | .requesting r, _ => ⟨a.epoch, a.node, .requesting r, ()⟩
  | .offered o, _ => ⟨a.epoch, a.node, .offered o, ()⟩
  | .unconfirmed u, _ => ⟨a.epoch, a.node, .unconfirmed u, ()⟩
  | .established e, ⟨epoch, node, .established _, live⟩ => ⟨epoch, node, .established e, live⟩
  | .established _, _ => a

@[inline] def markSetupSent (a : ActiveSession β σ) (now : Time) (accepted : Bool) :
    ActiveSession β σ :=
  a.replaceSame (a.state.markSetupSent now accepted)

end ActiveSession

/-- Discovery, reference-count, and session state for one tracked identity. -/
structure PeerEntry (β σ : Type) [WireBytes β] where
  cfg : Config
  messagingUsed : Bool := false
  conferenceUsers : Nat := 0
  dht : Option (KnownNode β) := none
  addr : Option KnownAddr := none
  route : Option Transport := none
  dataReady : Bool := false
  relays : BoundedArray maxStoredRelays (NodeInfo β) := .empty
  relaysIndex : Nat := 0
  /-- Count of relays forwarded via `NetOp.addSharedRelay` without a node ID. -/
  forwardedRelays : Nat := 0
  session : Option (ActiveSession β σ) := none
  reconnectAt : Option Time := none
  /-- The node ID that we lost while we were cut off. We try it again when we are back. -/
  missedNode : Option (PublicKey β .node) := none

namespace PeerEntry

variable {β σ : Type} [WireBytes β]

@[inline] def nodeId (l : PeerEntry β σ) : Option (PublicKey β .node) :=
  l.dht.map (·.key)

@[inline] def dhtVerified (l : PeerEntry β σ) : Bool :=
  l.dht.any (·.verified)

@[inline] def dhtAddr (l : PeerEntry β σ) : Option SocketAddr :=
  l.addr.map (·.addr)

@[inline] def isUsed (l : PeerEntry β σ) : Bool :=
  l.messagingUsed || l.conferenceUsers > 0

@[inline] def isEstablished (l : PeerEntry β σ) : Bool :=
  l.session.any (·.state.isEstablished)

@[inline] def hasCommittedNoise (l : PeerEntry β σ) : Bool :=
  l.session.any (·.state.hasCommittedNoise)

@[inline] def hasBlockedSend (l : PeerEntry β σ) : Bool :=
  l.session.any (·.state.hasBlockedSend)

@[inline] def hasPending (l : PeerEntry β σ) : Bool :=
  l.session.any (·.state.hasPending)

@[inline] def established? (l : PeerEntry β σ) : Option (Established β σ × LiveState) :=
  l.session.bind ActiveSession.established?

/-- Number of received packets that wait in the session. -/
def undelivered (l : PeerEntry β σ) : Nat :=
  l.established?.elim 0 fun (e, _) => e.delivery.recv.count

/-- Get the active session if it is established. -/
@[inline] def live? (l : PeerEntry β σ) :
    Option (ActiveSession β σ × Established β σ × LiveState) := do
  let a ← l.session
  let (e, live) ← a.established?
  some (a, e, live)

/-- Replace the state of the established session `a`. -/
@[inline] def withLive (l : PeerEntry β σ) (a : ActiveSession β σ) (e : Established β σ)
    (live : LiveState) : PeerEntry β σ :=
  { l with session := some (a.withEstablished e live) }

@[inline] def wantsRelays (l : PeerEntry β σ) : Bool :=
  l.established?.any fun (_, live) => live.relaysWaiting == .noRelays

def sessionInfo? (l : PeerEntry β σ) : Option (SessionInfo β) :=
  match l.session with
  | some ⟨epoch, node, .established e, live⟩ =>
    some ⟨epoch, e.channel.handshake, node, live.lastRoute⟩
  | _ => none

def connection (l : PeerEntry β σ) : Connection β :=
  { session := l.sessionInfo?, dataReady := l.dataReady }

def windowSnapshot (l : PeerEntry β σ) : Nat × Bool :=
  match l.established? with
  | some (e, _) => (e.pacedWindow, e.delivery.unpacedFull)
  | none => (0, true)

end PeerEntry

/-- True when `l` gained paced slots or stopped being full for unpaced sends. -/
@[inline] def windowGrew {β σ : Type} [WireBytes β] (prev : Nat × Bool)
    (l : PeerEntry β σ) : Bool :=
  let (newWindow, newFull) := l.windowSnapshot
  newWindow > prev.1 || (prev.2 && !newFull)

/-- Timer kinds scheduled per `PeerEntry`. `pingTimeout` runs first so an
expired session closes before emitting notifications or sending keep-alives. -/
inductive TimerKind where
  | pingTimeout
  | windowNotify
  | setup
  | leave
  | request
  | report
  | pace
  | ping
  | shareRelays
  | nodeId
  | dhtAddr
  | reconnect
  deriving DecidableEq, Ord, Repr

/-- Deadline of one timer while the session is established. -/
@[inline] private def PeerEntry.liveDue {β σ : Type} [WireBytes β] (l : PeerEntry β σ)
    (e : Established β σ) (live : LiveState) : TimerKind → Option Interval
  | .pingTimeout => some (Interval.at (live.pingReceived + l.cfg.pingTimeout.positive))
  | .windowNotify => live.windowNotifyAt.map Interval.at
  | .leave => e.watch.leave.map fun (t, _) => Interval.at t
  | .request =>
    e.delivery.requestDue l.cfg.sendInterval l.cfg.idleKeepalive l.route l.cfg.udp e.arrivals.rate
  | .report => e.watch.report.map fun (t, _) => Interval.at t
  | .pace => e.paceDue.map Interval.at
  | .ping =>
    if live.pingWaitingWindow then none
    else
      let iv := l.cfg.pingInterval.positive
      let regular := Interval.periodic live.pingSent iv (iv / 4)
      -- A packet on the way has to be answered anyway.
      let unheard := e.watch.unheard.filter fun _ => e.delivery.flight.packets == 0
      let soon := unheard.map fun t => Interval.at (max t live.pingSent + unheardTime)
      some (soon.elim regular regular.merge)
  | .shareRelays =>
    if live.relaysWaiting != .none then none
    else
      live.relaysSent.map fun t =>
        let iv := l.cfg.relayShareInterval.positive
        Interval.periodic t iv (Duration.min (iv / 10) (.seconds 10))
  | .setup | .nodeId | .dhtAddr | .reconnect => none

/-- Deadline of one timer without an established session. -/
private def PeerEntry.idleDue {β σ : Type} [WireBytes β] (l : PeerEntry β σ) :
    TimerKind → Option Interval
  | .setup => l.session.bind fun a => a.state.setupDue l.cfg.toSession
  | .request => l.session.bind fun a => a.state.requestDue l.cfg.toSession
  | .nodeId => l.dht.map fun n => Interval.at (n.seenAt + l.cfg.nodeIdTimeout.positive)
  | .dhtAddr => l.addr.map fun a => Interval.at (a.seenAt + l.cfg.nodeIdTimeout.positive)
  | .reconnect =>
    if l.session.isNone && l.dht.isSome then l.reconnectAt.map Interval.at else none
  | .pingTimeout | .windowNotify | .leave | .report | .pace | .ping | .shareRelays => none

private def timerKinds : List TimerKind :=
  [ .pingTimeout, .windowNotify, .setup, .leave, .request, .report, .pace, .ping
  , .shareRelays, .nodeId, .dhtAddr, .reconnect ]

private def PeerEntry.due {β σ : Type} [WireBytes β] (kind : TimerKind) (l : PeerEntry β σ) :
    Option Interval :=
  match l.established? with
  | some (e, live) => l.liveDue e live kind
  | none => l.idleDue kind

/-- Combined window of all timers. Each packet changes it, so we only look at the session once. -/
private def PeerEntry.window {β σ : Type} [WireBytes β] (l : PeerEntry β σ) : Option Interval :=
  match l.established? with
  | some (e, live) =>
    let w := l.liveDue e live .pingTimeout
    let w := Interval.mergeOption w (l.liveDue e live .windowNotify)
    let w := Interval.mergeOption w (l.liveDue e live .leave)
    let w := Interval.mergeOption w (l.liveDue e live .request)
    let w := Interval.mergeOption w (l.liveDue e live .report)
    let w := Interval.mergeOption w (l.liveDue e live .pace)
    let w := Interval.mergeOption w (l.liveDue e live .ping)
    Interval.mergeOption w (l.liveDue e live .shareRelays)
  | none => Deadlines.combine timerKinds PeerEntry.due l

private theorem PeerEntry.window_eq {β σ : Type} [WireBytes β] :
    PeerEntry.window (β := β) (σ := σ) = Deadlines.combine timerKinds PeerEntry.due := by
  funext l
  unfold PeerEntry.window
  split
  · next e live h =>
    simp [Deadlines.combine, timerKinds, PeerEntry.due, h, PeerEntry.liveDue]
  · rfl

/-- Pure deadline specification for one `PeerEntry`. -/
def peerDeadlines {β σ : Type} [WireBytes β] : Deadlines (PeerEntry β σ) TimerKind where
  kinds := timerKinds
  due := PeerEntry.due
  intervalOf := PeerEntry.window
  intervalOf_eq := PeerEntry.window_eq

/-- Map from a DHT node ID to the peers currently claiming it. A verified
owner is always the sole entry; up to `maxDhtClaimants` unverified peers may
share a key. -/
abbrev DhtIndex (β : Type) [WireBytes β] :=
  Std.TreeMap (PublicKey β .node) (BoundedArray maxDhtClaimants (PublicKey β .identity))

/-- State of the `Session` layer. -/
structure State (β σ : Type) [WireBytes β] where
  cfg : Config
  nodeEndpoint : Overlay.EndpointId .node
  nodeHandle : BoxHandle .node
  nodePub : PublicKey β .node
  idHandle : BoxHandle .identity
  idPub : PublicKey β .identity
  jar : CookieJar σ
  peers : TimerQueue (PublicKey β .identity) (PeerEntry β σ) peerDeadlines := .empty
  byNodeId : DhtIndex β := {}
  waitingDrain : Std.TreeSet (PublicKey β .identity) := {}
  waitingRelays : Std.TreeSet (PublicKey β .identity) := {}
  /-- Number of received packets that wait in all sessions. -/
  undelivered : Nat := 0
  drainNext : Option (PublicKey β .identity) := none
  nextEpoch : Nat := 1
  sharedRelays : Array (NodeInfo β) := #[]
  reach : Overlay.DhtReach := {}
  announced : Bool := false
  selfConn : Option Transport := none
  /-- Time when we last sent sound or video to anybody. -/
  lastUnreliable : Option Time := none
  /-- When we last sent files. We only need the last two peers. -/
  lastFiles : List (PublicKey β .identity × Time) := []
  counts : PacketCounts := {}

def computeSelfConnection (announced : Bool) (reach : Overlay.DhtReach) : Option Transport :=
  if !announced then none
  else if reach.beyondLan then some .udp
  else some .tcp

namespace State

variable {β σ : Type} [WireBytes β]

private def setFlag (set : Std.TreeSet (PublicKey β .identity))
    (key : PublicKey β .identity) (present : Bool) : Std.TreeSet (PublicKey β .identity) :=
  if present then set.insert key else set.erase key

/-- Check if we can't reach anybody, because we have no node and no relay. -/
def isCutOff (s : State β σ) : Bool :=
  !s.reach.connected && s.sharedRelays.isEmpty

/-- How far ahead we keep the packets of a peer now. If one leaves out a packet and sends many later
ones, or if the client is slow, we have to keep them. All peers share the room that is left, but a
peer alone can fill its whole window. -/
def roomLeft (s : State β σ) : Nat :=
  max minRoom (min windowCapacity (maxUndelivered - s.undelivered))

/-- Get the current load without files to the given peer. Files leave room for a call with
anybody. -/
def load (s : State β σ) (key : PublicKey β .identity) (now : Time) : Load :=
  let isRecent (t : Time) : Bool := now < t + Duration.seconds 1
  if s.lastUnreliable.any isRecent then .call
  else if s.lastFiles.any fun (other, t) => other != key && isRecent t then .severalFiles
  else .normal

def eraseDhtOwner (m : DhtIndex β) (dht? : Option (PublicKey β .node))
    (owner : PublicKey β .identity) : DhtIndex β :=
  match dht? with
  | none => m
  | some dht =>
    match m[dht]? with
    | none => m
    | some owners =>
      let next := owners.erase owner
      if next.isEmpty then m.erase dht else m.insert dht next

private def insertDhtOwner (m : DhtIndex β) (dht : PublicKey β .node)
    (owner : PublicKey β .identity) : DhtIndex β :=
  let owners := m[dht]?.getD .empty
  if owners.contains owner then m
  else
    let (next, _) := owners.push owner
    m.insert dht next

@[inline] def dhtOwners (s : State β σ) (node : PublicKey β .node) :
    Array (PublicKey β .identity) :=
  (s.byNodeId[node]?.map (·.items)).getD #[]

/-- Return the verified owner of `node`, or the first unverified claimant. -/
def dhtOwner? (s : State β σ) (node : PublicKey β .node) : Option (PublicKey β .identity) :=
  let owners := s.dhtOwners node
  (owners.find? fun k => (s.peers.get? k).any (·.dhtVerified)) <|> owners[0]?

@[inline] def otherDhtOwners (s : State β σ) (node : PublicKey β .node)
    (key : PublicKey β .identity) : Array (PublicKey β .identity) :=
  (s.dhtOwners node).filter (· != key)

@[inline] def isSoleDhtOwner (s : State β σ) (node : PublicKey β .node)
    (key : PublicKey β .identity) : Bool :=
  s.dhtOwners node == #[key]

/-- True when `key` may take an unverified claim on `node`. Rejects our own node
key, keys with a verified owner other than `key`, and full claimant lists. -/
def canClaimDht (s : State β σ) (node : PublicKey β .node)
    (key : PublicKey β .identity) : Bool :=
  if node == s.nodePub then false
  else
    let owners := s.dhtOwners node
    if owners.contains key then true
    else
      let verifiedOther := owners.any fun other => (s.peers.get? other).any (·.dhtVerified)
      !verifiedOther && owners.size < maxDhtClaimants

/-- Store an updated `PeerEntry` and keep all secondary indices consistent.
Callers displacing existing owners must detach them first. -/
def putPeer (s : State β σ) (key : PublicKey β .identity) (l : PeerEntry β σ) : State β σ :=
  let old := s.peers.get? key
  let oldDht := old.bind (·.nodeId)
  let byNodeId :=
    if oldDht == l.nodeId then s.byNodeId
    else
      let m := eraseDhtOwner s.byNodeId oldDht key
      match l.nodeId with
      | some dht => insertDhtOwner m dht key
      | none => m
  { s with
    peers := s.peers.insert key l
    byNodeId
    waitingDrain := setFlag s.waitingDrain key l.hasPending
    waitingRelays := setFlag s.waitingRelays key l.wantsRelays
    undelivered := s.undelivered + l.undelivered - old.elim 0 (·.undelivered) }

/-- Remove `key` and clear its entries from all secondary indices. -/
def erasePeer (s : State β σ) (key : PublicKey β .identity) : State β σ :=
  let old := s.peers.get? key
  let oldDht := old.bind (·.nodeId)
  { s with
    peers := s.peers.erase key
    byNodeId := eraseDhtOwner s.byNodeId oldDht key
    waitingDrain := s.waitingDrain.erase key
    waitingRelays := s.waitingRelays.erase key
    undelivered := s.undelivered - old.elim 0 (·.undelivered) }

private def activeOn? (s : State β σ) (dht : PublicKey β .node) (key : PublicKey β .identity) :
    Option (PublicKey β .identity × PeerEntry β σ × ActiveSession β σ) := do
  let l ← s.peers.get? key
  let a ← l.session
  guard (a.node == dht)
  some (key, l, a)

/-- All active sessions currently claiming the guessed node ID. -/
def sessionsByGuess (s : State β σ) (guess : Option (PublicKey β .node)) :
    Array (PublicKey β .identity × PeerEntry β σ × ActiveSession β σ) :=
  match guess with
  | none => #[]
  | some dht => (s.dhtOwners dht).filterMap (s.activeOn? dht)

/-- Primary active session for the guessed node ID, preferring a verified owner. -/
def sessionByGuess? (s : State β σ) (guess : Option (PublicKey β .node)) :
    Option (PublicKey β .identity × PeerEntry β σ × ActiveSession β σ) := do
  let dht ← guess
  let key ← s.dhtOwner? dht
  s.activeOn? dht key

/-- Up to `maxNoiseReplyProbes` pending Noise initiators with cached IP `ip`,
excluding keys in `skip`. -/
def noiseReplyCandidates (s : State β σ) (ip : Ip)
    (skip : Array (PublicKey β .identity)) :
    Array (PublicKey β .identity × ActiveSession β σ) :=
  s.peers.foldl (init := #[]) fun acc key l =>
    if acc.size ≥ maxNoiseReplyProbes || skip.contains key then acc
    else if !l.dhtAddr.any (·.ip == ip) then acc
    else
      match l.session with
      | some a =>
        if a.state matches .offered (.noise _) then acc.push (key, a) else acc
      | none => acc

end State

end Tox.Session
