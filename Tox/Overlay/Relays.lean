import Tox.Framework.Timed
import Tox.Io.Interface
import Tox.Overlay.Interface
import Tox.Overlay.RelayConnection

/-!
Bounded set of TCP relay connections and peer routes for one endpoint.

Relays are stored in a `BoundedTimerQueue` indexed by `Timed` so wake-ups inspect
only eligible relays. Unused sleeping relays are pruned immediately, and lost
established relays reconnect with exponential backoff bounded at 60 seconds.
-/

namespace Tox.Overlay

open Crypto Framework Net Wire

/-- Maximum number of relays assigned to one peer. -/
def maxPeerRelays : Nat := 6

/-- Target number of online relays per peer before skipping new relays. -/
def wantedPeerRelays : Nat := 3

/-- Number of idle relays kept connected, and target onion relay count. -/
def keptRelays : Nat := 3

/-- Grace period after a connection request before sleeping or pruning a relay. -/
def settleTime : Duration := .seconds 10

/-- We only try `maxPeerRelays` new relays of a peer in this time, see `addPeerRelay`. -/
def newRelaysInterval : Duration := .seconds 1
/-- Time that we listen on our relays. This is longer than two pings in a group. -/
def listenTime : Duration := .seconds 30

/-- Without any relay, we try again after this time if a peer is silent. -/
def hurryDelay : Duration := .seconds 2

/-- We trust a relay this long after a peer sent something there. -/
def freshTime : Duration := .seconds 3

/-- Longest delay between attempts to reach a relay that we need. -/
def neededRelayDelay : Duration := .seconds 8

/-- Exponential reconnect backoff: 1, 2, 4, 8, 16, 32, then 60 seconds. -/
def relayBackoffDelay (step : Nat) : Duration :=
  Duration.seconds (min 60 (1 <<< min step 6))

namespace Relays

/-- A peer can appear on a relay more often than this. We only send our packets again once in this
time. -/
def appearedInterval : Duration := .seconds 1

/-- Relay tracking state for one peer. -/
structure Peer (β : Type) [WireBytes β] where
  relays : BoundedArray maxPeerRelays (PublicKey β .node) := .empty
  /-- True when the peer currently has an active direct UDP path. -/
  asleep : Bool := false
  /-- Time of the last packet from the peer on the relay that we send through. -/
  heardAt : Option Time := none
  /-- Times of our last attempts to connect to new relays that the peer named. -/
  tried : BoundedArray maxPeerRelays Time := .empty
  /-- Time when a relay last connected us to the peer again. -/
  appearedAt : Option Time := none
  deriving DecidableEq, Repr

/-- State of an open outgoing relay stream, either handshaking or connected. -/
structure Active (β σ : Type) [WireBytes β] (r : BoxRole) where
  stream : StreamId
  connection : RelayConnection β σ r
  established : Bool := false
  connectedAt : Option Time := none
  settleAt : Option Time := none
  onion : Bool := false
  attempts : Nat := 0

/-- Connection state of one tracked relay. -/
inductive ConnectionState (β σ : Type) [WireBytes β] (r : BoxRole) where
  | sleeping
  | backoff (retryAt : Time) (attempts : Nat)
  | active (state : Active β σ r)

/-- One tracked relay entry. -/
structure Entry (β σ : Type) [WireBytes β] (r : BoxRole) where
  info : NodeInfo β
  state : ConnectionState β σ r := .sleeping
  /-- True if we were connected to this relay before, maybe in an earlier session. -/
  worked : Bool := false
  /-- Time of the last attempt to connect. -/
  dialledAt : Option Time := none

/-- Timer kinds for one relay entry. -/
inductive EntryKind where
  | connection
  | settle
  | retry
  deriving DecidableEq, Repr

def entryDeadlines (β σ : Type) [WireBytes β] (r : BoxRole) :
    Deadlines (Entry β σ r) EntryKind where
  kinds := [.connection, .settle, .retry]
  due kind e :=
    match kind, e.state with
    | .connection, .active a => a.connection.interval
    | .settle, .active a => if a.established then a.settleAt.map Interval.at else none
    | .retry, .backoff retryAt _ => some (Interval.at retryAt)
    | _, _ => none

/-- Events emitted by `Relays` to its owning endpoint. -/
inductive Event (β : Type) [WireBytes β] (r : BoxRole) where
  | data (relay : PublicKey β .node) (peer : PublicKey β r.toKeyRole) (data : β)
  | oob (relay : PublicKey β .node) (sender : PublicKey β r.toKeyRole) (tied : Bool) (data : β)
  | onion (data : β)
  | reach (peer : PublicKey β r.toKeyRole)
  | writable (peer : PublicKey β r.toKeyRole)
  deriving DecidableEq

/-- Outcome of sending a packet through a peer's relays. -/
structure SendResult where
  sent : Bool := false
  full : Bool := false
  deriving DecidableEq, Repr

end Relays

/-- Bounded collection of TCP relay connections for one endpoint. -/
structure Relays (β σ : Type) [WireBytes β] (r : BoxRole) (cap : Nat) where
  handle : BoxHandle r
  pub : PublicKey β r.toKeyRole
  ipv6 : Bool := true
  allowNonPublic : Bool := false
  /-- See `EndpointParams.choosesRelay`. -/
  choosesRelay : Bool := true
  relays : BoundedTimerQueue cap (PublicKey β .node) (Relays.Entry β σ r)
    (Relays.entryDeadlines β σ r) := .empty
  streams : BoundedMap cap StreamId (PublicKey β .node) := .empty
  peers : Std.TreeMap (PublicKey β r.toKeyRole) (Relays.Peer β) := {}
  /-- Saved relays not yet connected, retained for `relaysToSave`. -/
  savedRelays : BoundedArray maxSavedRelays (NodeInfo β) := .empty
  onionWanted : Bool := false
  /-- No relay goes to sleep before that. -/
  listenUntil : Option Time := none

namespace Relays

/-- Transient execution state sharing the overlay's stream counter and packet counts. -/
structure RunState (β σ : Type) [WireBytes β] (r : BoxRole) (cap : Nat) where
  relays : Relays β σ r cap
  nextStream : UInt64
  counts : PacketCounts := {}
  events : Array (Event β r) := #[]
  /-- Stream ownership changes: `(stream, true)` on open, `(stream, false)` on close. -/
  streamOps : Array (StreamId × Bool) := #[]

abbrev M (β σ : Type) [WireBytes β] (r : BoxRole) (cap : Nat) :=
  Handler β σ (Io.interface β) Empty (RunState β σ r cap)

section Pure

variable {β σ : Type} [WireBytes β] {r : BoxRole} {cap : Nat}

def new (handle : BoxHandle r) (pub : PublicKey β r.toKeyRole) (ipv6 : Bool := true)
    (allowNonPublic : Bool := false) : Relays β σ r cap :=
  { handle, pub, ipv6, allowNonPublic }

@[inline] def addrAllowed (rs : Relays β σ r cap) (addr : SocketAddr) : Bool :=
  rs.ipv6 || addr.ip.isV4

/-- Check if we may connect to a relay that a peer named. A loopback or link-local address only
works for the peer itself. -/
@[inline] def peerAddrAllowed (rs : Relays β σ r cap) (addr : SocketAddr) : Bool :=
  !addr.ip.isNonPublic
    || (rs.allowNonPublic && addr.ip.isLan && !addr.ip.isLoopback && !addr.ip.isLinkLocal)

def size (rs : Relays β σ r cap) : Nat := rs.relays.size
def contains (rs : Relays β σ r cap) (key : PublicKey β .node) : Bool := rs.relays.contains key
def latest (rs : Relays β σ r cap) : Option Time := rs.relays.latest
def earliest (rs : Relays β σ r cap) : Option Time := rs.relays.earliest

def Entry.isConnected (e : Entry β σ r) : Bool :=
  match e.state with
  | .active a => a.established
  | _ => false

def Entry.isConnecting (e : Entry β σ r) : Bool :=
  match e.state with
  | .active a => !a.established
  | _ => false

/-- Check if we try to reach a relay again after it failed. -/
def Entry.isRetrying (e : Entry β σ r) : Bool :=
  match e.state with
  | .active a => !a.established && a.attempts > 0
  | .backoff .. => true
  | .sleeping => false

/-- Check if a relay does more than accept our connection. It must still send something after
`settleTime`. -/
def Entry.isReliable (e : Entry β σ r) : Bool :=
  match e.state with
  | .active a => a.established && a.connectedAt.any fun connected =>
      a.connection.heardAt.any fun heard => settleTime ≤ heard.since connected
  | _ => false

def Entry.isOnion (e : Entry β σ r) : Bool :=
  match e.state with
  | .active a => a.established && a.onion
  | _ => false

def Entry.connection? (e : Entry β σ r) : Option (RelayConnection β σ r) :=
  match e.state with
  | .active a => some a.connection
  | _ => none

/-- All relays with a completed handshake. -/
def connected (rs : Relays β σ r cap) : Array (NodeInfo β) :=
  rs.relays.foldl (fun acc _ e => if e.isConnected then acc.push e.info else acc) #[]

def connectedCount (rs : Relays β σ r cap) : Nat :=
  rs.relays.foldl (fun n _ e => if e.isConnected then n + 1 else n) 0

def connectingCount (rs : Relays β σ r cap) : Nat :=
  rs.relays.foldl (fun n _ e => if e.isConnecting then n + 1 else n) 0

/-- Number of relays that we use, or dial for the first time. Those that we dial again don't count,
because dead relays must not take the place of new ones. -/
def activeCount (rs : Relays β σ r cap) : Nat :=
  rs.relays.foldl (init := 0) fun n _ e =>
    if e.isConnected || e.isConnecting && !e.isRetrying then n + 1 else n

def onionCount (rs : Relays β σ r cap) : Nat :=
  rs.relays.foldl (fun n _ e => if e.isOnion then n + 1 else n) 0

/-- All connected relays currently selected for onion requests. -/
def onionRelays (rs : Relays β σ r cap) : Array (NodeInfo β) :=
  rs.relays.foldl (fun acc _ e => if e.isOnion then acc.push e.info else acc) #[]

/-- Total buffered incoming bytes across all active relay connections. -/
def bufferBytes (rs : Relays β σ r cap) : Nat :=
  rs.relays.foldl (fun n _ e => n + (e.connection?.map (·.bufferBytes) |>.getD 0)) 0

/-- Largest route table size across all active relay connections. -/
def maxPeerConnections (rs : Relays β σ r cap) : Nat :=
  rs.relays.foldl (fun m _ e => max m ((e.connection?.map (·.peerConnections.size)).getD 0)) 0

/-- Largest number of relays assigned to a single peer. -/
def maxPeerRelayCount (rs : Relays β σ r cap) : Nat :=
  rs.peers.foldl (fun m _ p => max m p.relays.size) 0

/-- Relays to persist, bounded at `maxSavedRelays`. Connected relays come first,
followed by sleeping, lost, and saved relays. -/
def relaysToSave (rs : Relays β σ r cap) : BoundedArray maxSavedRelays (NodeInfo β) :=
  let pushUnique (acc : Array (NodeInfo β)) (info : NodeInfo β) : Array (NodeInfo β) :=
    if acc.size ≥ maxSavedRelays || acc.any (·.key == info.key) then acc else acc.push info
  let addMatching (acc : Array (NodeInfo β)) (pred : Entry β σ r → Bool) :=
    rs.relays.foldl (init := acc) fun acc _ e => if pred e then pushUnique acc e.info else acc
  let acc := addMatching #[] Entry.isConnected
  let acc := addMatching acc fun e => e.state matches .sleeping
  let acc := addMatching acc (·.worked)
  BoundedArray.truncate (rs.savedRelays.items.foldl pushUnique acc)

/-- All peers currently assigned to `relay`. -/
def peersOf (rs : Relays β σ r cap) (relay : PublicKey β .node) : Array (PublicKey β r.toKeyRole) :=
  rs.peers.foldl (fun acc k p => if p.relays.contains relay then acc.push k else acc) #[]

/-- Number of relays with an online route to `peer`. -/
def onlineRelays (rs : Relays β σ r cap) (peer : PublicKey β r.toKeyRole) : Nat :=
  match rs.peers[peer]? with
  | none => 0
  | some p => p.relays.foldl (init := 0) fun n relay =>
    if ((rs.relays.get? relay).bind (·.connection?)).any (·.isOnline peer) then n + 1 else n

/-- Get the relay that we send through. This is the first one where `peer` is online. -/
private def relayTo? (rs : Relays β σ r cap) (peer : PublicKey β r.toKeyRole) :
    Option (PublicKey β .node) :=
  (rs.peers[peer]?).bind fun p => p.relays.find? fun relay =>
    ((rs.relays.get? relay).bind (·.connection?)).any (·.isOnline peer)

/-- True when `peer` has at least one relay with an assigned connection ID. -/
def canReach (rs : Relays β σ r cap) (peer : PublicKey β r.toKeyRole) : Bool :=
  match rs.peers[peer]? with
  | none => false
  | some p => p.relays.any fun relay =>
    ((rs.relays.get? relay).bind (·.connection?)).any (·.hasConnectionId peer)

/-- True when we know a relay for `peer`, whether it works or not. -/
def hasRelay (rs : Relays β σ r cap) (peer : PublicKey β r.toKeyRole) : Bool :=
  rs.peers[peer]?.any (!·.relays.isEmpty)

/-- Get the relays where `peer` is online. We send through the first one. -/
def onlineAt (rs : Relays β σ r cap) (peer : PublicKey β r.toKeyRole) :
    Array (PublicKey β .node) :=
  (rs.peers[peer]?).elim #[] fun p => p.relays.items.filter fun relay =>
    ((rs.relays.get? relay).bind (·.connection?)).any (·.isOnline peer)

/-- Get the relay that we keep for a peer that is asleep, in case the direct route stops working.
The peer has to keep the same one, so it's the one with the smallest key. -/
private def spareRelay? (rs : Relays β σ r cap) (peer : PublicKey β r.toKeyRole) :
    Option (PublicKey β .node) :=
  (rs.onlineAt peer).foldl (init := none) fun best relay =>
    if best.all (compare relay · == .lt) then some relay else best

/-- Check if a relay can sleep. All online peers on it have to be asleep and have another spare
relay. -/
private def onlySleepers (rs : Relays β σ r cap) (relay : PublicKey β .node)
    (connection : RelayConnection β σ r) : Bool :=
  let online := connection.onlinePeers
  !online.isEmpty && online.all fun peer =>
    (rs.peers[peer]?).any (·.asleep) && (rs.choosesRelay || rs.spareRelay? peer != some relay)

/-- True when a relay with no assigned peers should still be retried in backoff. -/
private def neededWithoutPeers (rs : Relays β σ r cap) : Bool :=
  (rs.onionWanted && rs.onionCount < keptRelays) || rs.connectedCount < keptRelays

/-- Track a new peer (no-op if already tracked). -/
def addPeer (rs : Relays β σ r cap) (peer : PublicKey β r.toKeyRole) : Relays β σ r cap :=
  if rs.peers.contains peer then rs else { rs with peers := rs.peers.insert peer {} }

end Pure

section Ops

variable {β σ : Type} [WireBytes β] [Primitives β σ] {r : BoxRole} {cap : Nat}

private def emit (e : Event β r) : M β σ r cap Unit :=
  modify fun st => { st with events := st.events.push e }

private def modifyRelays (f : Relays β σ r cap → Relays β σ r cap) : M β σ r cap Unit :=
  modify fun st => { st with relays := f st.relays }

private def closeStream (stream : StreamId) (tellIo : Bool) : M β σ r cap Unit := do
  if tellIo then Handler.askDirect (.close stream)
  modify fun st =>
    { st with
      relays := { st.relays with streams := st.relays.streams.erase stream }
      streamOps := st.streamOps.push (stream, false) }

private def setState (relay : PublicKey β .node) (state : ConnectionState β σ r) : M β σ r cap Unit :=
  modifyRelays fun rs =>
    { rs with relays := rs.relays.modify relay fun e => { e with state } }

private def modifyActive (relay : PublicKey β .node) (f : Active β σ r → Active β σ r) :
    M β σ r cap Unit :=
  modifyRelays fun rs =>
    { rs with relays := rs.relays.modify relay fun e =>
        match e.state with
        | .active a => { e with state := .active (f a) }
        | _ => e }

private def unassignPeer (relay : PublicKey β .node) (peer : PublicKey β r.toKeyRole) :
    M β σ r cap Unit := do
  modifyRelays fun rs =>
    { rs with peers := rs.peers.modify peer fun p => { p with relays := p.relays.erase relay } }
  emit (.reach peer)

/-- Remove a relay entry completely and unassign all peers from it. -/
private def remove (relay : PublicKey β .node) (tellIo : Bool := true) : M β σ r cap Unit := do
  let rs := (← get).relays
  let some entry := rs.relays.get? relay | return
  modifyRelays fun rs => { rs with relays := rs.relays.erase relay }
  if let .active a := entry.state then
    closeStream a.stream tellIo
  for peer in rs.peersOf relay do
    unassignPeer relay peer

/-- Check if a peer needs `relay`. This is the case if we have no route to the peer. We only try
three of its relays at the same time. Dead ones must not take the place of others. -/
private def isNeeded (rs : Relays β σ r cap) (relay : PublicKey β .node) : Bool :=
  (rs.peersOf relay).any fun peer => (rs.peers[peer]?).any fun p =>
    let tried := p.relays.items.filter fun key => key != relay
      && (rs.relays.get? key).any fun e => e.worked && e.isRetrying
    !p.asleep && rs.onlineRelays peer == 0 && tried.size < keptRelays

/-- Check if we should try a relay again after it failed. No relay works during an outage, and we need
a few to get back online. Those that never worked must not take the place of one that did. We don't
need them if we can wake up another one. Keep a slot free for a new relay, unless this is the last
one. -/
private def isLastResort (rs : Relays β σ r cap) (relay : PublicKey β .node) : Bool :=
  let worked := (rs.relays.get? relay).any (·.worked)
  let (others, works) := rs.relays.foldl (init := (0, false)) fun (others, works) key e =>
    (if key != relay && e.isRetrying && (e.worked || !worked) then others + 1 else others,
      works || e.isReliable || !worked && (e.state matches .sleeping))
  !works && (others == 0 || others < keptRelays && rs.relays.size < cap)

/-- Drop unassigned new relays when `keptRelays` others are connected. Until then we try them all,
because some may not work. -/
private def pruneUnassignedConnecting (keep : Option (PublicKey β .node) := none) :
    M β σ r cap Unit := do
  let rs := (← get).relays
  if rs.connectedCount < keptRelays then return
  for (relay, entry) in rs.relays.toArray do
    if let .active a := entry.state then
      if !a.established && a.attempts == 0 && keep != some relay && (rs.peersOf relay).isEmpty then
        remove relay true

/-- Arm `settleAt := some now` on a connected non-onion relay when it has no
active grace period and is now eligible to sleep or be pruned. Only call from
`call` or `handleEvent`, never from `handleTimer`. -/
private def armSettleIfDue (now : Time) (relay : PublicKey β .node) : M β σ r cap Unit := do
  let rs := (← get).relays
  let some entry := rs.relays.get? relay | return
  let .active a := entry.state | return
  if !a.established || a.settleAt.isSome || a.onion then return
  let canSleep := rs.onlySleepers relay a.connection
  let canPrune := a.connection.onlinePeers.isEmpty && rs.connectedCount > keptRelays
  if canSleep || canPrune then
    modifyActive relay fun cur => { cur with settleAt := some now }

/-- Arm `settleAt := some now` on enough settled idle relays to drop back to `keptRelays`. -/
private def armIdlePrune (now : Time) : M β σ r cap Unit := do
  let rs := (← get).relays
  let mut spare := rs.connectedCount - keptRelays
  if spare == 0 then return
  for (relay, entry) in rs.relays.toArray do
    if spare == 0 then break
    if let .active a := entry.state then
      if a.established && !a.onion && a.connection.onlinePeers.isEmpty then
        match a.settleAt with
        | some t => if t ≤ now then spare := spare - 1
        | none =>
          modifyActive relay fun cur => { cur with settleAt := some now }
          spare := spare - 1

/-- Seal the handshake first, then allocate a stream and emit `connect` and `write`. -/
private def dial (relay : PublicKey β .node) (attempts : Nat := 0) : M β σ r cap Bool := do
  let rs := (← get).relays
  let some entry := rs.relays.get? relay | return false
  if !rs.addrAllowed entry.info.addr then
    remove relay false
    return false
  let started ← Handler.liftPure (Handler.sub (RelayConnection.start rs.handle rs.pub entry.info))
  let some (connection0, handshake) := started | do
    remove relay false
    return false
  let mut connection := connection0
  let mut dropped : Array (PublicKey β r.toKeyRole) := #[]
  for peer in rs.peersOf relay do
    let (connection', ok) := connection.queuePendingConnection peer
    connection := connection'
    if !ok then dropped := dropped.push peer
  let st ← get
  let stream : StreamId := ⟨false, st.nextStream⟩
  let (streams, none) := st.relays.streams.insert stream relay | do
    remove relay false
    return false
  let state := ConnectionState.active { stream, connection, attempts }
  let dialledAt := some (← Handler.now)
  let (relays, _) := st.relays.relays.insert relay { entry with state, dialledAt }
  let peers := dropped.foldl (init := st.relays.peers) fun ps peer =>
    ps.modify peer fun p => { p with relays := p.relays.erase relay }
  set { st with
    nextStream := st.nextStream + 1
    relays := { st.relays with relays, streams, peers }
    streamOps := st.streamOps.push (stream, true) }
  Handler.askDirect (.connect stream entry.info.addr)
  Handler.askDirect (.write stream handshake)
  return true

/-- Promote connected relays to onion relays and wake only enough sleeping relays
to cover `keptRelays - onionCount` (accounting for in-flight handshakes). -/
private def replenishOnion : M β σ r cap Unit := do
  if !(← get).relays.onionWanted then return
  for (relay, _) in (← get).relays.relays.toArray do
    let rs := (← get).relays
    if rs.onionCount ≥ keptRelays then break
    if let some e := rs.relays.get? relay then
      if e.isConnected && !e.isOnion then
        modifyActive relay fun a => { a with onion := true }
  let rs := (← get).relays
  let mut budget := keptRelays - (rs.onionCount + rs.connectingCount)
  if budget == 0 then return
  for (relay, _) in rs.relays.toArray do
    if budget == 0 then break
    if let some e := (← get).relays.relays.get? relay then
      if e.state matches .sleeping then
        if ← dial relay 1 then
          budget := budget - 1

/-- Close an active relay and place it in `sleeping` (or drop it if no peer is assigned). -/
private def sleepRelay (relay : PublicKey β .node) : M β σ r cap Unit := do
  let rs := (← get).relays
  let some entry := rs.relays.get? relay | return
  let .active a := entry.state | return
  let tied := rs.peersOf relay
  if tied.isEmpty then
    remove relay true
    return
  closeStream a.stream true
  setState relay .sleeping
  for peer in tied do
    emit (.reach peer)

/-- Handle a lost relay connection. An established relay gets one redial after
backoff (growing up to 60 seconds if it keeps flapping within `settleTime`). A
relay that failed its handshake or redial is removed and unassigned from all peers.
We keep the last few relays, see `isLastResort`, and those that a peer needs. The onion only wants
relays while UDP doesn't work. If no relay works either, we are offline. -/
private def lost (relay : PublicKey β .node) (tellIo : Bool) : M β σ r cap Unit := do
  let now ← Handler.now
  let rs := (← get).relays
  let some entry := rs.relays.get? relay | return
  let .active a := entry.state | return
  closeStream a.stream tellIo
  let tied := rs.peersOf relay
  let needed := entry.worked && rs.isNeeded relay
  if !a.established && (needed || rs.isLastResort relay) then
    let delay := relayBackoffDelay a.attempts
    let delay := if needed || rs.onionWanted then min delay neededRelayDelay else delay
    setState relay (.backoff (now + delay) (a.attempts + 1))
  else if !a.established then
    modifyRelays fun rs => { rs with relays := rs.relays.erase relay }
    for peer in tied do
      unassignPeer relay peer
  else
    -- Temporarily mark sleeping so `connectedCount` and `onionCount` exclude this relay.
    setState relay .sleeping
    let rs' := (← get).relays
    let allAsleep := !tied.isEmpty && tied.all fun p =>
      (rs'.peers[p]?).any (·.asleep) && (rs'.choosesRelay || rs'.onlineRelays p > 0)
    if tied.isEmpty && !rs'.neededWithoutPeers then
      modifyRelays fun rs => { rs with relays := rs.relays.erase relay }
    else if allAsleep && !(rs'.onionWanted && rs'.onionCount < keptRelays) then
      pure ()
    else
      let stable := a.connectedAt.any fun t => settleTime ≤ now.since t
      -- Our own network may have changed. Then the relay still works.
      let delay := if stable then .zero else relayBackoffDelay a.attempts
      setState relay (.backoff (now + delay) (if stable then 1 else a.attempts + 1))
    for peer in tied do
      emit (.reach peer)
  if (← get).relays.onionWanted then
    replenishOnion

/-- Drop an unassigned sleeping, unneeded backoff, or excess connecting relay. If we have no other
relay, we connect to a sleeping one. -/
private def pruneIfUnused (relay : PublicKey β .node) : M β σ r cap Unit := do
  let rs := (← get).relays
  let some entry := rs.relays.get? relay | return
  if !(rs.peersOf relay).isEmpty then return
  match entry.state with
  | .sleeping =>
    if rs.isLastResort relay then
      discard <| dial relay 1
    else
      modifyRelays fun rs => { rs with relays := rs.relays.erase relay }
  | .backoff .. =>
    if !rs.neededWithoutPeers then
      modifyRelays fun rs => { rs with relays := rs.relays.erase relay }
  | .active a =>
    if !a.established && a.attempts == 0 && rs.connectedCount ≥ keptRelays then
      remove relay true

/-- Note that a relay connected us to the peer again. Returns `false` if that just happened, because
a relay can say it as often as it likes. -/
private def noteAppeared (peer : PublicKey β r.toKeyRole) : M β σ r cap Bool := do
  let now ← Handler.now
  let some p := (← get).relays.peers[peer]? | return false
  if p.appearedAt.any (now < · + appearedInterval) then return false
  modifyRelays fun rs =>
    { rs with peers := rs.peers.insert peer { p with appearedAt := some now } }
  return true

private def applyEffects (relay : PublicKey β .node) (stream : StreamId)
    (effects : Array (RelayConnection.Effect β r)) : M β σ r cap Bool := do
  let mut checkSettle := false
  for eff in effects do
    match eff with
    | .write bytes => Handler.askDirect (.write stream bytes)
    | .counted kind bytes =>
      modify fun st => { st with counts := st.counts.record kind bytes }
    | .registered peer => emit (.reach peer)
    | .refused peer =>
      unassignPeer relay peer
      checkSettle := true
    | .online peer up =>
      emit (.reach peer)
      -- Send packets again that got lost on the old route.
      if up && (← get).relays.onlineRelays peer == 1 then
        if ← noteAppeared peer then emit (.writable peer)
      checkSettle := true
    | .data peer data => emit (.data relay peer data)
    | .oob sender data =>
      let tied := ((← get).relays.peers[sender]?).any (·.relays.contains relay)
      emit (.oob relay sender tied data)
    | .onion data => emit (.onion data)
  return checkSettle

/-- Run a `RelayConnection` operation on `relay` and handle stage transitions. -/
private def runConnection (relay : PublicKey β .node) (act : RelayConnection.M β σ r α)
    (allowArmNow : Bool := true) : M β σ r cap (Option α) := do
  let rs := (← get).relays
  let some entry := rs.relays.get? relay | return none
  let .active st := entry.state | return none
  let (a, lrs) ← Handler.liftPure (Handler.runOn { connection := st.connection } act)
  let connection' := lrs.connection
  modifyActive relay fun cur => { cur with connection := connection' }
  let checkSettle ← applyEffects relay st.stream lrs.effects
  if connection'.isClosed then
    lost relay true
    return some a
  if !st.established && connection'.isReady then
    let now ← Handler.now
    let rs' := (← get).relays
    let takeOnion := rs'.onionWanted && rs'.onionCount < keptRelays
    let newSettle := if connection'.peerConnections.isEmpty then none else some (now + settleTime)
    modifyRelays fun rs =>
      { rs with
        savedRelays := rs.savedRelays.filter (·.key != relay)
        relays := rs.relays.modify relay ({ · with worked := true }) }
    modifyActive relay fun cur =>
      { cur with
        connection := connection', established := true, connectedAt := some now
        settleAt := newSettle, onion := takeOnion }
    pruneUnassignedConnecting
    if allowArmNow then
      armIdlePrune now
  else if checkSettle && allowArmNow then
    armSettleIfDue (← Handler.now) relay
  return some a

/-- Track and dial a new relay. `attempts` is 1 for a relay that worked before. -/
private def insertAndDial (info : NodeInfo β) (prune : Bool) (attempts : Nat := 0) :
    M β σ r cap Bool := do
  let info := { info with addr := info.addr.unmap }
  let rs := (← get).relays
  if !rs.addrAllowed info.addr then return false
  if rs.relays.contains info.key then return true
  if prune then pruneUnassignedConnecting
  let rs := (← get).relays
  let (relays, none) := rs.relays.insert info.key { info, worked := attempts > 0 } | return false
  modifyRelays fun rs => { rs with relays }
  let ok ← dial info.key attempts
  if ok && prune then pruneUnassignedConnecting (keep := some info.key)
  return ok

/-- Add and dial an explicit or lent relay. Respects `cap` and `ipv6`. A relay in
backoff is dialled at once, as the client may know that the network is back. -/
def addRelay (info : NodeInfo β) : M β σ r cap Bool := do
  if let some { state := .backoff _ attempts, .. } := (← get).relays.relays.get? info.key then
    return ← dial info.key attempts
  insertAndDial info (prune := true)

/-- Connect to a relay, also if it sleeps. No relay goes to sleep for `listenTime`. -/
def listenOn (info : NodeInfo β) : M β σ r cap Unit := do
  let now ← Handler.now
  modifyRelays ({ · with listenUntil := some (now + listenTime) })
  if ((← get).relays.relays.get? info.key).any (·.state matches .sleeping) then
    discard <| dial info.key 1
  else
    discard <| insertAndDial info (prune := false)

/-- Add a peer-supplied shared relay if we still need relays up to `keptRelays`. -/
def addSharedRelay (info : NodeInfo β) : M β σ r cap Bool := do
  let info := { info with addr := info.addr.unmap }
  let rs := (← get).relays
  if rs.relays.contains info.key then return true
  if !rs.peerAddrAllowed info.addr || !rs.addrAllowed info.addr then return false
  pruneUnassignedConnecting
  let rs := (← get).relays
  if rs.activeCount ≥ keptRelays then return false
  insertAndDial info (prune := false)

/-- Record a saved relay and dial it immediately if allowed and within `cap`. -/
def addSavedRelay (info : NodeInfo β) : M β σ r cap Unit := do
  let info := { info with addr := info.addr.unmap }
  modifyRelays fun rs =>
    if rs.savedRelays.any (·.key == info.key)
        || (rs.relays.get? info.key).any (·.isConnected) then rs
    else { rs with savedRelays := (rs.savedRelays.push info).1 }
  discard <| insertAndDial info (prune := false) (attempts := 1)

/-- Remove a peer, drop its routes, and prune any unused sleeping relays. -/
def removePeer (peer : PublicKey β r.toKeyRole) : M β σ r cap Unit := do
  let some p := (← get).relays.peers[peer]? | return
  modifyRelays fun rs => { rs with peers := rs.peers.erase peer }
  let now ← Handler.now
  for relay in p.relays.items do
    discard <| runConnection relay (RelayConnection.disconnectPeer peer)
    pruneIfUnused relay
    armSettleIfDue now relay

/-- Tie an already-known relay to `peer`. When `peer` is awake and the relay is
sleeping, wakes it even if `peer` is already assigned (matching `c-toxcore`). -/
def assign (peer : PublicKey β r.toKeyRole) (relay : PublicKey β .node) : M β σ r cap Bool := do
  let rs := (← get).relays
  let some p := rs.peers[peer]? | return false
  let some entry := rs.relays.get? relay | return false
  if p.relays.contains relay then
    if !p.asleep && (entry.state matches .sleeping) then
      discard <| dial relay 1
    return false
  let (peerRelays, none) := p.relays.push relay | return false
  match entry.state with
  | .sleeping =>
    if (rs.peersOf relay).size ≥ maxConnectionIds then return false
    modifyRelays fun rs =>
      { rs with peers := rs.peers.insert peer { p with relays := peerRelays } }
    if !p.asleep then
      return ← dial relay 1
    return true
  | .backoff .. =>
    if (rs.peersOf relay).size ≥ maxConnectionIds then return false
    modifyRelays fun rs =>
      { rs with peers := rs.peers.insert peer { p with relays := peerRelays } }
    return true
  | .active a =>
    let ok ← runConnection relay (RelayConnection.connectPeer peer)
    if ok != some true then return false
    modifyRelays fun rs =>
      { rs with peers := rs.peers.modify peer fun cur =>
          if cur.relays.contains relay then cur
          else { cur with relays := (cur.relays.push relay).1 } }
    if a.established then
      let now ← Handler.now
      modifyActive relay fun cur =>
        if cur.established then { cur with settleAt := some (now + settleTime) } else cur
    return true

/-- Add a relay reported for `peer`. Checks the per-peer cap of 6, `cap`, and
public-address policy for new relays before inserting or dialling. A peer can name any number of
relays. We only try 6 new ones in a second. Otherwise, it could make us connect to one address
after the other. If it uses our own relay, we already know the address. -/
def addPeerRelay (peer : PublicKey β r.toKeyRole) (info : NodeInfo β) (isOwn : Bool := false) :
    M β σ r cap Bool := do
  let info := { info with addr := info.addr.unmap }
  let rs := (← get).relays
  let some p := rs.peers[peer]? | return false
  if p.relays.contains info.key then
    return ← assign peer info.key
  if p.relays.size ≥ maxPeerRelays then return false
  if rs.relays.contains info.key then
    return ← assign peer info.key
  if !isOwn && !rs.peerAddrAllowed info.addr then return false
  if rs.onlineRelays peer ≥ wantedPeerRelays then return false
  if !rs.addrAllowed info.addr then return false
  let now ← Handler.now
  let tried := p.tried.filter (now < · + newRelaysInterval)
  if tried.isFull then return false
  pruneUnassignedConnecting
  if (← get).relays.relays.isFull then return false
  if !(← insertAndDial info (prune := false)) then return false
  modifyRelays fun rs =>
    { rs with peers := rs.peers.modify peer ({ · with tried := (tried.push now).1 }) }
  let ok ← assign peer info.key
  if !ok then pruneIfUnused info.key
  pruneUnassignedConnecting
  return ok

/-- Connect to the relays of a peer that sleep. -/
private def wake (p : Peer β) : M β σ r cap Unit := do
  for relay in p.relays.items do
    if ((← get).relays.relays.get? relay).any (·.state matches .sleeping) then
      discard <| dial relay 1

/-- Remember that a packet from `peer` came through `relay`. We change to this relay if our current
one was silent for a while. One side waits longer than the other. Otherwise, both could change at the
same time again and again. -/
def heardFrom (peer : PublicKey β r.toKeyRole) (relay : PublicKey β .node) : M β σ r cap Unit := do
  let now ← Handler.now
  let rs := (← get).relays
  if !rs.choosesRelay then return
  let some p := rs.peers[peer]? | return
  let heardWithin (limit : Duration) : Bool := p.heardAt.any (now < · + limit)
  let relays ←
    if rs.relayTo? peer == some relay then
      if heardWithin (.seconds 1) then return
      pure p.relays
    else
      let patience := if compare rs.pub peer == .lt then .seconds 2 else .seconds 4
      if !p.relays.contains relay || heardWithin patience then return
      pure (.truncate (#[relay] ++ (p.relays.erase relay).items))
  modifyRelays fun rs =>
    { rs with peers := rs.peers.insert peer { p with relays, heardAt := some now } }

/-- Use the next relay of a peer that doesn't acknowledge our packets. We also check all its relays,
because our own network may have changed. Returns `false` if the peer isn't online on another
relay. -/
def peerSilent (peer : PublicKey β r.toKeyRole) : M β σ r cap Bool := do
  let now ← Handler.now
  let rs := (← get).relays
  let some p := rs.peers[peer]? | return false
  -- The relay works if we just heard from the peer there. The peer is only slow.
  if p.heardAt.any (now < · + freshTime) && (rs.relayTo? peer).isSome then
    return true
  if let some relay := rs.relayTo? peer then
    let relays := ((p.relays.erase relay).push relay).1
    modifyRelays fun rs =>
      { rs with peers := rs.peers.insert peer { p with relays, heardAt := none } }
  for relay in p.relays.items do
    discard <| runConnection relay (RelayConnection.verify freshTime) (allowArmNow := false)
  return rs.onlineRelays peer > 1

/-- Try the relays of a peer again if the last attempt was longer ago than this. The network may
have been gone when we started it. -/
private def hurry (p : Peer β) (delay : Duration) : M β σ r cap Unit := do
  let now ← Handler.now
  for relay in p.relays.items do
    let some entry := (← get).relays.relays.get? relay | continue
    if entry.dialledAt.all (· + delay ≤ now) then
      match entry.state with
      | .backoff _ attempts => discard <| dial relay attempts
      | .active a =>
        if !a.established then
          closeStream a.stream true
          discard <| dial relay a.attempts
      | .sleeping => pure ()

/-- Check the relays of a peer that hasn't answered for the given time. Our own network may have
changed, and then the old connections are dead without an error. If the peer isn't online on any
relay, we wake them up. If none of our relays works at all, we don't wait for long. -/
def check (peer : PublicKey β r.toKeyRole) (patience : Duration) : M β σ r cap Unit := do
  let some p := (← get).relays.peers[peer]? | return
  for relay in p.relays.items do
    discard <| runConnection relay (RelayConnection.verify patience) (allowArmNow := false)
  if (← get).relays.onlineRelays peer == 0 then
    wake p
    if (← get).relays.connectedCount == 0 then
      hurry p (max hurryDelay (patience * 2))

/-- Send through `relay` first. The direct route to `peer` doesn't work any more. -/
def prefer (peer : PublicKey β r.toKeyRole) (relay : PublicKey β .node) : M β σ r cap Unit := do
  let some p := (← get).relays.peers[peer]? | return
  -- We dropped the relay meanwhile. We still need the others.
  let relays := if p.relays.contains relay then .truncate (#[relay] ++ (p.relays.erase relay).items)
    else p.relays
  modifyRelays fun rs =>
    { rs with peers := rs.peers.insert peer { p with relays, asleep := false, heardAt := none } }
  wake p

/-- Open a new connection to `relay` after we lost the direct route to `peer`. Our own network may have
changed, and then the old connection is dead without an error. If other peers use it, we only check
the relay. -/
private def renew (peer : PublicKey β r.toKeyRole) (relay : PublicKey β .node) :
    M β σ r cap Unit := do
  let some { state := .active a, .. } := (← get).relays.relays.get? relay | return
  if a.established && a.connection.onlinePeers.all (· == peer) then
    closeStream a.stream true
    discard <| dial relay 1
  else
    discard <| runConnection relay (RelayConnection.verify freshTime) (allowArmNow := false)

/-- Mark whether `peer` is directly reachable. Waking reconnects sleeping relays
without bypassing active reconnect backoff. -/
def setPeerAsleep (peer : PublicKey β r.toKeyRole) (asleep : Bool) : M β σ r cap Unit := do
  let some p := (← get).relays.peers[peer]? | return
  if p.asleep == asleep then return
  modifyRelays fun rs =>
    { rs with peers := rs.peers.insert peer { p with asleep } }
  if !asleep then
    for relay in p.relays.items do
      -- Don't drop the relay after one failure, because it worked before.
      if ((← get).relays.relays.get? relay).any (fun e => e.state matches .sleeping) then
        discard <| dial relay 1
      else
        renew peer relay
  else
    let now ← Handler.now
    for relay in p.relays.items do
      armSettleIfDue now relay

/-- Send `data` to `peer` on the first online relay that accepts. Falls back to
OOB on all registered relays only when no online route exists. -/
def send (peer : PublicKey β r.toKeyRole) (data : β) :
    M β σ r cap SendResult := do
  let some p := (← get).relays.peers[peer]? | return {}
  let mut sent := false
  let mut full := false
  let mut hadOnline := false
  for relay in p.relays.items do
    match ← runConnection relay (RelayConnection.send peer data) with
    | some .sent =>
      return { sent := true, full := false }
    | some .full =>
      full := true
      hadOnline := true
    | some .tooLarge =>
      hadOnline := true
    | _ => pure ()
  if hadOnline then
    return { sent, full := !sent && full }
  let mut oobFull := false
  for relay in p.relays.items do
    let reg := (((← get).relays.relays.get? relay).bind (·.connection?)).any (·.isRegistered peer)
    if reg then
      match ← runConnection relay (RelayConnection.sendOob peer data) with
      | some .sent => sent := true
      | some .full => oobFull := true
      | _ => pure ()
  return { sent, full := !sent && oobFull }

/-- Send routed data to `peer` on one specific connected relay. -/
def sendOnRelay (relay : PublicKey β .node) (peer : PublicKey β r.toKeyRole) (data : β) :
    M β σ r cap Bool := do
  if !((← get).relays.relays.get? relay).any (·.isConnected) then return false
  return (← runConnection relay (RelayConnection.send peer data)) == some .sent

/-- Send out-of-band data to `peer` on one specific connected relay. -/
def sendOob (relay : PublicKey β .node) (peer : PublicKey β r.toKeyRole) (data : β) :
    M β σ r cap Bool := do
  if !((← get).relays.relays.get? relay).any (·.isConnected) then return false
  return (← runConnection relay (RelayConnection.sendOob peer data)) == some .sent

/-- Send an onion request through one specific connected relay. -/
def sendOnion (relay : PublicKey β .node) (nonce : Nonce β) (hop : β) : M β σ r cap Bool := do
  if !((← get).relays.relays.get? relay).any (·.isConnected) then return false
  return (← runConnection relay (RelayConnection.sendOnion nonce hop)) == some true

/-- Enable or disable selecting relays for onion requests. -/
def setOnionWanted (wanted : Bool) : M β σ r cap (Array (NodeInfo β)) := do
  let rs := (← get).relays
  if rs.onionWanted == wanted then return rs.onionRelays
  modifyRelays fun rs => { rs with onionWanted := wanted }
  if !wanted then
    let now ← Handler.now
    let mut cleared : Array (PublicKey β .node) := #[]
    for (relay, entry) in rs.relays.toArray do
      if entry.isOnion then
        modifyActive relay fun a => { a with onion := false }
        cleared := cleared.push relay
    for relay in cleared do
      armSettleIfDue now relay
    return #[]
  replenishOnion
  return (← get).relays.onionRelays

/-- Feed incoming bytes for `stream`. -/
def receive (stream : StreamId) (bytes : β) : M β σ r cap Unit := do
  let some relay := (← get).relays.streams.get? stream | return
  discard <| runConnection relay (RelayConnection.receive bytes)

/-- Handle a stream closed by I/O. -/
def closed (stream : StreamId) : M β σ r cap Unit := do
  let some relay := (← get).relays.streams.get? stream | return
  lost relay false

/-- Update stream writability, emitting `writable` for assigned peers when a blocked
stream becomes writable again. -/
def setWritable (stream : StreamId) (writable : Bool) : M β σ r cap Unit := do
  let rs := (← get).relays
  let some relay := rs.streams.get? stream | return
  let some entry := rs.relays.get? relay | return
  let .active a := entry.state | return
  let (connection', unblocked) := a.connection.setBlocked (!writable)
  modifyActive relay fun cur => { cur with connection := connection' }
  if unblocked then
    for peer in rs.peersOf relay do
      emit (.writable peer)

/-- Close every open outgoing stream in this relay set. Established relays move
to `sleeping` so a later save still keeps them. -/
def closeAll : M β σ r cap Unit := do
  let entries := (← get).relays.relays.toArray
  for (relay, entry) in entries do
    if let .active a := entry.state then
      if a.established then
        closeStream a.stream true
        setState relay .sleeping
      else
        remove relay true

private def fireEntry (relay : PublicKey β .node) (kind : EntryKind) : M β σ r cap Unit := do
  match kind with
  | .connection =>
    discard <| runConnection relay RelayConnection.tick (allowArmNow := false)
  | .settle =>
    let rs := (← get).relays
    let some entry := rs.relays.get? relay | return
    let .active a := entry.state | return
    if !a.established then return
    let now ← Handler.now
    if let some limit := rs.listenUntil.filter (now < ·) then
      modifyActive relay fun cur => { cur with settleAt := some limit }
      return
    -- Clear `settleAt` first so this deadline cannot stay eligible.
    modifyActive relay fun cur => { cur with settleAt := none }
    if !a.onion then
      let rs' := (← get).relays
      if rs'.onlySleepers relay a.connection then
        sleepRelay relay
      else if a.connection.onlinePeers.isEmpty && rs'.connectedCount > keptRelays then
        remove relay true
    pruneUnassignedConnecting
  | .retry =>
    let some entry := (← get).relays.relays.get? relay | return
    let .backoff _ attempts := entry.state | return
    discard <| dial relay attempts

private def entryTimed : Timed β σ (Io.interface β) Empty (RunState β σ r cap)
    (PublicKey β .node) (Entry β σ r) EntryKind where
  deadlines := entryDeadlines β σ r
  fire := fireEntry

/-- Fire all eligible relay timers. -/
def handleTimer : M β σ r cap Unit :=
  entryTimed.handleTimer (·.relays.relays.queue)

end Ops

end Relays

end Tox.Overlay
