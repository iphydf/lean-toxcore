import Std.Data.TreeSet
import Tox.Overlay.Relays

/-!
Per-endpoint peer address tracking, route selection, and relay integration.

Each endpoint pairs a `TimerQueue` of peers (indexed by direct-address expiry) with a
`Relays` instance of the same `BoxRole`. The node endpoint uses dual-stack address
tracking; group endpoints use a single address slot.
-/

namespace Tox.Overlay

open Crypto Framework Net Wire

namespace Endpoint

/-- Time without packets until we don't trust a direct route. -/
def directFreshTime : Duration := .seconds 5

/-- In a transfer, we hear the peer thousands of times in a second. Only note it this often. -/
def noteInterval : Duration := .millis 200

/-- One known address of a peer. -/
structure AddrSlot where
  addr : Option SocketAddr := none
  /-- When the last authenticated packet came from `addr`. -/
  lastRecv : Option Time := none
  /-- When we were last told that the peer is at `addr`. -/
  toldAt : Option Time := none
  deriving DecidableEq, Repr

/-- Address and route state for one peer in an endpoint. -/
structure PeerEntry where
  v4 : AddrSlot := {}
  v6 : AddrSlot := {}
  /-- Address of any family, used instead of the others when `dualStack` is false. -/
  single : AddrSlot := {}
  /-- Timestamp of the last direct UDP probe sent while direct was inactive. -/
  lastProbe : Option Time := none
  /-- Latest active direct expiry, or none when direct is inactive. -/
  directExpiresAt : Option Time := none
  /-- Deadline to report `writable` after a size-eligible probe waited on `probeInterval`. -/
  probeReadyAt : Option Time := none
  /-- Next route parity for `EndpointParams.alternateSetup` (false is UDP, true is relay). -/
  setupNextRelay : Bool := false
  /-- Last transport and address reported to the layer above. -/
  reportedRoute : Option Transport := none
  reportedAddr : Option SocketAddr := none
  deriving DecidableEq, Repr

inductive PeerKind where
  | directExpiry
  | probeReady
  deriving DecidableEq, Repr

def peerDeadlines : Deadlines PeerEntry PeerKind where
  kinds := [.directExpiry, .probeReady]
  due
    | .directExpiry, e => e.directExpiresAt.map Interval.at
    | .probeReady, e => e.probeReadyAt.map Interval.at

/-- Events emitted by an endpoint to `Layer`. -/
inductive Event (β : Type) [WireBytes β] (r : BoxRole) where
  | data (relay : PublicKey β .node) (peer : PublicKey β r.toKeyRole) (data : β)
  | oob (relay : PublicKey β .node) (sender : PublicKey β r.toKeyRole) (tied : Bool) (data : β)
  | onion (data : β)
  | route (peer : PublicKey β r.toKeyRole) (route : Option Transport)
      (addr : Option SocketAddr) (transportChanged : Bool)
  | writable (peer : PublicKey β r.toKeyRole)
  deriving DecidableEq

private def futureExpiry (timeout : Duration) (now : Time) (last : Option Time) : Option Time :=
  (last.map fun (t : Time) => t + timeout).filter (now < ·)

namespace AddrSlot

/-- Get the time when the address stops being active. None if it isn't active now. -/
private def expiry (s : AddrSlot) (timeout : Duration) (now : Time) : Option Time :=
  s.addr.bind fun _ => futureExpiry timeout now s.lastRecv

private def isActive (s : AddrSlot) (timeout : Duration) (now : Time) : Bool :=
  (s.expiry timeout now).isSome

/-- When the peer was last seen at this address. -/
private def seenAt (s : AddrSlot) : Time :=
  (Time.latest s.lastRecv s.toldAt).getD ⟨0⟩

end AddrSlot

namespace PeerEntry

/-- Get the slot for `addr`. -/
private def slotFor (e : PeerEntry) (params : EndpointParams) (addr : SocketAddr) : AddrSlot :=
  if !params.dualStack then e.single else if addr.ip.isV4 then e.v4 else e.v6

private def setSlotFor (e : PeerEntry) (params : EndpointParams) (addr : SocketAddr)
    (slot : AddrSlot) : PeerEntry :=
  if !params.dualStack then { e with single := slot }
  else if addr.ip.isV4 then { e with v4 := slot }
  else { e with v6 := slot }

/-- Latest active direct expiry strictly after `now`, or none when inactive. -/
private def expiryAt (e : PeerEntry) (params : EndpointParams) (udp ipv6 : Bool) (now : Time) :
    Option Time :=
  [e.v4, e.v6, e.single].foldl (init := none) fun latest s =>
    if udp && s.addr.any fun a => ipv6 || a.ip.isV4 then
      Time.latest latest (s.expiry params.directTimeout now)
    else latest

/-- True when the peer has a recently authenticated direct address. -/
def isDirectActive (e : PeerEntry) (params : EndpointParams) (udp ipv6 : Bool) (now : Time) : Bool :=
  (e.expiryAt params udp ipv6 now).isSome

/-- Recompute `directExpiresAt` at `now`, keeping only timestamps strictly after `now`. -/
def refreshExpiry (e : PeerEntry) (params : EndpointParams) (udp ipv6 : Bool) (now : Time) :
    PeerEntry :=
  { e with directExpiresAt := e.expiryAt params udp ipv6 now }

/-- Best address for outgoing UDP packets. Dual-stack priority is recent LAN v4, recent v6, and recent
WAN v4. If all are stale, we try the one where the peer was seen last. -/
def bestAddr (e : PeerEntry) (params : EndpointParams) (ipv6 : Bool) (now : Time) :
    Option SocketAddr :=
  if params.dualStack then
    let a4 := e.v4.addr
    let a6 := if ipv6 then e.v6.addr else none
    let v4 := e.v4.isActive params.directTimeout now
    let v6 := e.v6.isActive params.directTimeout now
    let lan4 := a4.filter (·.ip.isLan)
    let prefer4 := e.v6.seenAt < e.v4.seenAt || lan4.isSome && e.v6.seenAt == e.v4.seenAt
    (if v4 then lan4 else none)
      <|> (if v6 then a6 else none)
      <|> (if v4 then a4 else none)
      <|> (if prefer4 then a4 <|> a6 else a6 <|> a4)
  else
    e.single.addr.filter fun a => ipv6 || a.ip.isV4

/-- Update a stored address, returning `(entry, inserted, replaced)`.
Unauthenticated updates never overwrite an active authenticated slot, even when
`replace` is true. On an inactive dual-stack slot, a new LAN IPv4 may replace an
existing LAN IPv4, while a WAN IPv4 requires `replace` to overwrite a LAN IPv4. -/
def updateAddr (e : PeerEntry) (params : EndpointParams) (udp : Bool) (now : Time)
    (addr : SocketAddr) (replace authenticated : Bool) :
    PeerEntry × Bool × Option SocketAddr :=
  let slot := e.slotFor params addr
  let isActive := udp && slot.isActive params.directTimeout now
  let isBetter (old : SocketAddr) : Bool :=
    params.dualStack && !(addr.ip.isV4 && old.ip.isLan && !addr.ip.isLan)
  let toldAt := if authenticated then slot.toldAt else some now
  if slot.addr == some addr then (e.setSlotFor params addr { slot with toldAt }, false, none)
  else if (!authenticated && isActive) || !(replace || authenticated || slot.addr.all isBetter) then
    (e, false, none)
  else (e.setSlotFor params addr { addr := some addr, toldAt }, true, slot.addr)

/-- Check if a packet from `addr` tells us nothing new. We heard the peer there a moment ago, and we
already reported this route. -/
def isNoted (e : PeerEntry) (params : EndpointParams) (addr : SocketAddr) (now : Time) :
    Bool :=
  let slot := e.slotFor params addr
  slot.addr == some addr && slot.lastRecv.any (now < · + noteInterval) && e.probeReadyAt.isNone
    && e.reportedRoute == some .udp && e.reportedAddr == some addr && e.directExpiresAt.isSome

/-- Mark `addr`'s slot as authenticated at `now`. -/
def markRecv (e : PeerEntry) (params : EndpointParams) (addr : SocketAddr) (now : Time) : PeerEntry :=
  e.setSlotFor params addr { e.slotFor params addr with lastRecv := some now }

end PeerEntry

end Endpoint

/-- One overlay routing endpoint (either the node endpoint or a group member endpoint). -/
structure Endpoint (β σ : Type) [WireBytes β] (r : BoxRole) (cap : Nat) where
  params : EndpointParams
  udp : Bool
  ipv6 : Bool
  peers : TimerQueue (PublicKey β r.toKeyRole) Endpoint.PeerEntry Endpoint.peerDeadlines := .empty
  byAddr : Std.TreeMap SocketAddr (PublicKey β r.toKeyRole) := {}
  relays : Relays β σ r cap
  /-- Cached connected relay list for detecting `groupRelays` changes. -/
  lastConnected : Array (NodeInfo β) := #[]
  /-- Active peers with an unreported route or address change from a `call`. -/
  dirtyRoute : Std.TreeSet (PublicKey β r.toKeyRole) := {}
  /-- Active peers with an unreported writable event from a `call`. -/
  dirtyWritable : Std.TreeSet (PublicKey β r.toKeyRole) := {}

namespace Endpoint

/-- Transient execution state for running endpoint actions. -/
structure RunState (β σ : Type) [WireBytes β] (r : BoxRole) (cap : Nat) where
  endpoint : Endpoint β σ r cap
  nextStream : UInt64
  counts : PacketCounts := {}
  events : Array (Event β r) := #[]
  streamOps : Array (StreamId × Bool) := #[]

abbrev M (β σ : Type) [WireBytes β] (r : BoxRole) (cap : Nat) :=
  Handler β σ (Io.interface β) Empty (RunState β σ r cap)

section Pure

variable {β σ : Type} [WireBytes β] {r : BoxRole} {cap : Nat}

def new (handle : BoxHandle r) (pub : PublicKey β r.toKeyRole) (params : EndpointParams)
    (udp ipv6 : Bool) (allowNonPublic : Bool := false) : Endpoint β σ r cap :=
  let relays := Relays.new handle pub ipv6 allowNonPublic
  { params, udp, ipv6, relays := { relays with choosesRelay := params.choosesRelay } }

@[inline] def addrAllowed (p : Endpoint β σ r cap) (addr : SocketAddr) : Bool :=
  p.ipv6 || addr.ip.isV4

def latest (p : Endpoint β σ r cap) : Option Time :=
  Time.earliest p.peers.latest p.relays.latest

def earliest (p : Endpoint β σ r cap) : Option Time :=
  Time.earliest p.peers.earliest p.relays.earliest

/-- Combined scheduling window for indexing group endpoints inside `Layer`. -/
def interval (p : Endpoint β σ r cap) : Option Interval :=
  match p.earliest, p.latest with
  | some e, some l => some (Interval.within e l)
  | _, _ => none

def guessByAddr (p : Endpoint β σ r cap) (addr : SocketAddr) : Option (PublicKey β r.toKeyRole) :=
  p.byAddr[addr.unmap]?

def containsPeer (p : Endpoint β σ r cap) (peer : PublicKey β r.toKeyRole) : Bool :=
  p.peers.contains peer

/-- True when this endpoint holds unreported peer route or writability changes from a `call`. -/
def hasDirty (p : Endpoint β σ r cap) : Bool :=
  !p.dirtyRoute.isEmpty || !p.dirtyWritable.isEmpty

def peerAddr (p : Endpoint β σ r cap) (peer : PublicKey β r.toKeyRole) (now : Time) :
    Option SocketAddr :=
  (p.peers.get? peer).bind (·.bestAddr p.params p.ipv6 now)

/-- True when `peer` has a recently authenticated direct address. -/
def isDirectActive (p : Endpoint β σ r cap) (peer : PublicKey β r.toKeyRole) (now : Time) : Bool :=
  (p.peers.get? peer).any (·.isDirectActive p.params p.udp p.ipv6 now)

/-- Check if a packet from `addr` tells us nothing new about `peer`. -/
def isNoted (p : Endpoint β σ r cap) (peer : PublicKey β r.toKeyRole) (addr : SocketAddr)
    (now : Time) : Bool :=
  p.udp && (p.peers.get? peer).any (·.isNoted p.params addr.unmap now)

/-- Get the address of `peer` if we only send data there, because we just heard it directly. -/
def directAddr? (p : Endpoint β σ r cap) (peer : PublicKey β r.toKeyRole) (now : Time) :
    Option SocketAddr := do
  let e ← p.peers.get? peer
  if e.isDirectActive p.params p.udp p.ipv6 now then e.bestAddr p.params p.ipv6 now else none

def currentRoute (p : Endpoint β σ r cap) (peer : PublicKey β r.toKeyRole) (now : Time) :
    Option Transport :=
  if !p.peers.contains peer then none
  else if p.isDirectActive peer now then some .udp
  else if p.relays.canReach peer then some .tcp
  else none

private def eraseByAddr (byAddr : Std.TreeMap SocketAddr (PublicKey β r.toKeyRole))
    (addr : SocketAddr) (peer : PublicKey β r.toKeyRole) :
    Std.TreeMap SocketAddr (PublicKey β r.toKeyRole) :=
  if byAddr[addr]? == some peer then byAddr.erase addr else byAddr

end Pure

section Ops

variable {β σ : Type} [WireBytes β] [Primitives β σ] {r : BoxRole} {cap : Nat}

private def emit (e : Event β r) : M β σ r cap Unit :=
  modify fun st => { st with events := st.events.push e }

private def modifyEndpoint (f : Endpoint β σ r cap → Endpoint β σ r cap) : M β σ r cap Unit :=
  modify fun st => { st with endpoint := f st.endpoint }

private def modifyPeer (peer : PublicKey β r.toKeyRole) (f : PeerEntry → PeerEntry) :
    M β σ r cap Unit :=
  modifyEndpoint fun p => { p with peers := p.peers.modify peer f }

/-- Refresh cached route and address for `peer`, emitting a route event when
`report` is true and either value changed. Clears any pending dirty entry for
`peer` because either an event is emitted or the caller receives the result. -/
private def syncPeer (peer : PublicKey β r.toKeyRole) (now : Time) (report : Bool) :
    M β σ r cap (Option Transport) := do
  let p := (← get).endpoint
  let some e := p.peers.get? peer | return none
  let rt := p.currentRoute peer now
  let addr := p.peerAddr peer now
  modifyEndpoint fun p => { p with dirtyRoute := p.dirtyRoute.erase peer }
  if rt != e.reportedRoute || addr != e.reportedAddr then
    modifyPeer peer ({ · with reportedRoute := rt, reportedAddr := addr })
    if report then
      emit (.route peer rt addr (rt != e.reportedRoute))
  return rt

/-- Record `peer` as needing a deferred route event if its route or address
differs from the last reported value. -/
private def markDirtyRoute (peer : PublicKey β r.toKeyRole) (now : Time) : M β σ r cap Unit :=
  modifyEndpoint fun p =>
    let changed := (p.peers.get? peer).any fun e =>
      p.currentRoute peer now != e.reportedRoute || p.peerAddr peer now != e.reportedAddr
    if changed then { p with dirtyRoute := p.dirtyRoute.insert peer } else p

/-- Emit and clear all deferred peer route and writability notifications. -/
def flushDirty : M β σ r cap Unit := do
  let now ← Handler.now
  let p := (← get).endpoint
  modifyEndpoint ({ · with dirtyRoute := {}, dirtyWritable := {} })
  for peer in p.dirtyRoute.toArray do
    discard <| syncPeer peer now true
  for peer in p.dirtyWritable.toArray do
    if p.peers.contains peer then
      emit (.writable peer)

/-- Run a `Relays` action, forwarding stream deltas, counts, and relay events.
When `report` is false (inside a `call`), peer route and writability changes are
recorded as dirty for the next wake-up instead of being dropped. -/
def onRelays (act : Relays.M β σ r cap α) (report : Bool := true) : M β σ r cap α := do
  let st ← get
  let rInit : Relays.RunState β σ r cap :=
    { relays := st.endpoint.relays, nextStream := st.nextStream, counts := st.counts }
  let (a, rOut) ← Handler.runOn rInit act
  set { st with
    endpoint := { st.endpoint with relays := rOut.relays }
    nextStream := rOut.nextStream
    counts := rOut.counts
    streamOps := st.streamOps ++ rOut.streamOps }
  if !rOut.events.isEmpty then
    let now ← Handler.now
    for ev in rOut.events do
      match ev with
      | .data relay peer data => emit (.data relay peer data)
      | .oob relay sender tied data => emit (.oob relay sender tied data)
      | .onion data => emit (.onion data)
      | .writable peer =>
        if report then
          modifyEndpoint fun p => { p with dirtyWritable := p.dirtyWritable.erase peer }
          emit (.writable peer)
        else
          modifyEndpoint fun p =>
            if p.peers.contains peer then { p with dirtyWritable := p.dirtyWritable.insert peer }
            else p
      | .reach peer =>
        if report then discard <| syncPeer peer now true
        else markDirtyRoute peer now
  return a

private def applyAddr (peer : PublicKey β r.toKeyRole) (addr : SocketAddr)
    (replace : Bool) (now : Time) (authenticated : Bool := false) : M β σ r cap Bool := do
  let addr := addr.unmap
  let p := (← get).endpoint
  if !p.addrAllowed addr then return false
  let some e := p.peers.get? peer | return false
  let (next, inserted, replaced) := e.updateAddr p.params p.udp now addr replace authenticated
  if !inserted then
    if !authenticated then modifyPeer peer fun _ => next
    return false
  let others := replaced.elim p.byAddr (eraseByAddr p.byAddr · peer)
  let isFree := authenticated || others[addr]?.all (· == peer)
  modifyEndpoint ({ · with
    peers := p.peers.insert peer (next.refreshExpiry p.params p.udp p.ipv6 now)
    byAddr := if isFree then others.insert addr peer else others })
  return true

private def applyUnauthAddr (peer : PublicKey β r.toKeyRole) (addr : SocketAddr)
    (replace report : Bool) (now : Time) : M β σ r cap Unit := do
  let changed ← applyAddr peer addr replace now false
  if changed then
    -- If the old slot had already expired before `handleTimer`, wake sleeping relays
    -- because `refreshExpiry` cleared `directExpiresAt`.
    if !(← get).endpoint.isDirectActive peer now then
      onRelays (Relays.setPeerAsleep peer false) report

/-- Set an unauthenticated address for `peer` (for example from DHT discovery or
a caller). Active authenticated slots are left untouched. -/
def setPeerAddr (peer : PublicKey β r.toKeyRole) (addr : SocketAddr)
    (replace : Bool) (report : Bool := false) : M β σ r cap (Option Transport) := do
  let now ← Handler.now
  applyUnauthAddr peer addr replace report now
  syncPeer peer now report

/-- Add a peer to the endpoint with an optional initial unauthenticated address.
When `notifyAddr` is true, we defer a route event if the address changed. -/
def addPeer (peer : PublicKey β r.toKeyRole) (addr : Option SocketAddr)
    (notifyAddr : Bool := false) : M β σ r cap (Option Transport) := do
  modifyEndpoint fun p =>
    if p.peers.contains peer then p
    else { p with peers := p.peers.insert peer {}, relays := p.relays.addPeer peer }
  let now ← Handler.now
  if let some addr := addr then
    applyUnauthAddr peer addr false false now
    if notifyAddr then
      let rt := (← get).endpoint.currentRoute peer now
      modifyPeer peer ({ · with reportedRoute := rt })
      markDirtyRoute peer now
      return rt
  syncPeer peer now false

/-- Remove a peer, erasing only `byAddr` entries that still point to `peer`. -/
def removePeer (peer : PublicKey β r.toKeyRole) : M β σ r cap Unit := do
  let some e := (← get).endpoint.peers.get? peer | return
  modifyEndpoint fun p => { p with
    peers := p.peers.erase peer
    byAddr := ([e.v4, e.v6, e.single].filterMap (·.addr)).foldl (eraseByAddr · · peer) p.byAddr
    dirtyRoute := p.dirtyRoute.erase peer
    dirtyWritable := p.dirtyWritable.erase peer }
  onRelays (Relays.removePeer peer) false

/-- Send a packet to `peer` using the endpoint's route-selection policy. -/
def send (peer : PublicKey β r.toKeyRole) (purpose : Purpose) (data : β) :
    M β σ r cap SentRoutes := do
  let now ← Handler.now
  let p := (← get).endpoint
  let some e := p.peers.get? peer | return {}
  let addr? := if p.udp then e.bestAddr p.params p.ipv6 now else none
  let canRelay := p.relays.canReach peer
  if purpose == .setup && p.params.alternateSetup then
    let tryRelay := e.setupNextRelay && canRelay
    modifyPeer peer ({ · with setupNextRelay := !e.setupNextRelay })
    if !tryRelay then
      if let some addr := addr? then
        Handler.askDirect (.send addr data)
        return { direct := true }
    if canRelay then
      let res ← onRelays (Relays.send peer data) false
      if !res.sent then
        if let some addr := addr? then
          Handler.askDirect (.send addr data)
          return { direct := true, relayFull := res.full }
      return { relay := res.sent, relayFull := res.full }
    return {}
  if let some addr := p.directAddr? peer now then
    Handler.askDirect (.send addr data)
    return { direct := true }
  let probeDue := e.lastProbe.all fun t => p.params.probeInterval ≤ now.since t
  let knocks := p.params.knocks && purpose == .data
  let knock := if knocks && probeDue then addr? else none
  if knocks && p.relays.hasRelay peer then
    -- c-toxcore only uses its relays for us when it doesn't get this packet directly.
    let res ← if canRelay then onRelays (Relays.send peer data) false else pure {}
    if knock.isSome then
      modifyPeer peer ({ · with lastProbe := some now })
    return { relay := res.sent, relayFull := res.full, knock }
  let mut direct := false
  let mut probeThrottled := false
  if let some addr := addr? then
    let sizeOk := p.params.probeMaxSize.all (WireBytes.size data ≤ ·)
    if purpose == .setup || (sizeOk && probeDue) then
      Handler.askDirect (.send addr data)
      direct := true
      let waits := purpose == .setup && e.probeReadyAt.isSome
      let probeReadyAt :=
        if waits then futureExpiry p.params.probeInterval now (some now) else none
      modifyPeer peer ({ · with lastProbe := some now, probeReadyAt })
    else if sizeOk && !probeDue then
      probeThrottled := true
  let res ←
    if canRelay then onRelays (Relays.send peer data) false
    else pure {}
  if probeThrottled && !res.sent then
    let probeReadyAt := futureExpiry p.params.probeInterval now e.lastProbe
    modifyPeer peer ({ · with probeReadyAt })
  return { direct, relay := res.sent, relayFull := res.full, knock }

/-- Send directly over UDP when enabled and allowed by `ipv6`. -/
def sendDirect (addr : SocketAddr) (data : β) : M β σ r cap Bool := do
  let addr := addr.unmap
  let p := (← get).endpoint
  if p.udp && p.addrAllowed addr then
    Handler.askDirect (.send addr data)
    return true
  return false

/-- Record an authenticated packet received directly from `addr`. -/
def authDirect (peer : PublicKey β r.toKeyRole) (addr : SocketAddr) :
    M β σ r cap (Option Transport) := do
  let addr := addr.unmap
  let now ← Handler.now
  let p := (← get).endpoint
  if !p.peers.contains peer then return none
  if p.udp && p.addrAllowed addr then
    discard <| applyAddr peer addr true now true
    modifyPeer peer fun e =>
      let e := (e.markRecv p.params addr now).refreshExpiry p.params p.udp p.ipv6 now
      if e.directExpiresAt.isSome then { e with probeReadyAt := none } else e
    modifyEndpoint fun p => { p with byAddr := p.byAddr.insert addr peer }
    if (← get).endpoint.isDirectActive peer now then
      onRelays (Relays.setPeerAsleep peer true) false
  syncPeer peer now false

/-- Record an authenticated packet received on a routed relay connection. -/
def authRelay (peer : PublicKey β r.toKeyRole) (relay : PublicKey β .node) :
    M β σ r cap (Option Transport) := do
  onRelays (Relays.heardFrom peer relay) false
  syncPeer peer (← Handler.now) false

/-- Record an authenticated packet received out-of-band, tying `relay` to `peer`
if not yet assigned. -/
def authOob (peer : PublicKey β r.toKeyRole) (relay : PublicKey β .node) :
    M β σ r cap (Option Transport) := do
  if !(← get).endpoint.peers.contains peer then return none
  discard <| onRelays (Relays.assign peer relay) false
  syncPeer peer (← Handler.now) false

/-- Don't use the direct route until we hear the peer there again. -/
private def leaveDirect (peer : PublicKey β r.toKeyRole) : M β σ r cap Unit := do
  let forget (s : AddrSlot) : AddrSlot := { s with lastRecv := none }
  modifyPeer peer fun e =>
    { e with
      v4 := forget e.v4
      v6 := forget e.v6
      single := forget e.single
      directExpiresAt := none }

/-- Send data to `peer` through `relay` until we hear the peer directly. -/
def useRelay (peer : PublicKey β r.toKeyRole) (relay : PublicKey β .node) :
    M β σ r cap (Option Transport) := do
  leaveDirect peer
  onRelays (Relays.prefer peer relay) false
  syncPeer peer (← Handler.now) false

/-- Use a relay for a peer that doesn't acknowledge our packets, or its next relay if it already uses
one. We keep the direct route if we just heard from the peer there. Returns `false` if the peer has no
other relay. -/
def peerSilent (peer : PublicKey β r.toKeyRole) : M β σ r cap Bool := do
  let now ← Handler.now
  let p := (← get).endpoint
  let some e := p.peers.get? peer | return false
  let some expiry := e.expiryAt p.params p.udp p.ipv6 now
    | return ← onRelays (Relays.peerSilent peer) false
  if now + p.params.directTimeout < expiry + directFreshTime then return true
  leaveDirect peer
  onRelays (Relays.setPeerAsleep peer false) false
  markDirtyRoute peer now
  return (← get).endpoint.relays.hasRelay peer

private def firePeer (peer : PublicKey β r.toKeyRole) (kind : PeerKind) : M β σ r cap Unit := do
  let now ← Handler.now
  let p := (← get).endpoint
  match kind with
  | .directExpiry =>
    modifyPeer peer (·.refreshExpiry p.params p.udp p.ipv6 now)
    if !(← get).endpoint.isDirectActive peer now then
      onRelays (Relays.setPeerAsleep peer false) true
    discard <| syncPeer peer now true
  | .probeReady =>
    modifyPeer peer ({ · with probeReadyAt := none })
    if !p.isDirectActive peer now then
      emit (.writable peer)

private def peerTimed : Timed β σ (Io.interface β) Empty (RunState β σ r cap)
    (PublicKey β r.toKeyRole) PeerEntry PeerKind where
  deadlines := peerDeadlines
  fire := firePeer

/-- Fire all eligible peer and relay timers. -/
def handleTimer : M β σ r cap Unit := do
  peerTimed.handleTimer (·.endpoint.peers)
  onRelays Relays.handleTimer true

end Ops

end Endpoint

end Tox.Overlay
