import Std.Data.TreeSet
import Tox.Overlay.Dht
import Tox.Overlay.Endpoint

/-!
The `Overlay` layer: DHT discovery, local peer discovery, the shared node endpoint,
per-group member endpoints, and top-level UDP datagram dispatch.
-/

namespace Tox.Overlay

open Crypto Framework Net Wire

/-- Fixed identifier for the shared node endpoint used by `Session`. -/
def nodeEndpointId : EndpointId .node := ⟨0⟩

/-- Default UDP port probed on every local peer discovery tick. -/
def defaultLanPort : UInt16 := 33445

/-- Highest UDP port in the local peer discovery scan range (inclusive). -/
def lastLanPort : UInt16 := 33545

/-- Number of extra local peer discovery ports broadcast per interval. -/
def lanPortsPerInterval : Nat := 10

/-- Maximum early-firing slack for periodic local peer discovery broadcasts. -/
def lanSlack : Duration := .seconds 2

/-- Maximum burst of inbound `0x21` local peer discovery packets handled. -/
def lanBurst : Nat := 32

/-- Refill interval for one inbound `0x21` local peer discovery token. -/
def lanRefill : Duration := .millis 100

/-- Configuration for the `Overlay` layer. -/
structure Config where
  udp : Bool := true
  ipv6 : Bool := true
  hasNodeEndpoint : Bool := true
  lan : Bool := false
  lanInterval : Duration := .seconds 10
  maxRelays : Nat := 64
  maxTotalRelays : Nat := 256
  dht : Dht.Config := {}
  deriving DecidableEq, Repr

/-- Deadlines for indexing group endpoints by their combined scheduling window. -/
def groupEndpointDeadlines (β σ : Type) [WireBytes β] (cap : Nat) :
    Deadlines (Endpoint β σ .member cap) Unit where
  kinds := [()]
  due _ p := p.interval

/-- Layer-wide timer kinds outside DHT and endpoints. -/
inductive LayerKind where
  | notify
  | lan
  deriving DecidableEq, Repr

/-- Inner overlay state indexed by the fixed `maxRelays` capacity. -/
structure Core (β σ : Type) [WireBytes β] (cap : Nat) where
  cfg : Config
  nodePub : PublicKey β .node
  dht : Dht β
  nodeEndpoint : Option (Endpoint β σ .node cap)
  /-- The address of our own relay on this host. We only connect to it if a peer uses it. -/
  ownRelay : Option SocketAddr := none
  groupEndpoints : TimerQueue (EndpointId .member) (Endpoint β σ .member cap) (groupEndpointDeadlines β σ cap) := .empty
  /-- Monotonic allocator for group endpoint IDs; values are never reused. -/
  nextEndpointId : Nat := 1
  /-- Shared allocator for outgoing TCP stream numbers across all endpoints. -/
  nextStream : UInt64 := 0
  /-- Owner of each open outgoing stream (`none` means the node endpoint). -/
  streamOwner : Std.TreeMap StreamId (Option (EndpointId .member)) := {}
  /-- Cumulative relay-stream packet counts (tx and rx) across all endpoints. -/
  counts : PacketCounts := {}
  lanPort : UInt16 := defaultLanPort + 1
  nextLan : Option Interval := none
  /-- Rate limit for inbound `0x21` local peer discovery packets. -/
  lanBucket : TokenBucket := {}
  /-- Deadline to flush unreported diffs produced inside `call`. -/
  notifyAt : Option Time := none
  dirtyDht : Bool := false
  dirtyNode : Bool := false
  dirtyGroups : Std.TreeSet (EndpointId .member) := {}
  lastSelfAddr : Option SocketAddr := none
  lastDhtReach : DhtReach := {}
  lastRandomNodes : Array (NodeInfo β) := #[]
  lastSharedConnected : Array (NodeInfo β) := #[]
  lastSharedOnion : Array (NodeInfo β) := #[]

/-- State of the `Overlay` layer. -/
structure State (β σ : Type) [WireBytes β] where
  cfg : Config
  core : Core β σ cfg.maxRelays

/-- Number of nodes currently stored in the DHT routing table. -/
def routingTableSize {β σ : Type} [WireBytes β] (s : State β σ) : Nat :=
  s.core.dht.routingTable.size

namespace Core

section Pure

variable {β σ : Type} [WireBytes β] {cap : Nat}

def layerDeadlines : Deadlines (Core β σ cap) LayerKind where
  kinds := [.notify, .lan]
  due
    | .notify, c => c.notifyAt.map Interval.at
    | .lan, c => if c.cfg.udp && c.cfg.lan then c.nextLan else none

def latest (c : Core β σ cap) : Option Time :=
  Time.earliest c.dht.latest
    (Time.earliest (c.nodeEndpoint.bind (·.latest))
      (Time.earliest c.groupEndpoints.latest (layerDeadlines.latest c)))

def earliest (c : Core β σ cap) : Option Time :=
  Time.earliest c.dht.earliest
    (Time.earliest (c.nodeEndpoint.bind (·.earliest))
      (Time.earliest c.groupEndpoints.earliest (layerDeadlines.earliest c)))

private def applyStreamOps (owners : Std.TreeMap StreamId (Option (EndpointId .member)))
    (owner : Option (EndpointId .member)) (ops : Array (StreamId × Bool)) :
    Std.TreeMap StreamId (Option (EndpointId .member)) :=
  ops.foldl (init := owners) fun m (stream, opened) =>
    if opened then m.insert stream owner else m.erase stream

def sharedConnected (c : Core β σ cap) : Array (NodeInfo β) :=
  c.nodeEndpoint.elim #[] (·.relays.connected)

def sharedOnion (c : Core β σ cap) : Array (NodeInfo β) :=
  c.nodeEndpoint.elim #[] (·.relays.onionRelays)

/-- Total tracked relays across the node endpoint and all group endpoints. -/
def totalRelays (c : Core β σ cap) : Nat :=
  c.nodeEndpoint.elim 0 (·.relays.size)
    + c.groupEndpoints.foldl (fun n _ p => n + p.relays.size) 0

/-- Check that `endpoint` already uses a relay or that there is room for one more. -/
private def canUseRelay {r : BoxRole} (c : Core β σ cap) (endpoint : Endpoint β σ r cap)
    (relay : NodeInfo β) : Bool :=
  endpoint.relays.contains relay.key || c.totalRelays < c.cfg.maxTotalRelays

/-- Get the address of our own relay if `relay` is that one. A peer only knows an address that works
for others. -/
private def ownAddr? (c : Core β σ cap) (relay : NodeInfo β) : Option SocketAddr :=
  if relay.key == c.nodePub then c.ownRelay else none

private def getEndpoint? (c : Core β σ cap) : {r : EndpointRole} → EndpointId r →
    Option (Endpoint β σ r.toBoxRole cap)
  | .node, pid => if pid == nodeEndpointId then c.nodeEndpoint else none
  | .member, pid => c.groupEndpoints.get? pid

private def setEndpoint (c : Core β σ cap) : {r : EndpointRole} → EndpointId r →
    Endpoint β σ r.toBoxRole cap → Core β σ cap
  | .node, _, endpoint => { c with nodeEndpoint := some endpoint }
  | .member, pid, endpoint => { c with groupEndpoints := c.groupEndpoints.insert pid endpoint }

private def ownerOf : {r : EndpointRole} → EndpointId r → Option (EndpointId .member)
  | .node, _ => none
  | .member, pid => some pid

end Pure

section Ops

variable {β σ : Type} [WireBytes β] [Primitives β σ] {cap : Nat}

private abbrev Quiet (β σ : Type) [WireBytes β] (cap : Nat) :=
  Handler β σ (Io.interface β) Empty (Core β σ cap)

private abbrev Loud (β σ : Type) [WireBytes β] (cap : Nat) :=
  Handler β σ (Io.interface β) (Event β) (Core β σ cap)

private def runDhtRaw (act : Dht.M β σ α) :
    Quiet β σ cap (α × Array (Dht.Event β) × Bool) := do
  let c ← get
  let (a, out) ← Handler.runOn { dht := c.dht } act
  set { c with dht := out.dht }
  return (a, out.events, out.dirty)

private def runEndpointRaw {r : EndpointRole} (pid : EndpointId r)
    (act : Endpoint.M β σ r.toBoxRole cap α) :
    Quiet β σ cap (Option (α × Array (Endpoint.Event β r.toBoxRole))) := do
  let c ← get
  let some endpoint := c.getEndpoint? pid | return none
  let pInit : Endpoint.RunState β σ r.toBoxRole cap :=
    { endpoint, nextStream := c.nextStream, counts := c.counts }
  let (a, out) ← Handler.runOn pInit act
  let c' := c.setEndpoint pid out.endpoint
  set { c' with
    nextStream := out.nextStream
    counts := out.counts
    streamOwner := applyStreamOps c.streamOwner (ownerOf pid) out.streamOps }
  return some (a, out.events)

/-- Seed a group endpoint with connected node-endpoint relays not already present in the
group endpoint, up to `keptRelays` active relays and `maxTotalRelays` overall. -/
private def lendRelays (pid : EndpointId .member) : Quiet β σ cap Unit := do
  let c ← get
  let some endpoint := c.groupEndpoints.get? pid | return
  let active := endpoint.relays.activeCount
  if active ≥ keptRelays then return
  let room := min (keptRelays - active) (c.cfg.maxTotalRelays - c.totalRelays)
  if room == 0 then return
  -- Our own relay is no use to the others, because we only know its address on this host.
  let fresh := c.sharedConnected.filter fun info =>
    (c.ownAddr? info).isNone && !endpoint.relays.contains info.key
  let pick := fresh.extract 0 room
  if pick.isEmpty then return
  discard <| runEndpointRaw pid do
    for info in pick do
      discard <| Endpoint.onRelays (Relays.addRelay info) false

private def emitNodeEndpointEvents (events : Array (Endpoint.Event β .node)) : Loud β σ cap Unit := do
  for ev in events do
    match ev with
    | .data relay peer data => Handler.tell (.nodeRelayed (.relay relay peer) data)
    | .oob relay sender tied data => Handler.tell (.nodeRelayed (.oob relay sender tied) data)
    | .onion data => Handler.tell (.onionResponse data)
    | .route peer rt addr hasChanged => do
      if hasChanged && rt != some .udp then
        let now ← Handler.now
        modify fun c => { c with dht := c.dht.checkSoon now }
      Handler.tell (.nodePeerRoute peer rt addr)
    | .writable peer => Handler.tell (.nodePeerWritable peer)

private def emitGroupEndpointEvents (pid : EndpointId .member)
    (events : Array (Endpoint.Event β .member)) : Loud β σ cap Unit := do
  for ev in events do
    match ev with
    | .data relay peer data => Handler.tell (.groupRelayed pid (.relay relay peer) data)
    | .oob relay sender tied data => Handler.tell (.groupRelayed pid (.oob relay sender tied) data)
    | .onion _ => pure ()
    | .route peer rt _ true => Handler.tell (.groupPeerRoute pid peer rt)
    | .route _ _ _ false => pure ()
    | .writable peer => Handler.tell (.groupPeerWritable pid peer)

/-- Schedule a notification wake-up at `now`. Only call from `call`, never from
`init`, `handleEvent`, or `handleTimer`. -/
private def armNotify : Quiet β σ cap Unit := do
  if (← get).notifyAt.isNone then
    let now ← Handler.now
    modify fun c => { c with notifyAt := some now }

private def checkDhtDiff (changed : Bool) : Quiet β σ cap Unit := do
  if changed then
    modify fun c => { c with dirtyDht := true }
    armNotify

private def checkNodeDirty : Quiet β σ cap Unit := do
  let c ← get
  let hasPeerDirty := c.nodeEndpoint.any (·.hasDirty)
  let hasRelayDiff :=
    c.sharedConnected != c.lastSharedConnected || c.sharedOnion != c.lastSharedOnion
  if hasPeerDirty || hasRelayDiff then
    modify fun c => { c with dirtyNode := true }
    armNotify

private def checkGroupDirty (pid : EndpointId .member) : Quiet β σ cap Unit := do
  let c ← get
  let some endpoint := c.groupEndpoints.get? pid | return
  if endpoint.hasDirty || endpoint.relays.connected != endpoint.lastConnected then
    modify fun c => { c with dirtyGroups := c.dirtyGroups.insert pid }
    armNotify

private def checkEndpointDirty : {r : EndpointRole} → EndpointId r → Quiet β σ cap Unit
  | .node, pid => if pid == nodeEndpointId then checkNodeDirty else pure ()
  | .member, pid => checkGroupDirty pid

private def runEndpointCall {r : EndpointRole} (pid : EndpointId r)
    (act : Endpoint.M β σ r.toBoxRole cap α) : Quiet β σ cap (Option α) := do
  let res ← runEndpointRaw pid act
  if res.isSome then checkEndpointDirty pid
  return res.map (·.1)

private def syncGroupRelaysLoud (pid : EndpointId .member) : Loud β σ cap Unit := do
  let c ← get
  let some endpoint := c.groupEndpoints.get? pid | return
  let conn := endpoint.relays.connected
  if conn != endpoint.lastConnected then
    set { c with groupEndpoints := c.groupEndpoints.insert pid { endpoint with lastConnected := conn } }
    Handler.tell (.groupRelays pid conn)
    Handler.quiet (lendRelays pid)

private def syncSharedRelaysLoud : Loud β σ cap Unit := do
  let c ← get
  let conn := c.sharedConnected
  let onion := c.sharedOnion
  let connChanged := conn != c.lastSharedConnected
  if connChanged || onion != c.lastSharedOnion then
    set { c with lastSharedConnected := conn, lastSharedOnion := onion }
    Handler.tell (.sharedRelays conn onion)
    if connChanged then
      let now ← Handler.now
      modify fun c => { c with dht := c.dht.setRelayed now (!conn.isEmpty) }
      for pid in c.groupEndpoints.keys do
        Handler.quiet (lendRelays pid)

private def syncDhtLoud : Loud β σ cap Unit := do
  let now ← Handler.now
  let c ← get
  let sa := c.dht.selfAddr now
  let reach := c.dht.reach now
  let rand := c.dht.randomNodes now
  let saChanged := sa != c.lastSelfAddr
  let reachChanged := reach != c.lastDhtReach
  let randChanged := rand != c.lastRandomNodes
  if saChanged || reachChanged || randChanged then
    set { c with lastSelfAddr := sa, lastDhtReach := reach, lastRandomNodes := rand }
  if sa.isSome && sa.map (·.ip) != c.lastSelfAddr.map (·.ip) then
    modify fun c => { c with dht := c.dht.onNewAddress now }
  if saChanged then Handler.tell (.selfAddr sa)
  if reachChanged then Handler.tell (.dhtReach reach)
  if randChanged then Handler.tell (.randomNodes rand.size)

private def runEndpointLoud : {r : EndpointRole} → EndpointId r →
    Endpoint.M β σ r.toBoxRole cap α → Loud β σ cap Unit
  | .node, pid, act => do
    if let some (_, evs) ← Handler.quiet (runEndpointRaw pid act) then
      emitNodeEndpointEvents evs
      syncSharedRelaysLoud
  | .member, pid, act => do
    if let some (_, evs) ← Handler.quiet (runEndpointRaw pid act) then
      emitGroupEndpointEvents pid evs
      syncGroupRelaysLoud pid

private def handleDhtEvents (events : Array (Dht.Event β)) : Loud β σ cap Unit := do
  for ev in events do
    match ev with
    | .found key addr =>
      if ((← get).nodeEndpoint).any (·.containsPeer key) then
        -- The peer just answered there. The address that we know may be from another network.
        runEndpointLoud nodeEndpointId (Endpoint.setPeerAddr key addr (replace := true) (report := true))
    | .request source sender body =>
      Handler.tell (.dhtRequest source sender body)

private def runDhtLoud (act : Dht.M β σ Unit) : Loud β σ cap Unit := do
  let (_, evs, dirty) ← Handler.quiet (runDhtRaw act)
  handleDhtEvents evs
  if dirty then syncDhtLoud

private def sendOnRoute {r : EndpointRole} (route : Route β r) (data : β) :
    Endpoint.M β σ r.toBoxRole cap Bool :=
  match route with
  | .direct addr => Endpoint.sendDirect addr data
  | .relay relay peer => Endpoint.onRelays (Relays.sendOnRelay relay peer data) false
  | .oob relay peer _ => Endpoint.onRelays (Relays.sendOob relay peer data) false

/-- Check if a packet on `route` tells us nothing new. In a transfer, that's almost every packet. -/
private def isNoted {r : EndpointRole} (endpoint : EndpointId r) (peer : PublicKey β r.toKeyRole)
    (route : Route β r) : Quiet β σ cap Bool := do
  let .direct addr := route | return false
  let now ← Handler.now
  return ((← get).getEndpoint? endpoint).any (·.isNoted peer addr now)

private def authRoute {r : EndpointRole} (peer : PublicKey β r.toKeyRole) (route : Route β r) :
    Endpoint.M β σ r.toBoxRole cap (Option Transport) :=
  match route with
  | .direct addr => Endpoint.authDirect peer addr
  | .relay relay _ => Endpoint.authRelay peer relay
  | .oob relay _ _ => Endpoint.authOob peer relay

/-- Get all routes that may reach `peer`. `Endpoint.send` uses the first one for data. -/
private def routesTo {r : EndpointRole} (p : Endpoint β σ r.toBoxRole cap)
    (peer : PublicKey β r.toKeyRole) (now : Time) : Array (Route β r) :=
  let direct := if p.udp then (p.peerAddr peer now).toArray.map Route.direct else #[]
  let relayed := (p.relays.onlineAt peer).map (Route.relay · peer)
  if p.isDirectActive peer now then direct ++ relayed else relayed ++ direct

private def callNet : {α : Type} → NetOp β α → Quiet β σ cap α
  | _, .addSharedRelay relay => do
    let c ← get
    if (c.ownAddr? relay).isNone && c.nodeEndpoint.any (c.canUseRelay · relay) then
      discard <| runEndpointCall nodeEndpointId
        (Endpoint.onRelays (Relays.addSharedRelay relay) false)
  | _, .sharedRelays => do
    checkNodeDirty
    return (← get).sharedConnected
  | _, .selfAddr => do
    let addr := (← get).dht.selfAddr (← Handler.now)
    checkDhtDiff (addr != (← get).lastSelfAddr)
    return addr
  | _, .dhtReach => do
    let reach := (← get).dht.reach (← Handler.now)
    checkDhtDiff (reach != (← get).lastDhtReach)
    return reach
  | _, .nodeId => return (← get).nodePub
  | _, .closeNodes max => do
    return (← get).dht.closeNodes (← Handler.now) max
  | _, .randomNodes => do
    let nodes := (← get).dht.randomNodes (← Handler.now)
    checkDhtDiff (nodes != (← get).lastRandomNodes)
    return nodes
  | _, .lanAddrs => do
    return (← get).dht.lanAddrs (← Handler.now)
  | _, .closest target toLan => do
    return (← get).dht.closest (← Handler.now) target toLan
  | _, .sendDatagram to data => do
    let to := to.unmap
    let c ← get
    if c.cfg.udp && (c.cfg.ipv6 || to.ip.isV4) then
      Handler.askDirect (.send to data)
      return true
    return false
  | _, .askNode node target => do
    if (← get).cfg.udp then
      let (_, _, dirty) ← runDhtRaw (Dht.ask node target)
      checkDhtDiff dirty
  | _, .routeDhtRequest to body => do
    if !(← get).cfg.udp then return 0
    let (n, _, dirty) ← runDhtRaw (Dht.routeTo to body)
    checkDhtDiff dirty
    return n
  | _, .setOnionRelaysWanted wanted => do
    let res ← runEndpointCall nodeEndpointId (Endpoint.onRelays (Relays.setOnionWanted wanted) false)
    return res.getD #[]
  | _, .sendOnion relay nonce hop => do
    let res ← runEndpointCall nodeEndpointId (Endpoint.onRelays (Relays.sendOnion relay nonce hop) false)
    return res.getD false

private def callEndpoint : {r : EndpointRole} → {α : Type} → EndpointOp β r α → Quiet β σ cap α
  | .member, _, .openEndpoint key pub params => do
    let c ← get
    let pid : EndpointId .member := ⟨c.nextEndpointId⟩
    let endpoint : Endpoint β σ .member cap := Endpoint.new key pub params c.cfg.udp c.cfg.ipv6 c.cfg.lan
    set { c with nextEndpointId := c.nextEndpointId + 1, groupEndpoints := c.groupEndpoints.insert pid endpoint }
    lendRelays pid
    let now ← Handler.now
    let c' ← get
    let sa := c'.dht.selfAddr now
    let shared := c'.sharedConnected
    let endpointRelays := (c'.groupEndpoints.get? pid).elim #[] (·.relays.connected)
    checkDhtDiff (sa != c'.lastSelfAddr)
    checkNodeDirty
    checkGroupDirty pid
    return (pid, { selfAddr := sa, endpointRelays, sharedRelays := shared })
  | .member, _, .closeEndpoint pid => do
    discard <| runEndpointRaw pid (Endpoint.onRelays Relays.closeAll false)
    modify fun c => { c with
      groupEndpoints := c.groupEndpoints.erase pid
      dirtyGroups := c.dirtyGroups.erase pid }
  | .node, _, .addPeer endpoint peer addr => do
    if endpoint != nodeEndpointId || (← get).nodeEndpoint.isNone then return none
    let now ← Handler.now
    modify fun c => { c with dht := c.dht.addSearch now peer }
    let addr := addr.map SocketAddr.unmap
    let seed := addr <|> (← get).dht.knownAddr? now peer
    return (← runEndpointCall endpoint (Endpoint.addPeer peer seed (seed != addr))).join
  | .member, _, .addPeer endpoint peer addr => do
    return (← runEndpointCall endpoint (Endpoint.addPeer peer addr)).join
  | .node, _, .removePeer endpoint peer => do
    if endpoint != nodeEndpointId then return
    let now ← Handler.now
    discard <| runEndpointCall endpoint (Endpoint.removePeer peer)
    modify fun c => { c with dht := c.dht.removeSearch now peer }
  | .member, _, .removePeer endpoint peer => do
    discard <| runEndpointCall endpoint (Endpoint.removePeer peer)
  | _, _, .setPeerAddr endpoint peer addr replace => do
    return (← runEndpointCall endpoint (Endpoint.setPeerAddr peer addr replace false)).join
  | _, _, .peerAddr endpoint peer => do
    let now ← Handler.now
    return ((← get).getEndpoint? endpoint).bind (·.peerAddr peer now)
  | _, _, .addPeerRelay endpoint peer relay => do
    let c ← get
    if !(c.getEndpoint? endpoint).any (c.canUseRelay · relay) then return false
    let own := c.ownAddr? relay
    let relay := { relay with addr := own.getD relay.addr }
    return (← runEndpointCall endpoint
      (Endpoint.onRelays (Relays.addPeerRelay peer relay own.isSome) false)).getD false
  | .member, _, .listenOn endpoint relay => do
    let c ← get
    if (c.getEndpoint? endpoint).any (c.canUseRelay · relay) then
      discard <| runEndpointCall endpoint (Endpoint.onRelays (Relays.listenOn relay) false)
  | _, _, .send endpoint peer purpose data => do
    if purpose == .data then
      let now ← Handler.now
      if let some addr := ((← get).getEndpoint? endpoint).bind (·.directAddr? peer now) then
        Handler.askDirect (.send addr data)
        return { direct := true }
    return (← runEndpointCall endpoint (Endpoint.send peer purpose data)).getD {}
  | _, _, .sendOn endpoint route data => do
    return (← runEndpointCall endpoint (sendOnRoute route data)).getD false
  | .node, _, .authenticated endpoint peer route => do
    if ← isNoted endpoint peer route then return some .udp
    let route := (← runEndpointCall endpoint (authRoute peer route)).join
    if route == some .tcp && (← get).cfg.udp then
      let now ← Handler.now
      modify fun c => { c with dht := c.dht.addressFailed now peer nodeEndpointParams.directTimeout }
    return route
  | .member, _, .authenticated endpoint peer route => do
    if ← isNoted endpoint peer route then return some .udp
    return (← runEndpointCall endpoint (authRoute peer route)).join
  | _, _, .peerSilent endpoint peer => do
    return (← runEndpointCall endpoint (Endpoint.peerSilent peer)).getD false
  | _, _, .routes endpoint peer => do
    let now ← Handler.now
    return ((← get).getEndpoint? endpoint).elim #[] (routesTo · peer now)
  | _, _, .useRelay endpoint peer relay => do
    return (← runEndpointCall endpoint (Endpoint.useRelay peer relay)).join
  | _, _, .checkRelays endpoint peer patience => do
    discard <| runEndpointCall endpoint (Endpoint.onRelays (Relays.check peer patience) false)
  | _, _, .endpointRelays endpoint => do
    checkEndpointDirty endpoint
    return ((← get).getEndpoint? endpoint).elim #[] (·.relays.connected)

def call : {α : Type} → Op β α → Quiet β σ cap α
  | _, .inl op => callNet op
  | _, .inr (.inl op) => callEndpoint op
  | _, .inr (.inr op) => callEndpoint op

private def onStream (stream : StreamId)
    (act : {r : BoxRole} → Relays.M β σ r cap Unit) : Loud β σ cap Unit := do
  if stream.accepted then return
  match (← get).streamOwner[stream]? with
  | some none => runEndpointLoud nodeEndpointId (Endpoint.onRelays act true)
  | some (some pid) => runEndpointLoud pid (Endpoint.onRelays act true)
  | none => pure ()

def handleEvent : Io.Event β → Loud β σ cap Unit
  | .datagram source data => do
    let c ← get
    let source := source.unmap
    if !c.cfg.udp || (!c.cfg.ipv6 && !source.ip.isV4) then return
    let some type := WireBytes.byteAt? data 0 | return
    let owner := PacketType.owner type
    match owner with
    | .dht =>
      let some (packet : DhtPacket β) := Wire.decode data | return
      runDhtLoud (Dht.handlePacket source packet)
    | .lan =>
      if c.cfg.lan && source.ip.isLan then
        if let some key := (localDiscoveryCodec (β := β)).decode data then
          if key != c.nodePub then
            let now ← Handler.now
            if let some bucket := c.lanBucket.take lanBurst lanRefill now then
              modify fun c => { c with lanBucket := bucket }
              runDhtLoud (Dht.bootstrap ⟨source, key⟩ (isNamed := false))
    | .session =>
      let guess := c.nodeEndpoint.bind (·.guessByAddr source)
      Handler.tell (.datagram .session type source guess data)
    | .group | .onionRouter | .rendezvous =>
      Handler.tell (.datagram owner type source none data)
    | .unknown => pure ()
  | .accepted _ => pure ()
  | .streamData stream data => onStream stream (Relays.receive stream data)
  | .streamClosed stream => onStream stream (Relays.closed stream)
  | .streamWritable stream writable => onStream stream (Relays.setWritable stream writable)
  | .bootstrap node => do
    let node := { node with addr := node.addr.unmap }
    -- Always forward bootstrap nodes to Rendezvous, even when UDP is disabled.
    Handler.tell (.bootstrap node)
    if (← get).cfg.udp then
      runDhtLoud (Dht.bootstrap node)
  | .addRelay relay => do
    let c ← get
    if relay.key == c.nodePub then
      set { c with ownRelay := some relay.addr.unmap }
      return
    let some p := c.nodeEndpoint | return
    if !c.canUseRelay p relay then
      Handler.log .warn s!"ignoring addRelay: relay limit ({c.cfg.maxTotalRelays}) reached"
      return
    runEndpointLoud nodeEndpointId (Endpoint.onRelays (Relays.addRelay relay) true)

private def fireLayer : LayerKind → Loud β σ cap Unit
  | .notify => do
    let c ← get
    let doDht := c.dirtyDht
    let doNode := c.dirtyNode
    let groups := c.dirtyGroups.toArray
    set { c with notifyAt := none, dirtyDht := false, dirtyNode := false, dirtyGroups := {} }
    if doDht then syncDhtLoud
    if doNode then runEndpointLoud nodeEndpointId Endpoint.flushDirty
    for pid in groups do
      runEndpointLoud pid Endpoint.flushDirty
  | .lan => do
    let c ← get
    let now ← Handler.now
    let packet := (localDiscoveryCodec (β := β)).encode c.nodePub
    Handler.askDirect (.broadcast defaultLanPort packet)
    let limit := lastLanPort.toNat + 1
    let stop := min (c.lanPort.toNat + lanPortsPerInterval) limit
    for port in [c.lanPort.toNat:stop] do
      Handler.askDirect (.broadcast port.toUInt16 packet)
    let nextPort := if stop ≥ limit then defaultLanPort + 1 else stop.toUInt16
    set { c with lanPort := nextPort, nextLan := some (periodicInterval now c.cfg.lanInterval lanSlack) }

private def layerTimed : SoloTimed β σ (Io.interface β) (Event β) (Core β σ cap) LayerKind where
  deadlines := layerDeadlines
  fire := fireLayer

def handleTimer : Loud β σ cap Unit := do
  let now ← Handler.now
  layerTimed.handleTimer
  if (← get).dht.earliest.any (· ≤ now) then
    runDhtLoud Dht.handleTimer
  if ((← get).nodeEndpoint.bind (·.earliest)).any (· ≤ now) then
    runEndpointLoud nodeEndpointId Endpoint.handleTimer
  for pid in (← get).groupEndpoints.eligible now do
    if ((← get).groupEndpoints.get? pid).any (·.interval.any (·.eligible now)) then
      runEndpointLoud pid Endpoint.handleTimer

def stop : Quiet β σ cap Unit := do
  discard <| runEndpointRaw nodeEndpointId (Endpoint.onRelays Relays.closeAll false)
  for pid in (← get).groupEndpoints.keys do
    discard <| runEndpointRaw pid (Endpoint.onRelays Relays.closeAll false)

end Ops

end Core

/-- Initialise the `Overlay` layer, loading saved DHT nodes and immediately
dialling saved TCP relays when `cfg.hasNodeEndpoint` is true. -/
@[nospecialize] def init {β σ : Type} [WireBytes β] [Primitives β σ] (cfg : Config)
    (nodeHandle : BoxHandle .node) (nodePub : PublicKey β .node) (saved : Saved β := {}) :
    Handler β σ (Io.interface β) Empty Unit (State β σ) := do
  let now ← Handler.now
  let dht ← Dht.init cfg.dht nodeHandle nodePub cfg.udp cfg.ipv6
  let dht := dht.addLoaded now saved.nodes
  let nodeEndpoint : Option (Endpoint β σ .node cfg.maxRelays) :=
    if cfg.hasNodeEndpoint then
      some (Endpoint.new nodeHandle nodePub nodeEndpointParams cfg.udp cfg.ipv6 cfg.lan)
    else none
  let core : Core β σ cfg.maxRelays :=
    { cfg, nodePub, dht, nodeEndpoint
      nextLan := if cfg.udp && cfg.lan then some (Interval.at now) else none }
  let (_, core) ← Handler.runOn core do
    for info in saved.relays.items do
      let c ← get
      if !c.nodeEndpoint.any (c.canUseRelay · info) then break
      discard <| Core.runEndpointRaw nodeEndpointId
        (Endpoint.onRelays (Relays.addSavedRelay info) false)
  return { cfg, core }

private def onCore {β σ : Type} [WireBytes β] {ε α : Type}
    (act : {cap : Nat} → Handler β σ (Io.interface β) ε (Core β σ cap) α) :
    Handler β σ (Io.interface β) ε (State β σ) α := do
  let s ← get
  let now ← Handler.now
  let (a, core') ← Handler.runOn s.core act
  set { s with core := { core' with dht := core'.dht.noteTime now } }
  return a

@[nospecialize]
private def saveState {β σ : Type} [WireBytes β] (s : State β σ) (_ : UnixTime) : Saved β where
  nodes := s.core.dht.nodesToSave
  -- We have another key after a restart, so don't save our own relay.
  relays := (s.core.nodeEndpoint.elim .empty (·.relays.relaysToSave)).filter
    (·.key != s.core.nodePub)

@[nospecialize] private def stateSizes {β σ : Type} [WireBytes β] (s : State β σ) : List Size :=
  let c := s.core
  let d := c.dht
  let dht := s.cfg.dht
  let largestSearch (count : Dht.Search β → Nat) : Nat :=
    d.searches.foldl (fun n _ search => max n (count search)) 0
  let node (count : Endpoint β σ .node s.cfg.maxRelays → Nat) : Nat := c.nodeEndpoint.elim 0 count
  let groups (add : Nat → Nat → Nat) (count : Endpoint β σ .member s.cfg.maxRelays → Nat) : Nat :=
    c.groupEndpoints.foldl (fun n _ endpoint => add n (count endpoint)) 0
  let endpoints := node (fun _ => 1) + c.groupEndpoints.size
  let relayLimit (endpoints : Nat) := min (endpoints * s.cfg.maxRelays) s.cfg.maxTotalRelays
  let bounded (name : String) (count limit : Nat) (bytes : Option Nat := none) : Size :=
    { name, count, limit := some limit, bytes }
  let unbounded (name : String) (count : Nat) : Size := { name, count, limit := none }
  [ bounded "dht.routingTable" d.routingTable.size (bucketCount * dht.bucketSize)
  , unbounded "dht.searches" d.searches.size
  , bounded "dht.search.list" (largestSearch (·.list.size)) dht.searchSize
  , bounded "dht.search.toBootstrap" (largestSearch (·.toBootstrap.size)) maxSentNodes
  , bounded "dht.nodeRequests" d.nodeRequests.occupied dht.pendingSize
  , bounded "dht.pings" d.pings.occupied dht.pendingSize
  , bounded "dht.strangers" d.strangers.size dht.maxStrangers
  , bounded "dht.tableBootstrap" d.tableBootstrap.size dht.tableBootstrapSize
  , bounded "dht.loaded" d.loaded.size maxSavedNodes
  , bounded "node.relays" (node (·.relays.size)) s.cfg.maxRelays (some (node (·.relays.bufferBytes)))
  , bounded "node.relay.connections" (node (·.relays.maxPeerConnections)) maxConnectionIds
  , unbounded "node.peers" (node (·.peers.size))
  , bounded "node.peer.relays" (node (·.relays.maxPeerRelayCount)) maxPeerRelays
  , bounded "node.savedRelays" (node (·.relays.savedRelays.size)) maxSavedRelays
  , unbounded "group.endpoints" c.groupEndpoints.size
  , unbounded "group.peers" (groups (· + ·) (·.peers.size))
  , bounded "group.relays" (groups (· + ·) (·.relays.size)) (relayLimit c.groupEndpoints.size)
      (some (groups (· + ·) (·.relays.bufferBytes)))
  , bounded "group.relay.connections" (groups max (·.relays.maxPeerConnections)) maxConnectionIds
  , bounded "group.peer.relays" (groups max (·.relays.maxPeerRelayCount)) maxPeerRelays
  , bounded "streams" c.streamOwner.size (relayLimit endpoints) ]

@[nospecialize]
private def stateStatus {β σ : Type} [WireBytes β] (s : State β σ) (now : Time) : String :=
  let c := s.core
  let good := c.dht.routingTable.entries.foldl (init := 0) fun n (_, node) =>
    if node.isBad c.dht.config.timing now then n else n + 1
  let relays := c.nodeEndpoint.elim 0 (·.relays.connectedCount)
  s!"table {routingTableSize s} good {good} searches {c.dht.searches.size} relays {relays} groups {c.groupEndpoints.size}"

def wantsEvent {β : Type} [WireBytes β] : Io.Event β → Bool
  | .accepted _ => false
  | .streamData s _ | .streamClosed s | .streamWritable s _ => !s.accepted
  | _ => true

def latest {β σ : Type} [WireBytes β] (s : State β σ) : Option Time := s.core.latest
def earliest {β σ : Type} [WireBytes β] (s : State β σ) : Option Time := s.core.earliest

@[nospecialize]
private def handleCall {β σ : Type} [WireBytes β] [Primitives β σ] {α : Type} (op : Op β α) :
    Handler β σ (Io.interface β) Empty (State β σ) α :=
  onCore (Core.call op)

@[nospecialize]
private def handleEvent {β σ : Type} [WireBytes β] [Primitives β σ] (ev : Io.Event β) :
    Handler β σ (Io.interface β) (Event β) (State β σ) Unit :=
  onCore (Core.handleEvent ev)

@[nospecialize] private def handleTimer {β σ : Type} [WireBytes β] [Primitives β σ] :
    Handler β σ (Io.interface β) (Event β) (State β σ) Unit :=
  onCore Core.handleTimer

@[nospecialize] private def handleStop {β σ : Type} [WireBytes β] [Primitives β σ] :
    Handler β σ (Io.interface β) Empty (State β σ) Unit :=
  onCore Core.stop

/-- The `Overlay` layer implementation. -/
@[inline] def layer (β σ : Type) [WireBytes β] [Primitives β σ] :
    Layer β σ (interface β) (Io.interface β) (State β σ) (Saved β) where
  call := handleCall
  filter := wantsEvent
  handleEvent := handleEvent
  handleTimer := handleTimer
  stop := handleStop
  latest := latest
  earliest := earliest
  save := saveState
  sizes := stateSizes
  counts s := s.core.counts
  status := stateStatus

end Tox.Overlay
