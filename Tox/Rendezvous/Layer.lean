import Tox.Base.BoundedArray
import Tox.Base.Codec
import Tox.Base.Pending
import Tox.Base.Time
import Tox.Base.WireBytes
import Tox.Crypto.Box
import Tox.Crypto.Key
import Tox.Crypto.KeyRing
import Tox.Crypto.Primitives
import Tox.Framework.Metrics
import Tox.Framework.Program
import Tox.Framework.Timed
import Tox.Net.Address
import Tox.Overlay.Interface
import Tox.Rendezvous.Interface
import Tox.Rendezvous.Circuit
import Tox.Rendezvous.Types
import Tox.Rendezvous.Wire
import Tox.Wire.Announce
import Tox.Wire.Common
import Tox.Wire.Onion
import Tox.Wire.Packet

/-!
The `Rendezvous` layer (onion client). It announces the local identity key,
searches for watched contacts and public group members over circuits, and sends
small encrypted payloads through announce nodes.

Circuits start at a DHT node over UDP when the DHT is connected and has a usable
first hop, and otherwise at a connected TCP onion relay. All periodic work is
driven by declared `SoloTimed` and `Timed` deadlines with no polling when no
circuit can be built.
-/

namespace Tox.Rendezvous

open Crypto Framework Net Wire

private abbrev CM (β σ : Type) [WireBytes β] (cfg : Config) (gates : Gates) (ε : Type) :=
  Handler β σ (Overlay.netInterface β) ε (Core β σ cfg gates)

private abbrev SM (β σ : Type) [WireBytes β] (ε : Type) :=
  Handler β σ (Overlay.netInterface β) ε (State β σ)

/-! ### Counters, state sync, and node-list helpers -/

section CoreOps

variable {β σ : Type} [WireBytes β] [Primitives β σ] {cfg : Config} {gates : Gates}

private def recordCount {ε : Type} (type : UInt8) (bytes : Nat) (packets : Nat := 1) :
    CM β σ cfg gates ε Unit :=
  if packets == 0 then pure ()
  else
    modify fun s =>
      let prev := s.counts[type]?.getD {}
      let next : PacketCount :=
        { packets := prev.packets + packets, bytes := prev.bytes + packets * bytes }
      { s with counts := s.counts.insert type next }

private def getLookup? (s : Core β σ cfg gates) : ListId β → Option (Lookup β σ)
  | .self => none
  | .contact key => (s.contacts.get? key).map (·.lookup)
  | .group chatId => (s.groups.get? chatId).map (·.lookup)

private def modifyLookup (s : Core β σ cfg gates) (list : ListId β)
    (change : Lookup β σ → Lookup β σ) : Core β σ cfg gates :=
  match list with
  | .self => s
  | .contact key =>
    { s with contacts := s.contacts.modify key fun f => { f with lookup := change f.lookup } }
  | .group chatId =>
    { s with groups := s.groups.modify chatId fun g => { g with lookup := change g.lookup } }

private def modifyContact {ε : Type} (key : PublicKey β .identity)
    (change : Contact β σ → Contact β σ) : CM β σ cfg gates ε Unit :=
  modify fun s => { s with contacts := s.contacts.modify key change }

private def lookupExtra (s : Core β σ cfg gates) : ListId β → β
  | .group chatId => ((s.groups.get? chatId).map (·.groupData)).getD WireBytes.empty
  | .self | .contact _ => WireBytes.empty

private def furthestFirst {cap : Nat} (cfg : Config) (now : Time) (base : PublicKey β .identity)
    (nodes : BoundedArray cap (ClientNode β)) : BoundedArray cap (ClientNode β) :=
  (liveNodes cfg now nodes).sort fun x y =>
    base.compareDistance x.node.key y.node.key != .lt

private def markPinged {cap : Nat} (now : Time) (key : PublicKey β .node)
    (nodes : BoundedArray cap (ClientNode β)) : BoundedArray cap (ClientNode β) :=
  nodes.map fun n =>
    if n.node.key == key then
      { n with pingAfter := none, lastPinged := some now, pings := n.pings + 1 }
    else n

/-- Insert or update `entry` if there is room or if the node is closer than the furthest
live node. Also returns if we already had the node. -/
private def insertClientNode {cap : Nat} (cfg : Config) (now : Time)
    (base : PublicKey β .identity) (nodes : BoundedArray cap (ClientNode β))
    (entry : ClientNode β) : Option (BoundedArray cap (ClientNode β) × Bool) :=
  let key := entry.node.key
  if nodes.any (·.node.key == key) then
    let update (n : ClientNode β) : ClientNode β :=
      if n.node.key != key then n
      else
        { entry with
          added := n.added
          pingAfter := n.pingAfter
          lastPinged := n.lastPinged
          hasNodeId := n.hasNodeId && n.dataKey == entry.dataKey }
    some (nodes.map update, true)
  else
    let live := furthestFirst cfg now base nodes
    let closer := (live.get? 0).any fun n => base.compareDistance key n.node.key == .lt
    match (if live.isFull && closer then live.eraseIdx 0 else live).push entry with
    | (next, none) => some (next, false)
    | (_, some _) => none

private def syncContactReady (now : Time) (key : PublicKey β .identity) :
    CM β σ cfg gates (Event β) Unit := do
  let s ← get
  let some f := s.contacts.get? key | return
  let ready := contactCanSendData s now f
  if ready != f.dataReady then
    set { s with contacts := s.contacts.insert key { f with dataReady := ready } }
    Handler.tell (.dataReady key ready)

private def syncAllContactReady (now : Time) : CM β σ cfg gates (Event β) Unit := do
  for key in (← get).contacts.keys do
    syncContactReady now key

private def expireSelfNodes (now : Time) : CM β σ cfg gates (Event β) (Option Time) :=
  modifyGet fun s =>
    let hint := ((nodesExpiry cfg s.announceNodes.items).map (·.earliest)).filter (· ≤ now)
    (hint, { s with announceNodes := liveNodes cfg now s.announceNodes })

private def addBootstrap (node : NodeInfo β) : CM β σ cfg gates (Event β) Bool :=
  modifyGet fun s =>
    let (bootstrapNodes, added) := s.bootstrapNodes.addAll #[node]
    (added, { s with bootstrapNodes })

/-- Advance the debounced `announced` state at `now`, emitting `Event.announced`
on transitions. Returns whether contact and group backoff should reset. This only happens once after
we were offline. The nodes near our key can say that they forgot us. If this started all our
searches again, somebody who watches the keys of others would see who our contacts are. -/
private def syncAnnounced (now : Time) (unhealthyHint : Option Time := none) :
    CM β σ cfg gates (Event β) Bool := do
  let s ← get
  let delay := cfg.downDelay
  let healthy := looksConnected s now
  let wasUp := s.state.isUp
  let nextState :=
    if healthy then .up
    else
      let since := Time.min (unhealthyHint.getD now) now
      match s.state with
      | .down => .down
      | .up => if delay ≤ now.since since then .down else .falling since
      | .falling oldSince => if delay ≤ now.since oldSince then .down else .falling oldSince
  set { s with state := nextState, wasAnnounced := s.wasAnnounced || healthy }
  if nextState.isUp != wasUp then
    Handler.tell (.announced nextState.isUp)
  return healthy && !s.wasAnnounced

/-- Pull random DHT nodes from the overlay into `circuitNodes`. Returns true if any
new node was added. -/
private def pullRandomNodes {ε : Type} : CM β σ cfg gates ε Bool := do
  let nodes ← Handler.ask (Overlay.NetOp.randomNodes (β := β))
  let s ← get
  let added := nodes.any fun n => !s.circuitNodes.items.any (·.key == n.key)
  -- The DHT only knows nodes that are online. If it has enough, we don't need the old ones.
  let kept := if usesUdp s && nodes.size ≥ 2 * circuitLength then {} else s.circuitNodes
  let (circuitNodes, _) := kept.addAll nodes
  let populateBoost := s.populateBoost || (added && !s.announceNodes.isFull)
  set { s with circuitNodes, populateBoost }
  -- Ask the new node soon. In a small network, no other node may know our contacts.
  if added && s.circuitNodes.size < maxContactNodes then
    for key in s.contacts.keys do
      modifyContact key Contact.searchSoon
  return added

/-! ### Circuits and outgoing requests -/

private def circuitsOf (s : Core β σ cfg gates) (isSelf : Bool) : CircuitTable β σ :=
  if isSelf then s.selfCircuits else s.contactCircuits

private def setCircuits (s : Core β σ cfg gates) (isSelf : Bool) (table : CircuitTable β σ) :
    Core β σ cfg gates :=
  if isSelf then { s with selfCircuits := table } else { s with contactCircuits := table }

private def useCircuit {ε : Type} (use : CircuitUse) (dest : PublicKey β .node)
    (number : Option UInt32) : CM β σ cfg gates ε (Option (Circuit β σ)) := do
  let s ← get
  let isSelf := use == .announce
  let (firstHops, table, circuit?) ←
    selectCircuit cfg use s.firstHops (circuitsOf s isSelf) (nodesForCircuits s) dest number
  modify ({ setCircuits · isSelf table with firstHops })
  return circuit?

/-- Use a new circuit through some of these nodes. -/
private def useNewCircuit {ε : Type} (through : Array (NodeInfo β)) (dest : PublicKey β .node) :
    CM β σ cfg gates ε (Option (Circuit β σ)) := do
  let s ← get
  let (firstHops, triedCircuits, circuit?) ←
    tryCircuit cfg s.firstHops s.triedCircuits (nodesForCircuits s) through dest
  modify ({ · with firstHops, triedCircuits })
  return circuit?

/-- Check if we can ask this node. -/
private def canAsk (s : Core β σ cfg gates) (n : ClientNode β) : Bool :=
  !(nodesForCircuits s).isOnlyStart cfg n.node.key

private def sendOnCircuit {ε : Type} (circuit : Circuit β σ) (dest : SocketAddr) (query : OnionQuery β) :
    CM β σ cfg gates ε Bool := do
  let s ← get
  match ← sendQueryOnCircuit s.nodeHandle s.nodePub circuit dest query with
  | some sz =>
    recordCount query.kind sz
    return true
  | none => return false

/-- Send an announce request to `node` for `list`. Uses `0x83` when `extra` is
empty and `0x87` when `extra` is non-empty. With `through`, it takes a new circuit through some of
these nodes. -/
private def sendAnnounce {ε : Type} (list : ListId β) (node : NodeInfo β)
    (cookie : Option (Tag32 β)) (circuitNum : Option UInt32)
    (through : Option (Array (NodeInfo β)) := none) : CM β σ cfg gates ε Bool := do
  let lookup := getLookup? (← get) list
  let use := lookup.elim .announce (CircuitUse.lookup ·.hop)
  let circuit? ←
    match through with
    | some nodes => useNewCircuit nodes node.key
    | none => useCircuit use node.key circuitNum
  let some circuit := circuit? | return false
  let now ← Handler.now
  let s ← get
  let shared := lookup.bind (·.search.shared node.key)
  let (id, pending) := s.pending.add now (← Handler.randU64) ⟨list, node, circuit.number, shared⟩
  let tag := cookie.getD Tag32.zero
  let (version, req) : AnnounceVersion × AnnounceRequest β ←
    match list with
    | .self =>
      let query : AnnounceQuery β := ⟨tag, s.idPub, s.dataPub, id.value, WireBytes.empty⟩
      let some (nonce, sealed) ← Handler.keySeal s.idHandle node.key query | return false
      pure (.old, ⟨nonce, s.idPub, sealed⟩)
    | _ =>
      let some lk := lookup | return false
      let extra := lookupExtra s list
      if WireBytes.size extra > maxPublicAnnounceSize then return false
      let some shared := shared | return false
      let query : AnnounceQuery β := ⟨tag, lk.target, PublicKey.zero .data, id.value, extra⟩
      let (nonce, sealed) ← Handler.sealShared shared query
      pure (if WireBytes.isEmpty extra then .old else .current, ⟨nonce, lk.search.publicKey, sealed⟩)
  let ok ← sendOnCircuit circuit node.addr (.announce version req)
  -- Nodes behind a router only answer nodes that they know. Don't count those that never answered.
  let counts := list == .self && (cookie.isSome || s.announceNodes.isEmpty)
  if ok then
    let hop := hopOf (circuit.number.toNat % maxCircuits)
    modify fun s =>
      { s with
        pending
        search := if counts then s.search.expectAnswer now else s.search
        firstHops := s.firstHops.modify hop (·.expectAnswer cfg now circuit.number) }
  return ok

/-- Send `body` to `peer` through its announce nodes when quorum holds and a
circuit can be built. Returns the count of packets accepted by the overlay. -/
private def sendDataImpl {ε : Type} (peer : PublicKey β .identity) (body : RequestBody β)
    (wants : ClientNode β → Bool := fun _ => true) : CM β σ cfg gates ε Nat := do
  let innerPlain : β := Wire.encode body
  if WireBytes.size innerPlain > maxOnionDataPlain then return 0
  let now ← Handler.now
  let s ← get
  let some f := s.contacts.get? peer | return 0
  if !contactCanSendData s now f then return 0
  let targets := (liveNodes cfg now f.lookup.nodes).items.filterMap fun n =>
    if n.stored == .no || !wants n then none else n.dataKey.map (n.node, ·)
  if targets.isEmpty then return 0
  let wrapOuter (innerCipher : β) : β :=
    Wire.encode (⟨s.idPub, ⟨innerCipher⟩⟩ : ContactData β)
  let some (nonce, boxes) ←
    Handler.keySealOnionData s.idHandle peer innerPlain wrapOuter (targets.map (·.2))
    | return 0
  let mut sent := 0
  for i in [0:targets.size] do
    let some (node, _) := targets[i]? | continue
    let some (some (ephPub, outerCipher)) := boxes[i]? | continue
    let some circuit ← useCircuit (.lookup f.lookup.hop) node.key none | continue
    let req : DataRequest β := ⟨peer, nonce, ephPub, outerCipher⟩
    if ← sendOnCircuit circuit node.addr (.data req) then
      sent := sent + 1
  return sent

/-- Build a `NodeIdAnnounce` payload for `peer` with a strictly increasing
Unix-time replay counter, connected TCP relays, and nearest DHT nodes. If `isCopy`
is set, we use the last counter again, and the peer ignores the second packet. -/
private def buildNodeIdBody {ε : Type} (peer : PublicKey β .identity) (isCopy : Bool := false) :
    CM β σ cfg gates ε (Option (RequestBody β)) := do
  let s ← get
  let some f := s.contacts.get? peer | return none
  let unix := (← Handler.unix).toUInt64
  let last := f.lastSentNoReplay
  -- Don't wrap after the largest value.
  let noReplay := if isCopy then last else if last < unix then unix else max last (last + 1)
  modifyContact peer ({ · with lastSentNoReplay := noReplay })
  let first ← Handler.randBelow s.relays.size
  let rotated := s.relays.extract first s.relays.size ++ s.relays.extract 0 first
  let relays := rotated.extract 0 (maxSentNodes / 2)
  let close ← Handler.ask (Overlay.NetOp.closeNodes (maxSentNodes - relays.size))
  let nodes := relays.map AnyNode.ofTcp ++ close.map AnyNode.ofUdp
  let announce : NodeIdAnnounce β := ⟨noReplay, s.nodePub, .truncate nodes⟩
  return some ⟨nodeIdDataId, Wire.encode announce⟩

private def sendNodeIdOverDht {ε : Type} (peer : PublicKey β .identity) :
    CM β σ cfg gates ε Nat := do
  let s ← get
  let some f := s.contacts.get? peer | return 0
  let some nodeId := f.nodeId | return 0
  if !s.reach.connected then return 0
  let some body ← buildNodeIdBody peer | return 0
  let some (nonce, sealed) ← Handler.keySeal s.idHandle peer body | return 0
  let req : ContactDataRequest β := ⟨s.idPub, nonce, sealed⟩
  let sent ← Handler.ask (Overlay.NetOp.routeDhtRequest nodeId ⟨nodeIdDataId, Wire.encode req⟩)
  recordCount nodeIdDataId (1 + WireBytes.size body.data) sent
  return sent

/-! ### Incoming responses and contact data -/

/-- Insert or update a responding node in `list`. Returns `false` only when the
status is invalid for `list` (`.announced` on a contact or group lookup). -/
private def addToList (list : ListId β) (node : NodeInfo β) (status : AnnounceStatus β)
    (circuit : Option UInt32) : CM β σ cfg gates (Event β) Bool := do
  let now ← Handler.now
  let s ← get
  let (stored, cookie, dataKey) : Stored × Tag32 β × Option (PublicKey β .data) :=
    match status with
    | .absent p => (.no, p, none)
    | .announced p => (.announced, p, none)
    | .found k =>
      if list == .self && k != s.dataPub then (.no, ⟨k.bytes⟩, none)
      else (.found, Tag32.zero, some k)
  if list != .self && stored == .announced then return false
  let entry (askAfter : Duration) : ClientNode β :=
    { node, cookie, dataKey, stored, added := now, pingAfter := some (now + askAfter), circuit }
  let inserted : Option (Core β σ cfg gates × Bool) := do
    match list with
    | .self =>
      let (announceNodes, known) ←
        insertClientNode cfg now s.idPub s.announceNodes (entry newNodeDelay)
      -- If a node forgot us, others may have as well. Ask them soon.
      let forgot := stored == .no && s.announceNodes.any fun n =>
        n.node.key == node.key && n.stored != .no
      let announceNodes :=
        if forgot then announceNodes.map ({ · with added := now }) else announceNodes
      some ({ s with announceNodes }, known)
    | _ =>
      let lk ← getLookup? s list
      let (nodes, known) ←
        insertClientNode cfg now lk.target lk.nodes (entry (lookupSpacing cfg lk))
      some (modifyLookup s list ({ · with nodes }), known)
  let some (s, known) := inserted | return true
  -- Anybody can run nodes close to our key. We only use them for circuits if we have no others.
  set (if usesUdp s then s else { s with circuitNodes := (s.circuitNodes.addAll #[node]).1 })
  if list == .self && !known && stored == .no then
    if ← sendAnnounce .self node (some cookie) circuit then
      modify fun s =>
        let announceNodes := liveNodes cfg now (markPinged now node.key s.announceNodes)
        { s with announceNodes, lastAnnounce := some now }
  return true

/-- Check whether the node `key` could enter `nodes`, so that it's worth a query. -/
private def wantsNode {cap : Nat} (cfg : Config) (now : Time) (base : PublicKey β .identity)
    (nodes : BoundedArray cap (ClientNode β)) (key : PublicKey β .node) : Bool :=
  let live := furthestFirst cfg now base nodes
  let closer (i : Nat) := (live.get? i).any fun n => base.compareDistance key n.node.key == .lt
  !nodes.any (·.node.key == key) && (!live.isFull || closer 0 || closer 1)

/-- Reserve time for requests that we send for a contact. Returns when to send the first one. -/
private def reserve {ε : Type} (requests : Nat) (now : Time) : CM β σ cfg gates ε Time :=
  modifyGet fun s =>
    let start := Time.max now s.nextRequest
    (start, { s with nextRequest := start + requestSpacing * requests })

/-- Query candidate nodes returned in an announce response when they could enter
`list`. Allows LAN addresses only when the authenticated responder (`responder`)
is itself on the LAN and the outer transport source (if UDP) is also on the LAN. -/
private def pingNodes (list : ListId β) (candidates : Array (NodeInfo β))
    (responder : SocketAddr) (source : Option SocketAddr) : CM β σ cfg gates (Event β) Unit := do
  let now ← Handler.now
  let acceptLan := responder.ip.isLan && source.all (·.ip.isLan)
  for node in candidates do
    if !node.addr.isRoutable acceptLan then continue
    let s ← get
    -- Don't ask ourselves. If there are only two of us, only we know where the other one is.
    if node.key == s.nodePub
        && (list matches .self || (nodesForCircuits s).working.size ≥ circuitLength) then
      continue
    match list with
    | .self =>
      if !wantsNode cfg now s.idPub s.announceNodes node.key then continue
      let some recent := s.recent.allow cfg.minPingTime now node.key | continue
      set { s with recent }
    | _ =>
      let some lk := getLookup? s list | continue
      if !wantsNode cfg now lk.target lk.nodes node.key then continue
      let some recent := lk.recent.allow cfg.minPingTime now node.key | continue
      set (modifyLookup s list ({ · with recent }))
    if ← sendAnnounce list node none none then
      if list matches .contact _ then discard <| reserve 1 now

private def applyNodeId (sender : PublicKey β .identity) (announce : NodeIdAnnounce β) :
    CM β σ cfg gates (Event β) Unit := do
  let s ← get
  -- Only watched contacts accept node ID announcements, never group searches.
  let some f := s.contacts.get? sender | return
  if announce.key == s.nodePub then return
  if announce.noReplay ≤ f.lastNoReplay then return
  Handler.tell (.nodeId sender announce.key)
  let allowLan := !s.reach.beyondLan
  for node in announce.nodes.items do
    match node.transport with
    | .udp =>
      if node.addr.isRoutable allowLan then
        Handler.ask (Overlay.NetOp.askNode node.toNodeInfo announce.key)
    | .tcp => Handler.tell (.relay sender node.toNodeInfo)
  modifyContact sender fun f =>
    -- Search for the contact again. It can need our node ID to connect to us.
    let f := if !f.online && f.nodeId != some announce.key then f.searchSoon else f
    { f with
      lastNoReplay := announce.noReplay
      nodeId := some announce.key
      nodeIdDhtFail := if f.nodeId == some announce.key then f.nodeIdDhtFail else none }

private def handleData (sender : PublicKey β .identity) (body : RequestBody β) :
    CM β σ cfg gates (Event β) Unit := do
  if body.id == nodeIdDataId then
    let some announce := Wire.decode (α := NodeIdAnnounce β) body.data | return
    applyNodeId sender announce
  else
    Handler.tell (.data sender body)

private def handleDhtRequest (sender : PublicKey β .node) (body : RequestBody β) :
    CM β σ cfg gates (Event β) Unit := do
  if body.id != nodeIdDataId then return
  let sz := WireBytes.size body.data
  if sz < minContactDataRequestSize || sz > maxContactDataRequestSize then return
  let some req := Wire.decode (α := ContactDataRequest β) body.data | return
  let s ← get
  if req.sender == s.idPub then return
  let some inner ← Handler.keyOpen s.idHandle req.sender req.nonce req.payload | return
  if inner.id != nodeIdDataId then return
  let some announce := Wire.decode (α := NodeIdAnnounce β) inner.data | return
  if announce.key != sender then return
  recordCount nodeIdDataId (1 + WireBytes.size inner.data)
  applyNodeId req.sender announce

private def openAnnounce {v : AnnounceVersion} [Wire β (AnnounceAnswer β v) .toEnd]
    (s : Core β σ cfg gates) (sent : Sent β σ) (nonce : Nonce β)
    (payload : Sealed β (AnnounceAnswer β v)) :
    CM β σ cfg gates (Event β) (Option (AnnounceAnswer β v)) :=
  match sent.shared with
  | none => Handler.keyOpen s.idHandle sent.node.key nonce payload
  | some shared => pure (payload.open shared nonce)

private def handleAnnounceResponse {v : AnnounceVersion} [Wire β (AnnounceAnswer β v) .toEnd]
    (source : Option SocketAddr) (type : UInt8) (rawSize : Nat)
    (r : AnnounceResponse β v) : CM β σ cfg gates (Event β) (Option (ListId β)) := do
  let now ← Handler.now
  let s ← get
  let reqId : RequestId := ⟨r.transactionId⟩
  -- Peek before decrypting so forged responses cannot erase a live request.
  let some sent := s.pending.peek? now reqId | return none
  let some answer ← openAnnounce s sent r.nonce r.payload | return none
  modify fun s => { s with pending := s.pending.erase reqId }
  recordCount type rawSize
  let isSelf := sent.list == .self
  let circuit? ← modifyGet fun s =>
    let (firstHops, table, circuitNodes, used) :=
      markCircuitWorked cfg now s.firstHops (circuitsOf s isSelf) s.triedCircuits s.circuitNodes
        sent.circuit
    (used, { setCircuits s isSelf table with
      firstHops
      search := .found
      circuitNodes := if usesUdp s then s.circuitNodes else circuitNodes })
  if !(← addToList sent.list sent.node answer.status circuit?) then return some sent.list
  pingNodes sent.list answer.nodes.items sent.node.addr source
  if !WireBytes.isEmpty answer.extra then
    let some announces := GroupAnnounce.listCodec.decode answer.extra | return some sent.list
    if let .group chatId := sent.list then
      let valid := announces.filter (·.valid)
      if !valid.isEmpty then
        Handler.tell (.groupAnnounces chatId valid)
  return some sent.list

private def handleDeliveryBytes (source : Option SocketAddr) (data : β) :
    CM β σ cfg gates (Event β) (Option (ListId β)) := do
  let sz := WireBytes.size data
  let some delivery := Wire.decode (α := OnionDelivery β) data | return none
  match delivery with
  | .announceOld r =>
    if sz < announceResponseMinSize || sz > maxAnnounceResponseOldSize then return none
    handleAnnounceResponse source PacketType.announceResponseOld sz r
  | .announce r =>
    if sz < announceResponseMinSize + 1 || sz > maxAnnounceResponseSize then return none
    handleAnnounceResponse source PacketType.announceResponse sz r
  | .data r =>
    if sz ≤ dataResponseMinSize + dataInResponseMinSize || sz > maxDataResponseSize then return none
    let s ← get
    let some outer := s.dataSecret.shared r.key | return none
    let some fd := (⟨r.payload⟩ : Sealed β (ContactData β)).open outer r.nonce | return none
    if fd.sender == s.idPub then return none
    let some body ← Handler.keyOpen s.idHandle fd.sender r.nonce fd.payload | return none
    recordCount PacketType.onionDataResponse sz
    handleData fd.sender body
    return none

/-! ### Periodic self announce and lookup steps -/

private def populateRandom {ε : Type} (list : ListId β)
    (nodes : Array (NodeInfo β)) (draws : Nat)
    (alreadyAsked : Array (PublicKey β .node)) : CM β σ cfg gates ε Unit := do
  let mut asked := alreadyAsked
  for _ in [0:draws] do
    let some node := nodes[← Handler.randBelow nodes.size]? | continue
    if asked.contains node.key then continue
    asked := asked.push node.key
    let _ ← sendAnnounce list node none none

/-- Pick this many different nodes at random, or all of them in a random order. -/
private def pickNodes {ε : Type} (count : Nat) (nodes : Array (NodeInfo β)) :
    CM β σ cfg gates ε (Array (NodeInfo β)) := do
  let mut left := nodes
  let mut picked := #[]
  for _ in [0:min count nodes.size] do
    let i ← Handler.randBelow left.size
    let some node := left[i]? | continue
    picked := picked.push node
    left := left.eraseIdxIfInBounds i
  return picked

/-- Look for a circuit that works. Any node that hasn't answered yet can be gone, so each request
needs as few of them as possible. -/
private def lookForCircuit (now : Time) : CM β σ cfg gates (Event β) Unit := do
  modify fun s => { s with search := s.search.asked now }
  let nodes := nodesForCircuits (← get)
  let missing := if nodes.unknown.isEmpty then 0 else max 1 (circuitLength - nodes.working.size)
  let unknown ← pickNodes (missing * requestsAtOnce) nodes.unknown
  let mut asked : Array (PublicKey β .node) := #[]
  for i in [0:requestsAtOnce] do
    let others := (Array.range missing).filterMap fun k =>
      unknown[(i * missing + k) % unknown.size]?
    let through := nodes.working ++ others
    -- We ask an unknown node, because our relays know our address. It can also be on the circuit.
    for node in others ++ (← pickNodes nodes.working.size nodes.working) do
      if asked.contains node.key then continue
      if ← sendAnnounce .self node none none (through := some through) then
        asked := asked.push node.key
        break

/-- All nodes may be gone. They have to answer again before we rely on them. -/
private def doubtNodes {cfg : Config} {gates : Gates} (s : Core β σ cfg gates) :
    Core β σ cfg gates :=
  { s with
    search := .looking
    announceNodes := .empty, selfCircuits := .empty, contactCircuits := .empty
    circuitNodes := {}, oldNodes := (s.oldNodes.addAll s.circuitNodes.items.items).1 }

/-- Ask the nodes near our key to store us, when it's their turn. -/
private def announceToNodes (now : Time) : CM β σ cfg gates (Event β) Unit := do
  modify fun s =>
    { s with
      announceNodes := (liveNodes cfg now s.announceNodes).filter (canAsk s)
      lastAnnounceFail := keepActiveFail cfg now s.lastAnnounceFail }
  let keys := (← get).announceNodes.items.map (·.node.key)
  let mut failed := false
  for key in keys do
    let s ← get
    let some node := s.announceNodes.find? (·.node.key == key) | continue
    if !(selfNodeDue s node).any (·.eligible now) then continue
    let lastChance :=
      node.pings + 1 == cfg.nodeMaxPings && cfg.timeToStable ≤ now.since node.added
    let sent ← sendAnnounce .self node.node (some node.cookie)
      (if lastChance then none else node.circuit)
    if sent then
      modify fun s =>
        { s with
          announceNodes := markPinged now key s.announceNodes
          lastAnnounce := some now }
    else
      failed := true
  -- Prune any node that expired immediately (for example if `nodeTimeout` is zero).
  modify fun s => { s with announceNodes := liveNodes cfg now s.announceNodes }
  let s ← get
  let full := s.announceNodes.isFull
  if full || (selfPopulateDue s).any (·.eligible now) then
    modify ({ · with lastPopulated := some now, populateBoost := false })
    if !full then
      populateRandom .self (nodesForCircuits s).toAsk (maxAnnounceNodes / 2) keys
  -- A failed send, or a zero-timeout circuit expiring mid-pass and re-arming an
  -- earlier node at `now`, backs off until `now + cfg.announceNew.positive`.
  let s ← get
  if failed || s.announceNodes.any fun n => (selfNodeDue s n).any (·.eligible now) then
    modify fun s => { s with lastAnnounceFail := some now }

private def doAnnounce (now : Time) : CM β σ cfg gates (Event β) Unit := do
  let s ← get
  if !(announceDue s).any (·.eligible now) then return
  let isSilent := s.search.isFound && (s.search.nextLook cfg now).any (· ≤ now)
  if s.search.isFound && !isSilent then
    announceToNodes now
  else
    if isSilent then
      modify doubtNodes
      if s.reach.connected then discard pullRandomNodes
    lookForCircuit now

/-- Number of random nodes that we ask for a contact or group at once. -/
private def populateDraws (nodes : Array (NodeInfo β)) : Nat :=
  min nodes.size (maxCircuitNodes / 4)

/-- Number of requests in the next `runLookup`. -/
private def lookupRequests (s : Core β σ cfg gates) (lk : Lookup β σ) (now : Time) : Nat :=
  let isDue (due : Option Interval) : Bool := due.any (·.eligible now)
  (lk.nodes.filter fun n => isDue (lookupNodeDue cfg lk n)).size
    + if isDue (lookupPopulateDue cfg lk) then populateDraws (nodesForCircuits s).toAsk else 0

/-- Run one lookup step for a contact or group. -/
private def runLookup {ε : Type} (list : ListId β) (now : Time) : CM β σ cfg gates ε Unit := do
  if list matches .contact _ then
    modify fun s => modifyLookup s list
      ({ · with longest := longestContactInterval s.contacts.size })
    if (getLookup? (← get) list).any (searchKeyLifetime ≤ now.since ·.searchSince) then
      let search ← Handler.randSecret .identity
      modify (modifyLookup · list ({ · with search, searchSince := now }))
  let s ← get
  let some start := getLookup? s list | return
  let mut lk :=
    { start with
      nodes := (liveNodes cfg now start.nodes).filter (canAsk s)
      lastFail := keepActiveFail cfg now start.lastFail
      turn := none }
  let mut pinged : Array (PublicKey β .node) := #[]
  let mut failed := false
  for key in lk.nodes.items.map (·.node.key) do
    let some node := lk.nodes.find? (·.node.key == key) | continue
    if !(lookupNodeDue cfg lk node).any (·.eligible now) then continue
    if ← sendAnnounce list node.node none none then
      pinged := pinged.push key
      let pings := (lk.pings + 1) % (maxContactNodes / 2)
      lk :=
        { lk with
          nodes := markPinged now key lk.nodes
          lastPinged := some now
          pings
          runCount := if pings == 0 then min maxRunCount (lk.runCount + 1) else lk.runCount }
    else
      failed := true
  -- We only wait if we can't ask anybody. One node must not stop the search.
  if failed && pinged.isEmpty then
    lk := { lk with lastFail := some now }
  lk := { lk with nodes := liveNodes cfg now lk.nodes }
  if lk.nodes.isFull then
    if lk.runCount > 5 then
      lk := { lk with lastPopulated := some now }
  else if (lookupPopulateDue cfg lk).any (·.eligible now) then
    lk := { lk with lastPopulated := some now }
    let nodes := (nodesForCircuits (← get)).toAsk
    populateRandom list nodes (populateDraws nodes) pinged
  let next := lk
  modify fun s => modifyLookup s list fun _ => next

/-- Drop the nodes of a contact or group that didn't answer. -/
private def expireLookup {ε : Type} (list : ListId β) (now : Time) : CM β σ cfg gates ε Unit :=
  modify fun s => modifyLookup s list fun lk => { lk with nodes := liveNodes cfg now lk.nodes }

/-! ### Declared member timers -/

private def contactTimed (cfg : Config) (gates : Gates) :
    Timed β σ (Overlay.netInterface β) (Event β) (Core β σ cfg gates)
      (PublicKey β .identity) (Contact β σ) ContactKind where
  deadlines := contactDeadlines cfg gates
  fire key kind := do
    let now ← Handler.now
    match kind with
    | .expiry =>
      expireLookup (.contact key) now
      syncContactReady now key
    | .lookup =>
      let s ← get
      let some f := s.contacts.get? key | return
      if f.lookup.turn.isNone then
        let start ← reserve (lookupRequests s f.lookup now) now
        if now < start then
          modifyContact key fun f => { f with lookup.turn := some start }
          return
      runLookup (.contact key) now
      syncContactReady now key
    | .nodeIdOnion =>
      let some f := (← get).contacts.get? key | return
      let toAll := nextNodeIdOnion cfg f ≤ now
      let sent ←
        match ← buildNodeIdBody key (isCopy := !toAll) with
        | some body => sendDataImpl key body fun n => toAll || !n.hasNodeId
        | none => pure 0
      modifyContact key fun f =>
        if sent == 0 then { f with lastNodeIdOnionFail := some now }
        else
          let nodes := f.lookup.nodes.map fun n => { n with hasNodeId := n.dataKey.isSome }
          let f := { f with lookup := { f.lookup with nodes }, lastNodeIdOnionFail := none }
          if !toAll then f
          else
            { f with
              lastNodeIdOnion := some now
              nodeIdTries := min maxNodeIdTries (f.nodeIdTries + 1) }
    | .nodeIdDht =>
      let sent ← sendNodeIdOverDht key
      modifyContact key fun f =>
        if sent ≥ 1 then
          { f with
            lastNodeIdDht := some now
            nodeIdDhtFail := none
            nodeIdDhtTries := min maxNodeIdTries (f.nodeIdDhtTries + 1) }
        else
          let exp := f.nodeIdDhtFail.elim 0 fun (_, prev) => min 4 (prev + 1)
          { f with nodeIdDhtFail := some (now, exp) }

private def groupTimed (cfg : Config) (gates : Gates) :
    Timed β σ (Overlay.netInterface β) (Event β) (Core β σ cfg gates)
      (SignPublicKey β .group) (GroupSearch β σ) GroupKind where
  deadlines := groupDeadlines cfg gates
  fire chatId
    | .expiry => do expireLookup (.group chatId) (← Handler.now)
    | .lookup => do runLookup (.group chatId) (← Handler.now)

/-! ### Core call handler -/

private def handleCoreCall : {α : Type} → Op β α → CM β σ cfg gates Empty α
  | _, .watch key => do
    let now ← Handler.now
    let s ← get
    match s.contacts.get? key with
    | some f =>
      let ready := contactCanSendData s now f
      if ready != f.dataReady then
        set { s with contacts := s.contacts.insert key { f with dataReady := ready } }
      return ready
    | none =>
      let search ← Handler.randSecret .identity
      let hop ← Handler.randBelow firstHopCount
      let f : Contact β σ :=
        { lookup := { target := key, search, searchSince := now, hop, startedAt := now } }
      set { s with contacts := s.contacts.insert key f }
      return false
  | _, .unwatch key =>
    modify fun s =>
      { s with
        contacts := s.contacts.erase key
        pending := s.pending.remove (·.list == .contact key) }
  | _, .setNodeId key node =>
    modifyContact key fun f =>
      if f.nodeId == some node then f else { f with nodeId := some node, nodeIdDhtFail := none }
  | _, .clearNodeId key =>
    modifyContact key ({ · with nodeId := none, lastNodeIdDht := none, nodeIdDhtFail := none })
  | _, .setOnline key online =>
    modifyContact key fun f =>
      if online then { f with online := true }
      else
        { f with
          online := false
          lastNoReplay := 0
          lastNodeIdOnionFail := none
          nodeIdDhtFail := none
          -- There is no hurry, because the contact looks for us when it comes back.
          nodeIdTries := maxNodeIdTries
          nodeIdDhtTries := maxNodeIdTries
          lookup := resetLookupBackoff f.lookup }
  | _, .sendData key body =>
    sendDataImpl key body
  | _, .isAnnounced =>
    return (← get).state.isUp
  | _, .searchGroup chatId announce => do
    let now ← Handler.now
    let newData : β := match announce with | some a => Wire.encode a | none => WireBytes.empty
    let s ← get
    let canPrompt := gates.searching
    match s.groups.get? chatId with
    | none =>
      -- All members must ask the same nodes. Otherwise, they can't find each other.
      let target : PublicKey β .identity := ⟨chatId.bytes⟩
      let search ← Handler.randSecret .identity
      let hop ← Handler.randBelow firstHopCount
      let lookup : Lookup β σ :=
        { target, search, searchSince := now, hop, startedAt := now
          longest := groupLookupInterval }
      let g : GroupSearch β σ := { lookup, groupData := newData }
      set { s with groups := s.groups.insert chatId g }
      if !WireBytes.isEmpty newData && canPrompt then
        runLookup (.group chatId) now
    | some g =>
      if newData == g.groupData then return
      if WireBytes.isEmpty newData then
        set { s with groups := s.groups.insert chatId { g with groupData := WireBytes.empty } }
      else
        let nodes := g.lookup.nodes.map fun n =>
          if n.pings < cfg.nodeMaxPings then { n with pingAfter := none, lastPinged := none }
          else n
        let lk :=
          { resetLookupBackoff g.lookup with
            startedAt := now
            nodes
            lastPopulated := none
            lastPinged := none }
        set { s with groups := s.groups.insert chatId { g with lookup := lk, groupData := newData } }
        if canPrompt then
          runLookup (.group chatId) now
  | _, .stopGroup chatId =>
    modify fun s => { s with groups := s.groups.erase chatId }

end CoreOps

/-! ### Layer-wide timers and entry points -/

section StateOps

variable {β σ : Type} [WireBytes β] [Primitives β σ]

private def onCore {ε α : Type}
    (act : {cfg : Config} → {gates : Gates} → CM β σ cfg gates ε α) : SM β σ ε α := do
  let s ← get
  let (a, core') ← Handler.runOn s.core act
  set { s with core := core' }
  return a

private def rekeyFamily {k μ κ : Type} [Ord k] {d₁ d₂ : Deadlines μ κ}
    (f : TimerQueue k μ d₁) (change : μ → μ) : TimerQueue k μ d₂ :=
  f.foldl (fun acc key m => acc.insert key (change m)) .empty

private def rekeyCore {cfg : Config} {g₁ : Gates} (c : Core β σ cfg g₁)
    (g₂ : Gates) (resetBackoff : Bool) : Core β σ cfg g₂ :=
  let mapF := if resetBackoff then Contact.searchSoon else id
  let mapG := if resetBackoff then fun (g : GroupSearch β σ) =>
    { g with lookup := resetLookupBackoff g.lookup } else id
  { c with
    contacts := rekeyFamily c.contacts mapF
    groups := rekeyFamily c.groups mapG }

/-- We're offline, and may come back in another network. -/
private def forgetNetwork {cfg : Config} {gates : Gates} (s : Core β σ cfg gates) :
    Core β σ cfg gates :=
  { doubtNodes s with firstHops := .empty, wasAnnounced := false }

/-- Reconcile the `announced` state and `Gates`. Re-indexes the contact and group families only when
a global gate changes or backoff resets; a normal packet touches at most one contact in
`O(log n)`. -/
private def syncAfter (now : Time) (touched : Option (ListId β) := none)
    (unhealthyHint : Option Time := none) : SM β σ (Event β) Unit := do
  if !canBuildCircuit (← get).core then onCore (modify forgetNetwork)
  let reset ← onCore (syncAnnounced now unhealthyHint)
  let s ← get
  let cur := gatesOf s.core
  let canBuildChanged := cur.canBuild != s.gates.canBuild
  if cur != s.gates || reset then
    set { s with gates := cur, core := rekeyCore s.core cur reset }
  if canBuildChanged then
    onCore (syncAllContactReady now)
  else if let some (.contact key) := touched then
    onCore (syncContactReady now key)

def soloTimed : SoloTimed β σ (Overlay.netInterface β) (Event β) (State β σ) SoloKind where
  deadlines := soloDeadlines
  fire
    | .selfExpiry => do
      let now ← Handler.now
      let hint ← onCore (expireSelfNodes now)
      syncAfter now none hint
    | .announce => do
      let now ← Handler.now
      onCore do
        if (← get).reach.connected then
          let _ ← pullRandomNodes
        doAnnounce now
      syncAfter now
    | .announced => do
      syncAfter (← Handler.now)

private def handleTimer : SM β σ (Event β) Unit := do
  soloTimed.handleTimer
  onCore do
    (contactTimed _ _).handleTimer (·.contacts)
    (groupTimed _ _).handleTimer (·.groups)

def wantsEvent : Overlay.Event β → Bool
  | .datagram .rendezvous ..
  | .onionResponse ..
  | .dhtRequest ..
  | .bootstrap ..
  | .sharedRelays ..
  | .dhtReach ..
  | .randomNodes .. => true
  | _ => false

private def handleEvent : Overlay.Event β → SM β σ (Event β) Unit
  | .datagram .rendezvous _ source _ data => do
    if let some touched ← onCore (handleDeliveryBytes (some source) data) then
      syncAfter (← Handler.now) (some touched)
  | .onionResponse data => do
    if let some touched ← onCore (handleDeliveryBytes none data) then
      syncAfter (← Handler.now) (some touched)
  | .dhtRequest _ sender body =>
    onCore (handleDhtRequest sender body)
  | .bootstrap node => do
    if ← onCore (addBootstrap node) then
      syncAfter (← Handler.now)
  | .sharedRelays connected onion => do
    onCore <| modify fun c => { c with relays := connected, onionRelays := onion }
    syncAfter (← Handler.now)
  | .dhtReach reach => do
    onCore do
      let c ← get
      let prevReach := c.reach
      set { c with reach }
      if prevReach.beyondLan != reach.beyondLan then
        let onion ← Handler.ask (Overlay.NetOp.setOnionRelaysWanted (!reach.beyondLan))
        modify fun c => { c with onionRelays := onion }
      if reach.connected && !prevReach.connected then
        modify forgetNetwork
        let _ ← pullRandomNodes
    syncAfter (← Handler.now)
  | .randomNodes count => do
    if count == 0 then return
    if ← onCore pullRandomNodes then
      syncAfter (← Handler.now)
  | _ => pure ()

@[nospecialize] private def layerSizes (s : State β σ) : List Size :=
  let c := s.core
  let total (count : Lookup β σ → Nat) : Nat × Nat :=
    (c.contacts.foldl (fun n _ f => n + count f.lookup) 0,
      c.groups.foldl (fun n _ g => n + count g.lookup) 0)
  let (contactNodes, groupNodes) := total (·.nodes.size)
  let (contactRecent, groupRecent) := total (·.recent.size)
  let bounded (name : String) (count limit : Nat) : Size := { name, count, limit := some limit }
  let unbounded (name : String) (count : Nat) : Size := { name, count, limit := none }
  [ bounded "announceNodes" c.announceNodes.size maxAnnounceNodes
  , bounded "selfCircuits" c.selfCircuits.size maxCircuits
  , bounded "contactCircuits" c.contactCircuits.size maxCircuits
  , bounded "triedCircuits" c.triedCircuits.size maxTriedCircuits
  , bounded "firstHops" c.firstHops.size firstHopCount
  , bounded "circuitNodes" c.circuitNodes.size maxCircuitNodes
  , bounded "oldNodes" c.oldNodes.size maxCircuitNodes
  , bounded "bootstrapNodes" c.bootstrapNodes.size maxCircuitNodes
  , unbounded "relays" c.relays.size
  , unbounded "onionRelays" c.onionRelays.size
  , bounded "pending" c.pending.occupied maxPending
  , bounded "recent" c.recent.size maxRecentlyPinged
  , unbounded "contacts" c.contacts.size
  , bounded "contactNodes" contactNodes (c.contacts.size * maxContactNodes)
  , bounded "contactRecent" contactRecent (c.contacts.size * maxRecentlyPinged)
  , unbounded "groups" c.groups.size
  , bounded "groupNodes" groupNodes (c.groups.size * maxContactNodes)
  , bounded "groupRecent" groupRecent (c.groups.size * maxRecentlyPinged) ]

@[nospecialize] private def layerStatus (s : State β σ) (now : Time) : String :=
  let c := s.core
  let live := (liveNodes s.config now c.announceNodes).items
  let stored := (live.filter (·.stored != .no)).size
  s!"state={c.state.label} live={live.size}/{maxAnnounceNodes} stored={stored} " ++
    s!"circuitNodes={c.circuitNodes.size} bootstrap={c.bootstrapNodes.size} " ++
    s!"relays={c.onionRelays.size}/{c.relays.size} " ++
    s!"contacts={c.contacts.size} groups={c.groups.size} pending={c.pending.occupied}"

end StateOps

/-- Compute the next deadline after an action. -/
private def withDeadline {β σ : Type} [WireBytes β] [Primitives β σ] {ε α : Type}
    (act : SM β σ ε α) : SM β σ ε α := do
  let result ← act
  modify fun s => { s with soloDue := soloDeadlines.intervalOf s }
  return result

def latest {β σ : Type} [WireBytes β] (s : State β σ) : Option Time :=
  Time.earliest (s.soloDue.map (·.latest))
    (Time.earliest s.core.contacts.latest s.core.groups.latest)

def earliest {β σ : Type} [WireBytes β] (s : State β σ) : Option Time :=
  Time.earliest (s.soloDue.map (·.earliest))
    (Time.earliest s.core.contacts.earliest s.core.groups.earliest)

/-- Initialise the `Rendezvous` layer state, loading any saved circuit nodes as
bootstrap nodes and reading initial reachability from the overlay. -/
@[nospecialize] def init {β σ : Type} [WireBytes β] [Primitives β σ]
    (cfg : Config)
    (nodeHandle : BoxHandle .node) (nodePub : PublicKey β .node)
    (idHandle : BoxHandle .identity) (idPub : PublicKey β .identity)
    (saved : Saved β := {}) :
    Handler β σ (Overlay.netInterface β) Empty Unit (State β σ) := do
  let now ← Handler.now
  let dataSecret ← Handler.randSecret .data
  let reach ← Handler.ask (Overlay.NetOp.dhtReach (β := β))
  let relays ← Handler.ask (Overlay.NetOp.sharedRelays (β := β))
  let onionRelays ← Handler.ask (Overlay.NetOp.setOnionRelaysWanted (β := β) (!reach.beyondLan))
  let initialRandom ←
    if reach.connected then Handler.ask (Overlay.NetOp.randomNodes (β := β)) else pure #[]
  let circuitNodes := (NodeRing.addAll {} initialRandom).1
  let bootstrapNodes := (NodeRing.addAll {} saved.circuitNodes.items).1
  let core : Core β σ cfg {} :=
    { nodeHandle, nodePub, idHandle, idPub
      dataSecret
      dataPub := dataSecret.publicKey
      started := now
      reach, relays, onionRelays, circuitNodes, bootstrapNodes
      pending := Pending.empty cfg.responseTimeout }
  let gates := gatesOf core
  let s : State β σ := { config := cfg, gates, core := rekeyCore core gates false }
  return { s with soloDue := soloDeadlines.intervalOf s }

@[nospecialize] private def runCall {β σ : Type} [WireBytes β] [Primitives β σ] {α : Type}
    (op : Op β α) : SM β σ Empty α :=
  withDeadline (onCore (handleCoreCall op))

@[nospecialize] private def runEvent {β σ : Type} [WireBytes β] [Primitives β σ]
    (ev : Overlay.Event β) : SM β σ (Event β) Unit :=
  withDeadline (handleEvent ev)

@[nospecialize] private def runTimer {β σ : Type} [WireBytes β] [Primitives β σ] :
    SM β σ (Event β) Unit :=
  withDeadline handleTimer

/-- The `Rendezvous` layer. -/
@[inline] def layer (β σ : Type) [WireBytes β] [Primitives β σ] :
    Layer β σ (interface β) (Overlay.netInterface β) (State β σ) (Saved β) where
  call := runCall
  filter := wantsEvent
  handleEvent := runEvent
  handleTimer := runTimer
  latest := latest
  earliest := earliest
  save s _ :=
    { circuitNodes := nodesToSave s.core.circuitNodes s.core.oldNodes s.core.bootstrapNodes }
  sizes := layerSizes
  counts s := s.core.counts
  status := layerStatus

end Tox.Rendezvous
