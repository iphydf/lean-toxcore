import Test.Check
import Test.FakeCrypto
import Tox.Framework.Delivery
import Tox.Session.Layer

/-! Unit tests for the `Session` layer and its `Session`, `Channel`, `Delivery`,
and `Pacing` modules using `FakeCrypto`. -/

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Tox.Session Test
open scoped Test.FakeCrypto

namespace SessionsTest

abbrev Sec := Test.FakeCrypto.Secret
abbrev PState := Session.State ByteArray Sec
abbrev PEvent := Session.Event ByteArray

private def errOf : Option (Except Refused α) → Option Refused
  | some (.error e) => some e
  | _ => none

private def peerLayer : Layer ByteArray Sec (Session.interface ByteArray) (Session.Below ByteArray) PState Unit :=
  Session.layer ByteArray Sec

private def t0 : Time := Time.ofSeconds 1_000_000
private def u0 : UnixTime := UnixTime.ofSeconds 1_700_000_000

private def mkAddr (n : UInt8) (port : UInt16 := 33445) : SocketAddr :=
  ⟨.v4 ((Bytes.ofByteArray? (.mk #[7, 7, 7, n])).getD default), port⟩

private def loopbackAddr (port : UInt16 := 33445) : SocketAddr :=
  ⟨.v4 ((Bytes.ofByteArray? (.mk #[127, 0, 0, 1])).getD default), port⟩

private def mkNodeId (n : Nat) : PublicKey ByteArray .node :=
  ((Test.FakeCrypto.entropyOfNat n).secretKey (role := .node)).1.publicKey

private def relayKey : PublicKey ByteArray .node := mkNodeId 999

/-- Another relay, which can be closer. -/
private def closeKey : PublicKey ByteArray .node := mkNodeId 998

/-- Mode used by the fake overlay to route outgoing packets. -/
inductive NetMode where
  | udp
  | tcp
  | blocked
  deriving DecidableEq, Repr

/-- Outgoing packet captured from the fake overlay. -/
structure WireMsg where
  fromIdx : Nat
  toNode : Option (PublicKey ByteArray .node)
  toAddr : Option SocketAddr
  via : Transport
  oob : Bool := false
  data : ByteArray
  relay : PublicKey ByteArray .node := relayKey

/-- Fake lower-layer state for one simulated node. -/
structure Lower where
  idx : Nat
  mode : NetMode := .udp
  knownAddrs : Std.TreeMap (PublicKey ByteArray .node) SocketAddr := {}
  authed : Std.TreeMap (PublicKey ByteArray .node) Transport := {}
  endpointPeers : Std.TreeSet (PublicKey ByteArray .node) := {}
  removedPeers : Array (PublicKey ByteArray .node) := #[]
  addedRelays : Array (NodeInfo ByteArray) := #[]
  addedSharedRelays : Array (NodeInfo ByteArray) := #[]
  addedPeerRelays : Array (PublicKey ByteArray .node × NodeInfo ByteArray) := #[]
  sharedRelays : Array (NodeInfo ByteArray) := #[]
  authCount : Nat := 0
  authReturnsNone : Bool := false
  /-- With `.udp`, we can also use `relayKey` for all peers. -/
  hasRelay : Bool := false
  /-- Direct packets get lost. -/
  directLost : Bool := false
  /-- Peers that we use the relay for. -/
  relayed : Std.TreeSet (PublicKey ByteArray .node) := {}
  /-- Relays with `.tcp`. We send data through the first one. -/
  relays : Array (PublicKey ByteArray .node) := #[relayKey]
  /-- Like c-toxcore, always use the same relay. -/
  keepsRelay : Bool := false
  rvNodeKeys : Array (PublicKey ByteArray .identity × PublicKey ByteArray .node) := #[]
  rvCleared : Array (PublicKey ByteArray .identity) := #[]
  rvOnline : Array (PublicKey ByteArray .identity × Bool) := #[]
  out : Array WireMsg := #[]

private def runLower :
    {γ : Type} → (Session.Below ByteArray).Op γ → Lower → StepCtx ByteArray Sec →
      γ × Lower × StepCtx ByteArray Sec
  | _, .inl (.inl op), lo, ctx =>
    match op with
    | .addSharedRelay relay =>
      ((), { lo with
        addedRelays := lo.addedRelays.push relay
        addedSharedRelays := lo.addedSharedRelays.push relay }, ctx)
    | .sharedRelays => (lo.sharedRelays, lo, ctx)
    | .dhtReach => ({}, lo, ctx)
    | .selfAddr => (none, lo, ctx)
    | .nodeId => (mkNodeId 0, lo, ctx)
    | .closeNodes _ => (#[], lo, ctx)
    | .randomNodes => (#[], lo, ctx)
    | .lanAddrs => (#[], lo, ctx)
    | .closest _ _ => (.empty, lo, ctx)
    | .sendDatagram _ _ => (false, lo, ctx)
    | .askNode _ _ => ((), lo, ctx)
    | .routeDhtRequest _ _ => (0, lo, ctx)
    | .setOnionRelaysWanted _ => (#[], lo, ctx)
    | .sendOnion _ _ _ => (false, lo, ctx)
  | _, .inl (.inr op), lo, ctx =>
    match op with
    | .addPeer _ peer addr =>
      let peer : PublicKey ByteArray .node := peer
      let knownAddrs := match addr with | some a => lo.knownAddrs.insert peer a | none => lo.knownAddrs
      let rt := match lo.mode with
        | .tcp => some .tcp
        | .udp => lo.authed[peer]?
        | .blocked => none
      (rt, { lo with endpointPeers := lo.endpointPeers.insert peer, knownAddrs }, ctx)
    | .removePeer _ peer =>
      let peer : PublicKey ByteArray .node := peer
      ((), { lo with
        endpointPeers := lo.endpointPeers.erase peer
        authed := lo.authed.erase peer
        removedPeers := lo.removedPeers.push peer }, ctx)
    | .setPeerAddr _ peer addr _ =>
      let peer : PublicKey ByteArray .node := peer
      (lo.authed[peer]?, { lo with knownAddrs := lo.knownAddrs.insert peer addr }, ctx)
    | .peerAddr _ peer =>
      let peer : PublicKey ByteArray .node := peer
      (lo.knownAddrs[peer]?, lo, ctx)
    | .addPeerRelay _ peer relay =>
      let peer : PublicKey ByteArray .node := peer
      (true, { lo with
        addedRelays := lo.addedRelays.push relay
        addedPeerRelays := lo.addedPeerRelays.push (peer, relay) }, ctx)
    | .send _ peer _ data =>
      let peer : PublicKey ByteArray .node := peer
      match lo.mode with
      | .blocked => ({}, lo, ctx)
      | .udp =>
        if lo.relayed.contains peer then
          let msg : WireMsg := ⟨lo.idx, some peer, none, .tcp, false, data, relayKey⟩
          ({ relay := true }, { lo with out := lo.out.push msg }, ctx)
        else match lo.knownAddrs[peer]? with
        | none => ({}, lo, ctx)
        | some addr =>
          let msg : WireMsg := ⟨lo.idx, some peer, some addr, .udp, false, data, relayKey⟩
          ({ direct := true }, if lo.directLost then lo else { lo with out := lo.out.push msg }, ctx)
      | .tcp =>
        let relay := lo.relays[0]?.getD relayKey
        let msg : WireMsg := ⟨lo.idx, some peer, none, .tcp, false, data, relay⟩
        ({ relay := true }, { lo with out := lo.out.push msg }, ctx)
    | .sendOn _ route data =>
      if lo.mode == .blocked then (false, lo, ctx)
      else
        match route with
        | .direct addr =>
          let msg : WireMsg := ⟨lo.idx, none, some addr, .udp, false, data, relayKey⟩
          (true, if lo.directLost then lo else { lo with out := lo.out.push msg }, ctx)
        | .relay relay peer =>
          let msg : WireMsg := ⟨lo.idx, some peer, none, .tcp, false, data, relay⟩
          (true, { lo with out := lo.out.push msg }, ctx)
        | .oob _ peer _ =>
          let msg : WireMsg := ⟨lo.idx, some peer, none, .tcp, true, data, relayKey⟩
          (true, { lo with out := lo.out.push msg }, ctx)
    | .authenticated _ peer route =>
      let peer : PublicKey ByteArray .node := peer
      if lo.authReturnsNone then
        (none, { lo with
          authed := lo.authed.erase peer
          authCount := lo.authCount + 1 }, ctx)
      else
        let (tr, knownAddrs) :=
          match route with
          | .direct addr => (Transport.udp, lo.knownAddrs.insert peer addr)
          | .relay .. | .oob .. => (Transport.tcp, lo.knownAddrs)
        (some tr, { lo with
          relayed := if tr == .udp then lo.relayed.erase peer else lo.relayed
          authed := lo.authed.insert peer tr
          knownAddrs
          authCount := lo.authCount + 1 }, ctx)
    | .endpointRelays _ => (lo.sharedRelays, lo, ctx)
    | .peerSilent .. => (true, lo, ctx)
    | .routes _ peer =>
      let peer : PublicKey ByteArray .node := peer
      let direct : Array (Overlay.Route ByteArray .node) :=
        (lo.knownAddrs[peer]?).toArray.map .direct
      let relay : Array (Overlay.Route ByteArray .node) := #[.relay relayKey peer]
      let all := match lo.mode with
        | .blocked => #[]
        | .tcp => lo.relays.map fun relay => .relay relay peer
        | .udp =>
          if !lo.hasRelay then direct
          else if lo.relayed.contains peer then relay ++ direct else direct ++ relay
      (all, lo, ctx)
    | .useRelay _ peer relay =>
      let relays := if lo.keepsRelay then lo.relays else #[relay] ++ lo.relays.filter (· != relay)
      let peer : PublicKey ByteArray .node := peer
      (some .tcp, { lo with relays, relayed := lo.relayed.insert peer }, ctx)
    | .checkRelays .. => ((), lo, ctx)
  | _, .inr op, lo, ctx =>
    match op with
    | .watch _ => (false, lo, ctx)
    | .unwatch _ => ((), lo, ctx)
    | .setNodeId k n => ((), { lo with rvNodeKeys := lo.rvNodeKeys.push (k, n) }, ctx)
    | .clearNodeId k => ((), { lo with rvCleared := lo.rvCleared.push k }, ctx)
    | .setOnline k up => ((), { lo with rvOnline := lo.rvOnline.push (k, up) }, ctx)
    | .sendData _ _ => (1, lo, ctx)
    | .isAnnounced => (false, lo, ctx)
    | .searchGroup _ _ => ((), lo, ctx)
    | .stopGroup _ => ((), lo, ctx)

structure SimNode where
  idSec : SecretKey Sec .identity
  idPub : PublicKey ByteArray .identity
  nodeSec : SecretKey Sec .node
  nodePub : PublicKey ByteArray .node
  addr : SocketAddr
  keys : KeyRing ByteArray Sec
  state : PState
  lower : Lower
  room : Nat := 1_000_000
  events : Array PEvent := #[]
  wakeups : Nat := 0

private def mkSimNode (idx : Nat) (seedNum : Nat) (cfg : Config := {})
    (mode : NetMode := .udp) (idSecOverride : Option (SecretKey Sec .identity) := none)
    (nodeSecOverride : Option (SecretKey Sec .node) := none) :
    SimNode :=
  let e := Test.FakeCrypto.entropyOfNat seedNum
  let (genId, e) := e.secretKey (role := .identity)
  let idSec := idSecOverride.getD genId
  let (genNode, e) := e.secretKey (role := .node)
  let nodeSec := nodeSecOverride.getD genNode
  let kr : KeyRing ByteArray Sec := .empty
  let (idH, idPub, kr) := kr.insertBox .identity idSec
  let (nodeH, nodePub, kr) := kr.insertBox .node nodeSec
  let lo : Lower := { idx, mode }
  let ctx : StepCtx ByteArray Sec := { clock := ⟨t0, u0⟩, entropy := e, keys := kr }
  let (st, _, lo, ctx, _) :=
    Handler.run runLower (Session.init cfg ⟨0⟩ nodeH nodePub idH idPub) () lo ctx
  { idSec, idPub, nodeSec, nodePub
    addr := mkAddr (idx + 1).toUInt8
    keys := ctx.keys
    state := st
    lower := lo }

structure World where
  nodes : Array SimNode
  queue : Array WireMsg := #[]
  now : Time := t0
  steps : Nat := 0
  sentCount : Nat := 0
  /-- Time that packets need through a relay. `none` means that they get lost. -/
  trip : PublicKey ByteArray .node → Option Duration := fun _ => some .zero
  /-- All packets on the way, and when they arrive. -/
  late : Array (Time × WireMsg) := #[]
  lose : Nat → Bool := fun _ => false
  dup : Nat → Bool := fun _ => false
  reverseBatch : Bool := false
  fireViolations : Nat := 0
  indexBad : Bool := false
  sizesBad : Bool := false
  /-- Optional hook checking `Delivers` after every delivered packet. -/
  expectedSent : Option (List ByteArray) := none
  deliversOk : Bool := true

namespace World

private def mkPairWith (cfg0 cfg1 : Config) (mode : NetMode := .udp)
    (seed0 : Nat := 101) (seed1 : Nat := 202) : World :=
  let n0 := mkSimNode 0 seed0 cfg0 mode
  let n1 := mkSimNode 1 seed1 cfg1 mode
  let n0 := { n0 with lower := { n0.lower with knownAddrs := n0.lower.knownAddrs.insert n1.nodePub n1.addr } }
  let n1 := { n1 with lower := { n1.lower with knownAddrs := n1.lower.knownAddrs.insert n0.nodePub n0.addr } }
  { nodes := #[n0, n1] }

private def mkPair (cfg : Config := {}) (mode : NetMode := .udp) : World :=
  mkPairWith cfg cfg mode

private def mkTrio : World :=
  let n0 := mkSimNode 0 301
  let n1 := mkSimNode 1 302
  let n2 := mkSimNode 2 303
  let addAll (n : SimNode) : SimNode :=
    let m := n.lower.knownAddrs
      |>.insert n0.nodePub n0.addr
      |>.insert n1.nodePub n1.addr
      |>.insert n2.nodePub n2.addr
    { n with lower := { n.lower with knownAddrs := m } }
  { nodes := #[addAll n0, addAll n1, addAll n2] }

private def node? (w : World) (i : Nat) : Option SimNode := w.nodes[i]?

private def idOf (w : World) (i : Nat) : PublicKey ByteArray .identity :=
  (w.node? i |>.map (·.idPub)).getD (PublicKey.zero .identity)

private def dhtOf (w : World) (i : Nat) : PublicKey ByteArray .node :=
  (w.node? i |>.map (·.nodePub)).getD (PublicKey.zero .node)

private def stateOf (w : World) (i : Nat) (peer : PublicKey ByteArray .identity) : Option String :=
  w.node? i |>.bind fun n => (n.state.peers.get? peer).bind fun l =>
    l.session.map (·.state.stateName)

private def reliableOf (w : World) (i : Nat) : List ByteArray :=
  match w.node? i with
  | none => []
  | some n => (n.events.filterMap fun | .reliable _ _ _ p => some p | _ => none).toList

private def checkDelivers (w : World) : World :=
  match w.expectedSent with
  | none => w
  | some sent =>
    if Framework.deliversBool sent (w.reliableOf 1) then w else { w with deliversOk := false }

private def enqueueOut (w : World) (msgs : Array WireMsg) : World :=
  let (q, cnt) := msgs.foldl (init := (w.queue, w.sentCount)) fun (q, cnt) m =>
    if w.lose cnt then (q, cnt + 1)
    else if w.dup cnt then ((q.push m).push m, cnt + 1)
    else (q.push m, cnt + 1)
  { w with queue := q, sentCount := cnt }

private def runOn (w : World) (i : Nat)
    (h : Handler ByteArray Sec (Session.Below ByteArray) PEvent PState α) :
    World × Option α :=
  match w.nodes[i]? with
  | none => (w, none)
  | some n =>
    let ctx : StepCtx ByteArray Sec :=
      { clock := ⟨w.now, u0⟩
        entropy := Test.FakeCrypto.entropyOfNat (10_000 + w.steps)
        keys := n.keys
        clientWindow := n.room }
    let lo := { n.lower with out := #[] }
    let (a, st, lo, ctx, evs) := Handler.run runLower h n.state lo ctx
    let out := lo.out
    let n' :=
      { n with
        state := st
        keys := ctx.keys
        lower := { lo with out := #[] }
        room := ctx.clientWindow
        events := n.events ++ evs }
    let undelivered := st.peers.foldl (init := 0) fun sum _ l => sum + l.undelivered
    let idxBad := w.indexBad || !st.peers.indexValid || st.undelivered != undelivered
    let szBad := w.sizesBad || !(peerLayer.sizes st).all fun sz => sz.limit.all (sz.count ≤ ·)
    let w' :=
      { w with
        nodes := w.nodes.setIfInBounds i n'
        steps := w.steps + 1
        fireViolations := w.fireViolations + (errors ctx).size
        indexBad := idxBad
        sizesBad := szBad }
    ((w'.enqueueOut out).checkDelivers, some a)

private def call (w : World) (i : Nat) (op : Session.Op ByteArray α) : World × Option α :=
  w.runOn i (Handler.quiet (peerLayer.call op))

private def call' (w : World) (i : Nat) (op : Session.Op ByteArray α) : World :=
  (w.call i op).1

private def hear (w : World) (i : Nat) (ev : (Session.Below ByteArray).Event) : World :=
  (w.runOn i (peerLayer.handleEvent ev)).1

private def wakeNode (w : World) (i : Nat) : World :=
  let (w, _) := w.runOn i peerLayer.handleTimer
  { w with nodes := w.nodes.modify i fun n => { n with wakeups := n.wakeups + 1 } }

private def drainNode (w : World) (i : Nat) : World :=
  (w.runOn i peerLayer.drain).1

private def stopNode (w : World) (i : Nat) : World :=
  (w.runOn i (Handler.quiet peerLayer.stop)).1

private def setRoom (w : World) (i room : Nat) : World :=
  { w with nodes := w.nodes.modify i fun n => { n with room } }

private def setMode (w : World) (i : Nat) (mode : NetMode) : World :=
  { w with nodes := w.nodes.modify i fun n => { n with lower := { n.lower with mode } } }

private def targetIdx? (w : World) (m : WireMsg) : Option Nat :=
  match m.via with
  | .udp =>
    (m.toAddr.bind fun a => w.nodes.findIdx? (·.addr == a))
      <|> (m.toNode.bind fun pk => w.nodes.findIdx? (·.nodePub == pk))
  | .tcp =>
    m.toNode.bind fun pk => w.nodes.findIdx? (·.nodePub == pk)

private def deliverOne (w : World) (m : WireMsg) : World :=
  match w.targetIdx? m, w.nodes[m.fromIdx]? with
  | some dst, some src =>
    match m.via with
    | .udp =>
      let kind := m.data[0]?.getD 0
      let guess :=
        match w.nodes[dst]? with
        | some dn =>
          if dn.lower.endpointPeers.contains src.nodePub then some src.nodePub else none
        | none => none
      w.hear dst (.inl (.datagram .session kind src.addr guess m.data))
    | .tcp =>
      let route : Overlay.Route ByteArray .node :=
        if m.oob then .oob m.relay src.nodePub false
        else .relay m.relay src.nodePub
      w.hear dst (.inl (.nodeRelayed route m.data))
  | _, _ => w

private def deliver (w : World) : Nat → World
  | 0 => w
  | fuel + 1 =>
    if w.queue.isEmpty then w
    else
      let batch := if w.reverseBatch then w.queue.reverse else w.queue
      let w := batch.foldl (init := { w with queue := #[] }) fun w m =>
        match if m.via == .tcp then w.trip m.relay else some .zero with
        | none => w
        | some trip =>
          if trip == .zero then w.deliverOne m
          else { w with late := w.late.push (w.now + trip, m) }
      w.deliver fuel

/-- Deliver the packets that have been on the way long enough. -/
private def deliverLate (w : World) : World :=
  let (due, late) := w.late.partition (·.1 ≤ w.now)
  due.foldl (fun w (_, m) => w.deliverOne m) { w with late }

/-- Advance time up to `w.now + dur` by jumping directly to each node's next
`latest` deadline (never polling on a fixed 50 ms grid). -/
private def runFor (w : World) (dur : Duration) (maxSteps : Nat := 2000) : World :=
  let limit := w.now + dur
  go maxSteps limit (w.deliver 50)
where
  go : Nat → Time → World → World
    | 0, _, w => w
    | fuel + 1, limit, w =>
      let arrives := w.late.foldl (init := none) fun acc (t, _) => Time.earliest acc (some t)
      let next? := w.nodes.foldl (init := arrives) fun acc n =>
        Time.earliest acc (peerLayer.latest n.state)
      match next? with
      | none => { w with now := limit }
      | some t =>
        if t > limit then { w with now := limit }
        else
          let now := Time.max w.now t
          let w := { w with now }.deliverLate
          let w := (List.range w.nodes.size).foldl (init := w) fun w i =>
            match w.nodes[i]? with
            | some n =>
              if (peerLayer.latest n.state).any (· ≤ now) then w.wakeNode i else w
            | none => w
          go fuel limit (w.deliver 50)

private def connectPair (cfg : Config := {}) (mode : NetMode := .udp) : World :=
  let w := mkPair cfg mode
  let w := w.call' 1 (.use .messaging (w.idOf 0) none)
  let w := w.call' 0 (.use .messaging (w.idOf 1) (some (w.dhtOf 1)))
  w.runFor (.millis 200)

private def resetWakeups (w : World) : World :=
  { w with nodes := w.nodes.map fun n => { n with wakeups := 0 } }

end World

private def payloads (count : Nat) : List ByteArray :=
  (List.range count).map fun i => .mk #[(i / 256).toUInt8, (i % 256).toUInt8]

private def sendAll (w : World) (fromIdx toIdx : Nat) (ps : List ByteArray) : World :=
  ps.foldl (fun w p => w.call' fromIdx (.send (w.idOf toIdx) .unpaced 64 p)) w

private def mkConnected : World := World.connectPair

/-- Lose all direct packets. Nobody gets an error, and both nodes still have a relay. -/
private def World.loseDirect (w : World) : World :=
  { w with nodes := w.nodes.map fun n =>
      { n with lower := { n.lower with hasRelay := true, directLost := true } } }

private def World.unreliableCount (w : World) (i : Nat) : Nat :=
  (w.node? i).elim 0 fun n => (n.events.filter fun | .unreliable .. => true | _ => false).size

private def testRouteWatch : List Check :=
  let quiet := mkConnected.runFor (.seconds 20)
  -- Both send eight messages when the direct route stops working.
  let both := (sendAll (sendAll quiet.loseDirect 0 1 (payloads 8)) 1 0 (payloads 8)).runFor (.millis 700)
  let routes := [0, 1].map fun i => (both.node? i).bind fun n =>
    n.events.foldl (init := none) fun last ev => match ev with
      | .route _ r => some r
      | _ => last
  -- Let only node 0 send messages.
  let one := (sendAll quiet.loseDirect 0 1 (payloads 8)).runFor (.millis 700)
  -- The first message may not wait until there are no more new ones.
  let steady := (List.range 30).foldl (init := quiet.loseDirect) fun w n =>
    (sendAll w 0 1 [.mk #[n.toUInt8]]).runFor (.millis 100)
  -- Nobody has to answer sound. The regular pings are 8 seconds apart, so we try different moments.
  let sound (w : World) (count : Nat) : World := (List.range count).foldl (init := w) fun w _ =>
    let w := w.call' 0 (.sendUnreliable (w.idOf 1) 200 (.mk #[1]))
    (w.call' 1 (.sendUnreliable (w.idOf 0) 200 (.mk #[1]))).runFor (.millis 20)
  let calls := (List.range 4).map fun n =>
    let calling := sound (quiet.runFor (.seconds (2 * n))) 10
    let after := sound calling.loseDirect 150
    [0, 1].map fun i => after.unreliableCount i - calling.unreliableCount i
  -- Somebody sends an old packet from node 1 to node 0 again and again.
  let recorded := sendAll quiet 1 0 [.mk #[9]]
  let replay (w : World) : World := recorded.queue.foldl World.deliverOne w
  let attacked := (List.range 10).foldl
    (init := sendAll (recorded.runFor (.seconds 1)).loseDirect 0 1 (payloads 8)) fun w _ =>
      (replay w).runFor (.millis 100)
  -- Lose all packets. A relay reports the peer as online many times.
  let silent := (sendAll { quiet.loseDirect with lose := fun _ => true } 0 1 (payloads 2)).runFor (.seconds 3)
  let nagged := (List.range 150).foldl (init := silent) fun w _ =>
    (w.hear 0 (.inl (.nodePeerWritable (w.dhtOf 1)))).runFor (.millis 10)
  let asked := nagged.sentCount - (silent.runFor (.millis 1500)).sentCount
  -- The same just after we sent something. The second relay connects and disconnects all the time.
  let waiting := sendAll { quiet with lose := fun _ => true } 0 1 (payloads 2)
  let node := waiting.dhtOf 1
  let more (events : List (Overlay.Event ByteArray)) : Nat :=
    ((List.range 100).foldl (init := waiting) fun w _ =>
      (events.foldl (init := w) fun w ev => w.hear 0 (.inl ev)).runFor (.millis 10)).sentCount
      - (waiting.runFor (.seconds 1)).sentCount
  let askedMore := max (more [.nodePeerWritable node])
    (more [.nodePeerRoute node none none, .nodePeerRoute node (some .tcp) none])
  let numbers := [5, 4, 5, 70, 5, 6, 7, 6, 69, 0x8046, 70, 71]
  let isNew := (numbers.foldl (init := (([] : List Bool), ({} : RouteWatch ByteArray))) fun (all, w) n =>
    let (isNew, w) := w.isNew 0 n
    (all ++ [isNew], w)).1
  -- We can still decrypt all of these packets.
  let busy := (List.range 43690).foldl (init := ({} : RouteWatch ByteArray)) fun w n =>
    (w.isNew 0 n.toUInt16).2
  let replayed := [0, 1, 21845, 43689, 43690].map fun n => (busy.isNew 0 n).1
  [ equal "both use the relay when the direct route stops working"
      (both.reliableOf 0, both.reliableOf 1, routes)
      (payloads 8, payloads 8, [some (some .tcp), some (some .tcp)])
  , equal "one uses the relay when the direct route stops working" (one.reliableOf 1) (payloads 8)
  , equal "old packets don't keep us on a route that is dead" (attacked.reliableOf 1) (payloads 8)
  , holds s!"we ask once a second where a relay connects us again (got {asked})" (0 < asked && asked ≤ 4)
  , holds s!"also if we just sent something (got {askedMore})" (askedMore ≤ 3)
  , equal "each packet is only new once" isNew
      [true, true, false, true, false, false, true, false, true, true, false, false]
  , equal "also if it's very old" replayed [false, false, false, false, true]
  , holds "new packets don't put off the change to the relay" ((steady.reliableOf 1).length > 20)
  , holds s!"sound comes back within 1.5 seconds (got {calls})" (calls.all (·.all (· > 75))) ]

private def testBackpressure : List Check × Nat × Bool :=
  let w := mkConnected
  let w := w.setRoom 1 0
  let msgs := payloads 5
  let w := sendAll w 0 1 msgs
  let w := w.call' 0 (.sendUnreliable (w.idOf 1) 200 (.mk #[9, 9]))
  let w := w.deliver 50
  let heldWaiting := (w.node? 1).any fun n => peerLayer.buffered n.state
  let heldReliable := (w.reliableOf 1).length
  let heldUnreliable := ((w.node? 1).map fun n =>
    (n.events.filter fun | .unreliable .. => true | _ => false).size).getD 99
  let heldBytes := ((w.node? 1).bind fun n =>
    (peerLayer.sizes n.state).find? (·.name == "recvWindow") |>.bind (·.bytes)).getD 0
  -- Advance 40 s past the 32 s ping timeout with clientWindow still 0.
  let w := w.runFor (.seconds 40)
  let aliveAfter40 :=
    w.stateOf 0 (w.idOf 1) == some "established"
      && w.stateOf 1 (w.idOf 0) == some "established"
  let stillHeld := (w.reliableOf 1).length
  -- Drain 2 messages.
  let w := (w.setRoom 1 2).drainNode 1
  let after2 := w.reliableOf 1
  let roomAfter2 := (w.node? 1).map (·.room)
  let waitAfter2 := (w.node? 1).any fun n => peerLayer.buffered n.state
  -- Drain remaining 3 messages; consumed dataAlive slots must not spend room.
  let w := (w.setRoom 1 10).drainNode 1
  let afterAll := w.reliableOf 1
  let roomAfterAll := (w.node? 1).map (·.room)
  let waitAfterAll := (w.node? 1).any fun n => peerLayer.buffered n.state
  ( [ equal "backpressure marks waiting" heldWaiting true
    , equal "backpressure holds reliable" heldReliable 0
    , equal "backpressure drops unreliable" heldUnreliable 0
    , holds "backpressure counts recv bytes" (heldBytes == 5 * 3)
    , equal "dataAlive keeps session up at room 0" aliveAfter40 true
    , equal "still held after 40 s" stillHeld 0
    , equal "drain pops 2 in order" after2 (msgs.take 2)
    , equal "drain spends 2 room" roomAfter2 (some 0)
    , equal "still waiting after partial drain" waitAfter2 true
    , equal "drain pops remaining in order" afterAll msgs
    , equal "consumed pings do not spend room" roomAfterAll (some 7)
    , equal "not waiting once drained" waitAfterAll false ]
  , w.fireViolations, w.indexBad )

/-- Two nodes share a relay far away and a close one. They start with the first one. -/
private def World.mkRelays (keeps : Bool := false) : World :=
  let w := World.mkPair {} .tcp
  let withRelays (i : Nat) (n : SimNode) : SimNode :=
    { n with lower :=
      { n.lower with relays := #[relayKey, closeKey], keepsRelay := keeps && i == 1 } }
  let trip (relay : PublicKey ByteArray .node) : Option Duration :=
    some (if relay == closeKey then .millis 40 else .millis 320)
  let w := { w with nodes := w.nodes.mapIdx withRelays, trip }
  let w := w.call' 1 (.use .messaging (w.idOf 0) none)
  let w := w.call' 0 (.use .messaging (w.idOf 1) (some (w.dhtOf 1)))
  w.runFor (.seconds 30) 4000

/-- Check both directions if a message arrives within 100 ms. -/
private def World.isQuick (w : World) : List Bool :=
  [(0, 1), (1, 0)].map fun (i, j) =>
    let sent := (w.call' i (.send (w.idOf j) .unpaced 64 (.mk #[1]))).runFor (.millis 100)
    (sent.reliableOf j).length > (w.reliableOf j).length

private def World.relaysOf (w : World) : List (Option (PublicKey ByteArray .node)) :=
  [0, 1].map fun i => (w.node? i).bind (·.lower.relays[0]?)

private def testCloseRelay : List Check :=
  let met := World.mkRelays
  -- Node 1 always uses the relay far away. c-toxcore does the same.
  let keeps := World.mkRelays (keeps := true)
  let write (w : World) (i count : Nat) : World := (List.range count).foldl (init := w) fun w n =>
    (w.call' i (.send (w.idOf (1 - i)) .unpaced 64 (.mk #[n.toUInt8]))).runFor (.millis 200)
  let speak (w : World) (count : Nat) : World := (List.range count).foldl (init := w) fun w _ =>
    let w := w.call' 0 (.sendUnreliable (w.idOf 1) 200 (.mk #[1]))
    (w.call' 1 (.sendUnreliable (w.idOf 0) 200 (.mk #[1]))).runFor (.millis 20)
  let silent (w : World) : World :=
    { w with trip := fun relay => if relay == closeKey then none else some (.millis 320) }
  let heard (before after : World) : List Bool := [0, 1].map fun i =>
    (after.reliableOf i).length > (before.reliableOf i).length
  let called := speak keeps 100
  let broken := silent keeps
  let after := (sendAll (sendAll broken 0 1 [.mk #[5]]) 1 0 [.mk #[5]]).runFor (.seconds 5)
  let dead := silent met
  let other := (sendAll (sendAll dead 0 1 [.mk #[5]]) 1 0 [.mk #[5]]).runFor (.seconds 5)
  let lost := (silent World.mkRelays).runFor (.seconds 1)
  [ equal "both take the closer relay" met.relaysOf [some closeKey, some closeKey]
  , equal "messages are quick then" met.isQuick [true, true]
  , equal "we stay there while the other one uses the one far away"
      ([keeps, write keeps 0 20, write keeps 1 20, called].map (·.relaysOf.head?))
      (List.replicate 4 (some (some closeKey)))
  , equal "we leave it when it goes silent" ([after, other].map (·.relaysOf))
      (List.replicate 2 [some relayKey, some relayKey])
  , equal "nothing gets lost then" (heard broken after ++ heard dead other)
      (List.replicate 4 true)
  , holds "both are still online" (lost.stateOf 0 (lost.idOf 1) == some "established") ]

/-- Write 40 messages while the relay is busy. After that, we only have credit for a few. -/
private def testBusyRelay : List Check :=
  let w := (World.connectPair {} .tcp).runFor (.seconds 2)
  let busy := sendAll (w.setMode 0 .blocked) 0 1 (payloads 40)
  let free := (busy.setMode 0 .tcp).hear 0 (.inl (.nodePeerWritable (busy.dhtOf 1)))
  let delivery (w : World) (i : Nat) : Option (Delivery ByteArray) := do
    let peer ← (← w.node? i).state.peers.get? (w.idOf (1 - i))
    (← peer.established?).1.delivery
  let waiting (w : World) : Nat := (delivery w 0).elim 0 (·.unsent.size)
  let missing (w : World) : Nat := (delivery w 1).elim 0 fun d => d.recv.span - d.recv.count
  -- A call is going on.
  let called := (free.deliver 50).call' 0 (.sendUnreliable (w.idOf 1) 200 (.mk #[9, 9]))
  -- Wait until we have credit for two more packets. The client also sends a file.
  let later := { called with now := called.now + Duration.millis 4 }
  let (_, file) := later.call 0 (.send (w.idOf 1) .paced 81 (.mk #[7]))
  let typed := later.call' 0 (.send (w.idOf 1) .unpaced 64 ((payloads 41).getLastD .empty))
  let done := typed.runFor (.seconds 2)
  let confirmed := ((delivery free 0).map fun d => (d.applyAck 40).2).getD .unchanged
  [ equal "all messages wait for a busy relay" (waiting busy) 40
  , holds s!"most still wait for credit after that (got {waiting free})" (waiting free > 20)
  , equal "the peer doesn't miss messages that haven't left" (missing (called.deliver 50)) 0
  , equal "a file waits for them" (errOf file) (some .paced)
  , equal "a later message doesn't overtake them" (missing (typed.deliver 50)) 0
  , equal "all arrive in order" (done.reliableOf 1) (payloads 41)
  , equal "the peer can't confirm a message that hasn't left" confirmed .invalid ]

private def testFairDrain : List Check × Nat × Bool :=
  let w := World.mkTrio
  let w := w.call' 1 (.use .messaging (w.idOf 0) none)
  let w := w.call' 1 (.use .messaging (w.idOf 2) none)
  let w := w.call' 0 (.use .messaging (w.idOf 1) (some (w.dhtOf 1)))
  let w := w.call' 2 (.use .messaging (w.idOf 1) (some (w.dhtOf 1)))
  let w := w.runFor (.millis 200)
  let w := w.setRoom 1 0
  let w := w.call' 0 (.send (w.idOf 1) .unpaced 64 (.mk #[1]))
  let w := w.call' 0 (.send (w.idOf 1) .unpaced 64 (.mk #[2]))
  let w := w.call' 2 (.send (w.idOf 1) .unpaced 64 (.mk #[3]))
  let w := w.call' 2 (.send (w.idOf 1) .unpaced 64 (.mk #[4]))
  let w := w.deliver 50
  let w := (w.setRoom 1 1).drainNode 1
  let w := (w.setRoom 1 1).drainNode 1
  let senders := match w.node? 1 with
    | none => []
    | some n => (n.events.filterMap fun (ev : PEvent) =>
        match ev with | .reliable k _ _ _ => some k | _ => none).toList
  let distinct := match senders with
    | [a, b] => a != b
    | _ => false
  ([equal "fair round-robin drain across peers" distinct true], w.fireViolations, w.indexBad)

/-- Other peers have filled their windows, but the first packet is missing. -/
private def testFullWindows : List Check :=
  let w := mkConnected
  let kept (others : Nat) : Option Nat := do
    let l ← (← w.node? 1).state.peers.get? (w.idOf 0)
    let (a, e, live) ← l.live?
    let full ← (List.range (windowCapacity - 1)).foldlM (init := SeqWindow.empty)
      fun (recv : SeqWindow (RecvSlot ByteArray)) n =>
        recv.insert (n + 1).toUInt32 (.pending 64 .empty)
    let filled := l.withLive a { e with delivery := { e.delivery with recv := full } } live
    let fill (n : SimNode) : SimNode := (List.range others).foldl (init := n) fun n i =>
      let (secret, _) := (Test.FakeCrypto.entropyOfNat (9000 + i)).secretKey (role := .identity)
      { n with state := n.state.putPeer secret.publicKey { filled with dht := none, addr := none } }
    let w := { w with nodes := w.nodes.modify 1 fill }
    let peer ← w.node? 0
    let (_, sender, _) ← (peer.state.peers.get? (w.idOf 1)).bind (·.live?)
    let (_, after) := (List.range 200).foldl (init := (sender.channel, w)) fun (channel, w) n =>
      let number := e.delivery.recv.start + (n + 1).toUInt32
      match channel.seal sender.delivery.recv.start number 64 (.mk #[7]) with
      | some (packet, channel) =>
        let data := Wire.encode (SessionPacket.data packet)
        let kind := data[0]?.getD 0
        (channel, w.hear 1 (.inl (.datagram .session kind peer.addr (some peer.nodePub) data)))
      | none => (channel, w)
    let l ← (← after.node? 1).state.peers.get? (w.idOf 0)
    some l.undelivered
  [ equal "all peers share the room for packets that wait" ([0, 1, 2, 5].map kept)
      [some 200, some 200, some 63, some 63] ]

/-- The peer only sends data, and no `dataAlive`. A copy of an old packet doesn't count, and a
packet that we have no room for does. -/
private def testDataKeepsAlive : List Check :=
  let w := mkConnected
  let pingReceived (w : World) : Option Time := do
    let l ← (← w.node? 1).state.peers.get? (w.idOf 0)
    let (_, _, live) ← l.live?
    some live.pingReceived
  let kept (w : World) : Option Nat := do
    let l ← (← w.node? 1).state.peers.get? (w.idOf 0)
    some l.undelivered
  let later := { w with now := w.now + Duration.seconds 20 }
  let datagram (ahead : UInt32) : Option ((Session.Below ByteArray).Event) := do
    let l ← (← later.node? 1).state.peers.get? (later.idOf 0)
    let (_, e, _) ← l.live?
    let peer ← later.node? 0
    let (_, sender, _) ← (peer.state.peers.get? (later.idOf 1)).bind (·.live?)
    let (packet, _) ←
      sender.channel.seal sender.delivery.recv.start (e.delivery.recv.start + ahead) 64 (.mk #[7])
    let data := Wire.encode (SessionPacket.data packet)
    some (.inl (.datagram .session (data[0]?.getD 0) peer.addr (some peer.nodePub) data))
  let heard := (datagram 0).map (later.hear 1)
  let again := heard.bind fun w => (datagram 0).map fun ev =>
    { w with now := w.now + Duration.seconds 10 }.hear 1 ev
  -- Packets of other peers fill all the room.
  let full := { later with nodes := later.nodes.modify 1 fun n =>
    { n with state := { n.state with undelivered := maxUndelivered } } }
  let refused := (datagram 100).map (full.hear 1)
  [ equal "any new packet keeps the session alive, but not a copy"
      (heard.bind pingReceived, again.bind pingReceived) (some later.now, some later.now)
  , equal "a packet that we have no room for keeps the session alive, but we don't keep it"
      (refused.bind pingReceived, refused.bind kept) (some later.now, kept later) ]

private def testRefcount : List Check :=
  let w := mkConnected
  let bob := w.idOf 1
  let (w, c1) := w.call 0 (.use .conference bob (some (mkNodeId 777)))
  let (w, _) := w.call 0 (.use .conference bob none)
  let keptKey := (w.call 0 (.nodeId bob)).2.join == some (w.dhtOf 1)
  let (w, r1) := w.call 0 (.release .conference bob)
  let (w, r2) := w.call 0 (.release .conference bob)
  let (w, r3) := w.call 0 (.release .conference bob)
  let (w, r4) := w.call 0 (.release .conference bob)
  let stillUp := w.stateOf 0 bob == some "established"
  let (w, r5) := w.call 0 (.release .messaging bob)
  let w := w.runFor (.millis 500)
  let bobDown := (w.node? 1).any fun n =>
    n.events.any fun | .down _ _ => true | _ => false
  -- Adopt hint when existing peer has no node ID.
  let w2 := World.mkPair
  let w2 := w2.call' 0 (.use .messaging (w2.idOf 1) none)
  let w2 := w2.call' 0 (.use .conference (w2.idOf 1) (some (w2.dhtOf 1)))
  let adopted := (w2.call 0 (.nodeId (w2.idOf 1))).2.join == some (w2.dhtOf 1)
  -- Reject self.
  let (w3, selfConnectionOf) := World.mkPair.call 0 (.use .messaging (World.mkPair.idOf 0) none)
  let selfAbsent := (w3.node? 0).any fun n => n.state.peers.isEmpty
  [ equal "use returns existing session" (c1.bind (·.session) |>.isSome) true
  , equal "use does not overwrite existing nodeId" keptKey true
  , equal "conference over-release cannot drop messaging"
      (r1, r2, r3, r4, stillUp) (some false, some false, some false, some false, true)
  , equal "messaging release closes and kills peer"
      (r5, w.stateOf 0 bob, w.stateOf 1 (w.idOf 0), bobDown) (some true, none, none, true)
  , equal "use adopts nodeId when none" adopted true
  , equal "use rejects selfId"
      (selfConnectionOf, selfAbsent) (some { session := none, dataReady := false }, true) ]

private def testSecurityAndEdgeCases : List Check :=
  -- 1. 0x19 with reflected own cookie stays in requesting.
  let w := World.mkPair
  let w := w.call' 0 (.use .messaging (w.idOf 1) (some (w.dhtOf 1)))
  let reflectedStays :=
    match w.node? 0, w.node? 1 with
    | some a, some b =>
      match (a.state.peers.get? b.idPub).bind (·.session) with
      | some { state := .requesting r, .. } =>
        let e := Test.FakeCrypto.entropyOfNat 500
        let (ownCookie?, e) := a.state.jar.makeWith t0 b.idPub b.nodePub e
        match ownCookie?, b.nodeSec.shared a.nodePub with
        | some c, some sh =>
          let (nonce, sealed, _) := sh.sealFresh (CookieResponseContents.mk c r.cookieEcho) e
          let wire := Wire.encode (SessionPacket.cookieResponse ⟨nonce, sealed⟩)
          let w' := w.hear 0 (.inl (.datagram .session 0x19 b.addr (some b.nodePub) wire))
          w'.stateOf 0 b.idPub == some "requesting"
        | _, _ => false
      | _ => false
    | _, _ => false
  -- 2. validPeerHandshake rejects matching sessionKey and matching baseNonce.
  let (sameKeyBad, sameNonceBad, diffOk) :=
    match w.node? 0, w.node? 1 with
    | some a, some b =>
      let e := Test.FakeCrypto.entropyOfNat 501
      let (sk1, e) := e.secretKey (role := .session)
      let (sk2, e) := e.secretKey (role := .session)
      let (n1, e) := e.nonce
      let (n2, e) := e.nonce
      let (bc?, _) := b.state.jar.makeWith t0 a.idPub a.nodePub e
      match bc? with
      | none => (false, false, false)
      | some bc =>
        let o1 : Opened ByteArray := ⟨b.idPub, b.nodePub, n2, sk1.publicKey, bc⟩
        let o2 : Opened ByteArray := ⟨b.idPub, b.nodePub, n1, sk2.publicKey, bc⟩
        let o3 : Opened ByteArray := ⟨b.idPub, b.nodePub, n2, sk2.publicKey, bc⟩
        ( !Session.validPeerHandshake a.state.jar sk1.publicKey n1 o1
        , !Session.validPeerHandshake a.state.jar sk1.publicKey n1 o2
        , Session.validPeerHandshake a.state.jar sk1.publicKey n1 o3 )
    | _, _ => (false, false, false)
  -- 3. Invalid kind (5) in unconfirmed does not promote to established.
  let invalidTypeStays :=
    let e := Test.FakeCrypto.entropyOfNat 502
    let (skA, e) := e.secretKey (role := .session)
    let (skB, e) := e.secretKey (role := .session)
    let (seedA, e) := e.nonceSeed
    let (seedB, e) := e.nonceSeed
    let (dummyC, e) := e.bytes cookieSize
    let (dummyN, _) := e.nonce
    match skA.shared (skB.publicKey (β := ByteArray)) with
    | none => false
    | some sh =>
      let chA := Channel.startClassic sh seedA seedB.base
      let chB := Channel.startClassic sh seedB seedA.base
      let dummyHs : Handshake ByteArray :=
        ⟨⟨Fixed.ofConcrete dummyC⟩, dummyN, ⟨.empty⟩⟩
      let u : Unconfirmed ByteArray Sec :=
        { kind := .classic
            { sessionSecret := skA, sessionPub := skA.publicKey, baseNonce := seedA.base
              peerSessionKey := skB.publicKey, peerBaseNonce := seedB.base
              pending := { packet := dummyHs } }
          channel := chA, lastRequest := t0 }
      match chB.seal 0 0 5 .empty with
      | none => false
      | some (pkt, _) =>
        match (Session.unconfirmed u).onData pkt t0 with
        | .authenticatedInvalid (.unconfirmed _) => true
        | _ => false
  -- 4. The same 0x1b again doesn't trigger Overlay.EndpointOp.authenticated.
  let wc := mkConnected
  let wc := wc.call' 0 (.send (wc.idOf 1) .unpaced 64 (.mk #[42]))
  let dupAuthOk :=
    match wc.queue[0]? with
    | none => false
    | some m =>
      let wc := wc.deliver 10
      let before := ((wc.node? 1).map (·.lower.authCount)).getD 0
      let wc := wc.deliverOne m
      let after := ((wc.node? 1).map (·.lower.authCount)).getD 0
      after == before && (wc.reliableOf 1).length == 1
  -- 5. 0x19 from OOB accepted for both assigned = false and assigned = true.
  let oob19 (tied : Bool) : Bool :=
    let wo := World.mkPair {} .tcp
    let wo := wo.call' 0 (.use .messaging (wo.idOf 1) (some (wo.dhtOf 1)))
    match wo.queue[0]? with
    | none => false
    | some reqMsg =>
      let wo := { wo with queue := #[] }
      let wo := wo.hear 1 (.inl (.nodeRelayed (.oob relayKey (wo.dhtOf 0) tied) reqMsg.data))
      match wo.queue[0]? with
      | none => false
      | some respMsg =>
        let wo := wo.hear 0 (.inl (.nodeRelayed (.oob relayKey (wo.dhtOf 1) tied) respMsg.data))
        wo.stateOf 0 (wo.idOf 1) == some "offered"
  -- 6. 0x1a from OOB with mismatched sender is rejected; NAT port reuse works.
  let (oobMismatchRejected, natReuseOk, addrsWithCopy) : Bool × Bool × List (Option SocketAddr) :=
    let wn := World.mkPair { handshakeMode := .classic }
    let wn := wn.call' 1 (.use .messaging (wn.idOf 0) none)
    let wn := wn.call' 0 (.use .messaging (wn.idOf 1) (some (wn.dhtOf 1)))
    -- Deliver 0x18 (0 -> 1) and 0x19 (1 -> 0) to get 0x1a in queue.
    let wn := wn.deliver 2
    match wn.queue[0]? with
    | none => (false, false, [])
    | some hsMsg =>
      let wrongSender := mkNodeId 888
      let bad := wn.hear 1 (.inl (.nodeRelayed (.oob relayKey wrongSender false) hsMsg.data))
      let good := wn.hear 1 (.inl (.datagram .session 0x1a (mkAddr 99) (some wrongSender) hsMsg.data))
      -- Somebody sends a copy from another address.
      let copied := good.hear 1 (.inl (.datagram .session 0x1a (mkAddr 98) none hsMsg.data))
      ( bad.stateOf 1 (wn.idOf 0) == none
      , good.stateOf 1 (wn.idOf 0) == some "unconfirmed"
      , [good, copied].map fun (w : World) =>
          (w.node? 1).bind fun n => n.lower.knownAddrs[w.dhtOf 0]? )
  -- 7. 0x1a with new nodeId replaces old session, clears stale addr, bumps epoch.
  let rekeyOk :=
    let wr := mkConnected
    let oldDht := wr.dhtOf 0
    let oldEpoch := (wr.node? 1).bind fun n =>
      (n.state.peers.get? (wr.idOf 0)).bind (·.session) |>.map (·.epoch)
    match wr.node? 0, wr.node? 1 with
    | some a0, some b0 =>
      let aNew := mkSimNode 0 707 {} .udp (some a0.idSec)
      let aNew := { aNew with
        addr := mkAddr 55
        lower := { aNew.lower with knownAddrs := aNew.lower.knownAddrs.insert b0.nodePub b0.addr } }
      let wr := { wr with nodes := wr.nodes.setIfInBounds 0 aNew }
      let wr := wr.call' 0 (.use .messaging b0.idPub (some b0.nodePub))
      let wr := wr.runFor (.millis 200)
      let newEpoch := (wr.node? 1).bind fun n =>
        (n.state.peers.get? a0.idPub).bind (·.session) |>.map (·.epoch)
      let removedOld := (wr.node? 1).any fun n => n.lower.removedPeers.contains oldDht
      let sawDown := (wr.node? 1).any fun n => n.events.any fun | .down _ _ => true | _ => false
      let newAddr := (wr.node? 1).bind fun n => (n.state.peers.get? a0.idPub).bind (·.dhtAddr)
      wr.stateOf 1 a0.idPub == some "established"
        && removedOld && sawDown && newEpoch != oldEpoch && newAddr == some (mkAddr 55)
    | _, _ => false
  -- 8. sendUnreliable refused in unconfirmed; badKind refused; failed send advances nonce.
  let (_, bad16) := mkConnected.call 0 (.send (mkConnected.idOf 1) .unpaced 16 .empty)
  let (_, bad17) := mkConnected.call 0 (.send (mkConnected.idOf 1) .unpaced 17 .empty)
  let (_, badUnreliable) := mkConnected.call 0 (.sendUnreliable (mkConnected.idOf 1) 64 .empty)
  let wb := mkConnected.setMode 0 .blocked
  let nonceOf (w : World) : Option (Nonce ByteArray) :=
    (w.node? 0).bind fun n =>
      match (n.state.peers.get? (w.idOf 1)).bind PeerEntry.established? with
      | some (e, _) => some e.channel.nextNonce
      | none => none
  let nBefore := nonceOf wb
  let (wb', unreliableRes) := wb.call 0 (.sendUnreliable (wb.idOf 1) 200 (.mk #[1]))
  let nAfter := nonceOf wb'
  let earlyUnreliable :=
    let we := World.mkPair
    let we := we.call' 1 (.use .messaging (we.idOf 0) none)
    let we := we.call' 0 (.use .messaging (we.idOf 1) (some (we.dhtOf 1)))
    let we := we.deliver 3
    (we.stateOf 1 (we.idOf 0), errOf (we.call 1 (.sendUnreliable (we.idOf 0) 200 (.mk #[1]))).2)
  [ equal "reflected 0x19 stays requesting" reflectedStays true
  , equal "rejects matching sessionKey" sameKeyBad true
  , equal "rejects matching baseNonce" sameNonceBad true
  , equal "accepts distinct peer material" diffOk true
  , equal "invalid 0x1b kind stays unconfirmed" invalidTypeStays true
  , equal "duplicate 0x1b not authenticated" dupAuthOk true
  , equal "OOB 0x19 accepted unassigned" (oob19 false) true
  , equal "OOB 0x19 accepted assigned" (oob19 true) true
  , equal "OOB 0x1a rejects wrong sender" oobMismatchRejected true
  , equal "NAT port reuse resolves 0x1a by cookie" natReuseOk true
  , equal "a copy of the handshake doesn't change the address" addrsWithCopy
      [some (mkAddr 99), some (mkAddr 99)]
  , equal "new nodeId replaces session and bumps epoch" rekeyOk true
  , equal "send rejects internal 16 and 17"
      (errOf bad16, errOf bad17) (some .badType, some .badType)
  , equal "sendUnreliable rejects reliable kind" (errOf badUnreliable) (some .badType)
  , equal "sendUnreliable refused when unconfirmed" earlyUnreliable (some "unconfirmed", some .notEstablished)
  , equal "failed sendUnreliable returns noRoute and advances nonce"
      (errOf unreliableRes, nBefore.map (·.add 1) == nAfter) (some .noRoute, true) ]

private def testRelaysExpiryAndSelfConnection : List Check × Nat × Bool :=
  -- Relay sharing: paused when empty, resumes on sharedRelays, does not pollute the peer entry's
  -- relays, wraps.
  let w := mkConnected
  let bob := w.idOf 1
  let shareDueEmpty := (w.node? 0).bind fun n =>
    (n.state.peers.get? bob).bind (peerDeadlines.due .shareRelays)
  let r1 : NodeInfo ByteArray := ⟨mkAddr 11, mkNodeId 11⟩
  let r2 : NodeInfo ByteArray := ⟨mkAddr 12, mkNodeId 12⟩
  let r3 : NodeInfo ByteArray := ⟨mkAddr 13, mkNodeId 13⟩
  let r4 : NodeInfo ByteArray := ⟨mkAddr 14, mkNodeId 14⟩
  let w := w.hear 0 (.inl (.sharedRelays #[r1, r2, r3, r4] #[]))
  let w := w.deliver 20
  let aliceOwnStored := ((w.node? 0).bind fun n => (n.state.peers.get? bob).map (·.relays.size)).getD 99
  let aliceIdx := ((w.node? 0).bind fun n => (n.state.peers.get? bob).map (·.relaysIndex)).getD 99
  let bobGot := ((w.node? 1).bind fun n => (n.state.peers.get? (w.idOf 0)).map (·.relays.size)).getD 0
  let w2 := w.runFor (.seconds 120)
  let aliceIdx2 := ((w2.node? 0).bind fun n => (n.state.peers.get? bob).map (·.relaysIndex)).getD 99
  let bobGot2 := ((w2.node? 1).bind fun n => (n.state.peers.get? (w2.idOf 0)).map (·.relays.size)).getD 0
  -- Incoming 17 with 4 relays keeps first 3 via decodePrefix.
  let fourCodec : Codec ByteArray .toEnd (Array (AnyNode ByteArray)) :=
    Codec.untilEnd 4 (Wire.codec (β := ByteArray) (α := AnyNode ByteArray))
  let fourBytes := fourCodec.encode (#[r1, r2, r3, r4].map AnyNode.ofTcp)
  let decoded3 := (Codec.decodePrefix sharedRelayBatch
    (Wire.codec (β := ByteArray) (α := AnyNode ByteArray)) fourBytes).size
  -- Loopback relay rewrite.
  let wl := World.mkPair {} .blocked
  let wl := wl.call' 0 (.use .messaging (wl.idOf 1) (some (wl.dhtOf 1)))
  let bobDht := wl.dhtOf 1
  let selfDht := wl.dhtOf 0
  let wl := wl.hear 0 (.inr (.relay (wl.idOf 1) ⟨loopbackAddr 443, bobDht⟩))
  let skippedNoAddr := ((wl.node? 0).bind fun n =>
    (n.state.peers.get? (wl.idOf 1)).map (·.relays.size)).getD 99
  let wl := wl.hear 0 (.inr (.relay (wl.idOf 1) ⟨loopbackAddr 444, selfDht⟩))
  let keptSelf := ((wl.node? 0).bind fun n =>
    (n.state.peers.get? (wl.idOf 1)).map (·.relays.size)).getD 0
  let wl := wl.hear 0 (.inl (.nodePeerRoute bobDht none (some (mkAddr 77 33445))))
  let wl := wl.hear 0 (.inr (.relay (wl.idOf 1) ⟨loopbackAddr 443, bobDht⟩))
  let rewritten := (wl.node? 0).bind fun n =>
    (n.state.peers.get? (wl.idOf 1)).bind fun l =>
      (l.relays.find? (·.key == bobDht)).map (·.addr)
  -- nodeId expiry (122 s) closes in-progress session and removes from overlay.
  let we := World.mkPair {} .blocked
  let we := we.call' 0 (.use .messaging (we.idOf 1) (some (we.dhtOf 1)))
  let we := we.runFor (.seconds 122)
  let expiredOk := we.stateOf 0 (we.idOf 1) == none
    && (we.node? 0).any fun n =>
      n.lower.removedPeers.contains (we.dhtOf 1)
        && n.lower.rvCleared.contains (we.idOf 1)
        && ((n.state.peers.get? (we.idOf 1)).bind (·.nodeId)).isNone
  -- We try the old node ID again after we were cut off, but not if only the contact was silent.
  let nodeIdOf (w : World) : Option (PublicKey ByteArray .node) :=
    (w.node? 0).bind fun n => (n.state.peers.get? (w.idOf 1)).bind (·.nodeId)
  let reachAgain (w : World) : World :=
    (w.hear 0 (.inl (.dhtReach {}))).hear 0 (.inl (.dhtReach { connected := true }))
  let connected := (World.mkPair {} .blocked).hear 0 (.inl (.dhtReach { connected := true }))
  let gone := connected.call' 0 (.use .messaging (connected.idOf 1) (some (connected.dhtOf 1)))
  let gone := gone.runFor (.seconds 122)
  let afterOutage := (nodeIdOf (reachAgain we), nodeIdOf (reachAgain gone))
  -- selfConnection transitions, emitted only on change.
  let ws := World.mkPair
  let ws := ws.hear 0 (.inl (.dhtReach { connected := true, beyondLan := true }))
  let ws := ws.hear 0 (.inr (.announced true))
  let ws := ws.hear 0 (.inr (.announced true))
  let ws := ws.hear 0 (.inl (.dhtReach { connected := true, beyondLan := false }))
  let ws := ws.hear 0 (.inr (.announced false))
  let selfEvs := match ws.node? 0 with
    | none => []
    | some n => (n.events.filterMap fun | .selfConnection r => some r | _ => none).toList
  ( [ equal "shareRelays paused when empty" shareDueEmpty none
    , equal "own shared relays not stored in the peer entry's relays" aliceOwnStored 0
    , equal "relaysIndex advances and wraps" (aliceIdx, aliceIdx2) (3, 2)
    , equal "peer receives 3 then all 4 shared relays" (bobGot, bobGot2) (3, 4)
    , equal "incoming 4 relays truncated to 3" decoded3 3
    , equal "loopback relay skipped without dhtAddr" skippedNoAddr 0
    , equal "loopback relay for selfNode kept" keptSelf 1
    , equal "loopback relay rewritten to dhtAddr IP" rewritten (some (mkAddr 77 443))
    , equal "nodeId expires and removes endpoint peer" expiredOk true
    , equal "nodeId is back after we were cut off" afterOutage (some (we.dhtOf 1), none)
    , equal "selfConnection transitions" selfEvs [some .udp, some .tcp, none] ]
  , w2.fireViolations + we.fireViolations, w2.indexBad || we.indexBad )

/-- Note down a packet that leaves at this time. -/
private def leaving (time : Time) : Option Departure :=
  some { time, arrived := 0, heard := time, newest := time, idle := false }

private def testDelivery : List Check :=
  -- Karn's rule and stale ack in Delivery.
  let d0 : Delivery ByteArray := Delivery.init t0
  let (d1, karnOk, staleOk) :=
    let d := d0.append 64 (.mk #[1]) t0 (leaving t0) true
    let d := d.markSendResult 0 t0 (leaving (t0 + Duration.millis 10)) true
    let (d, st) := d.applyAck 1
    let noSample := match st with | .advanced 1 r => r.newest.isSome && r.once.isNone | _ => false
    let (_, stOld) := d.applyAck 0
    let (_, stFar) := d.applyAck 5
    (d, noSample, stOld == AckStatus.stale && stFar == AckStatus.invalid)
  -- Priority reservations.
  let atFree (free : Nat) : Delivery ByteArray :=
    let w := (SeqWindow.ofRange? 0 (windowCapacity - free).toUInt32).getD .empty
    { d1 with send := w }
  let accepts (free : Nat) (cls : SendClass) (budget : Nat) : Bool :=
    ((atFree free).refusal? cls .empty budget).isNone
  -- Count the packets to send again and the lost ones.
  let asked (since : Time) : Nat × Nat :=
    let d := (List.range 5).foldl (init := d0) fun d _ =>
      d.append 64 (.mk #[1]) t0 (leaving t0) true
    let answer := d.applyRequest (.mk #[1, 1, 1, 1, 1]) (t0 + Duration.seconds 10) since
      fun _ => .seconds 1
    answer.elim (0, 0) fun (d, outcome) => (d.unsent.size, outcome.report.lost)
  -- Request vectors.
  let requestFor (w : SeqWindow Unit) : ByteArray :=
    ByteArray.empty.push dataRequest ++ Delivery.requestPayload w
  let rw1 := ((SeqWindow.empty (α := Unit) 0).insert 2 ()).bind (·.insert 5 ()) |>.getD .empty
  let rw2 := ((SeqWindow.empty (α := Unit) 0).insert 300 ()).getD .empty
  let rw3 := ((List.range 255).foldlM (fun (w : SeqWindow Unit) i => w.insert i.toUInt32 ())
    (SeqWindow.empty (α := Unit) 0)).bind (·.insert 256 ()) |>.getD .empty
  [ equal "Karn's rule skips retransmitted packet" karnOk true
  , equal "stale ack vs invalid ack" staleOk true
  , equal "paced reservation boundary"
      (accepts 16 .paced 64, accepts 17 .paced 64)
      (false, true)
  , equal "unpaced reservation boundary"
      (accepts 2 .unpaced 0, accepts 3 .unpaced 0)
      (false, true)
  , equal "alive uses final 2 slots"
      (accepts 2 .alive 0, accepts 0 .alive 0)
      (true, false)
  , equal "packets that left before a silence go again, but don't count as lost"
      (asked t0, asked (t0 + Duration.seconds 9)) ((5, 5), (5, 0))
  , equal "request for missing packets" (toHex (requestFor rw1)) "0101010201"
  , equal "request with a long gap" (requestFor rw2).size (1 + 300)
  , equal "request skips 255 present slots" (toHex (requestFor rw3)) "010001"
  -- The room is for all packets. A peer can leave a gap and send many keep-alives.
  , equal "a shrunk window holds back dataAlive as well"
      ( (d0.insertReliable 100 dataAlive .empty t0 64).isNone
      , (d0.insertReliable 100 64 .empty t0 64).isNone )
      (true, true) ]

private def testNonceRewind : List Check :=
  let e := Test.FakeCrypto.entropyOfNat 600
  let (skLocal, e) := e.secretKey (role := .session)
  let (skA, e) := e.secretKey (role := .session)
  let (skB, e) := e.secretKey (role := .session)
  let (seedLocal, e) := e.nonceSeed
  let (seedA, e) := e.nonceSeed
  let (seedB, e) := e.nonceSeed
  let (jarKeyLocal, e) := e.sharedKey
  let (jarKeyPeer, e) := e.sharedKey
  let (peerIdSec, e) := e.secretKey (role := .identity)
  let (peerDhtSec, e) := e.secretKey (role := .node)
  let (localIdSec, e) := e.secretKey (role := .identity)
  let (localDhtSec, e) := e.secretKey (role := .node)
  let (dummyC, e) := e.bytes cookieSize
  let (dummyN, e) := e.nonce
  let jarLocal := CookieJar.mk jarKeyLocal
  let jarPeer := CookieJar.mk jarKeyPeer
  let peerId : PublicKey ByteArray .identity := peerIdSec.publicKey
  let peerDht : PublicKey ByteArray .node := peerDhtSec.publicKey
  let (peerCookie?, _) :=
    jarPeer.makeWith t0 localIdSec.publicKey localDhtSec.publicKey e
  let res := do
    let peerCookie ← peerCookie?
    let shA ← skLocal.shared (skA.publicKey (β := ByteArray))
    let shB ← skLocal.shared (skB.publicKey (β := ByteArray))
    let ch0 := Channel.startClassic shA seedLocal seedA.base
    let dummyHs : Handshake ByteArray := ⟨⟨Fixed.ofConcrete dummyC⟩, dummyN, ⟨.empty⟩⟩
    let c0 : ClassicUnconfirmed ByteArray Sec :=
      { sessionSecret := skLocal, sessionPub := skLocal.publicKey, baseNonce := seedLocal.base
        peerSessionKey := skA.publicKey, peerBaseNonce := seedA.base
        pending := { packet := dummyHs } }
    let u0 : Unconfirmed ByteArray Sec :=
      { kind := .classic c0, channel := ch0, lastRequest := t0 }
    let (pkt1, u1) ← u0.sealRequest
    let openB : Opened ByteArray := ⟨peerId, peerDht, seedB.base, skB.publicKey, peerCookie⟩
    let openA : Opened ByteArray := ⟨peerId, peerDht, seedA.base, skA.publicKey, peerCookie⟩
    let openADiffNonce : Opened ByteArray :=
      ⟨peerId, peerDht, seedB.base, skA.publicKey, peerCookie⟩
    let (uSame, rkSame) ← Session.onHandshakeUnconfirmed u1 jarLocal openADiffNonce
    let (u2, rk1) ← Session.onHandshakeUnconfirmed u1 jarLocal openB
    let (pkt2, u3) ← u2.sealRequest
    let (u4, rk2) ← Session.onHandshakeUnconfirmed u3 jarLocal openA
    let (pkt3, u5) ← u4.sealRequest
    let chPeerB := Channel.startClassic shB seedB seedLocal.base
    let chPeerA := Channel.startClassic shA seedA seedLocal.base
    let bOpens := (chPeerB.open pkt2) matches .ok ..
    let aOpens := (chPeerA.open pkt3) matches .ok ..
    let sameBase := match uSame.kind with | .classic c => c.peerBaseNonce == seedA.base | _ => false
    let sameKeyKept := !rkSame
      && uSame.channel.nextNonce == u1.channel.nextNonce
      && uSame.channel.recvBase == u1.channel.recvBase
      && sameBase
      && u5.channel.handshake == HandshakeKind.classic
    -- An authenticated invalid frame far ahead must not shift receiver.base while unconfirmed.
    let earlyBase := seedA.base.add (2 ^ 192 - 50000)
    let chEarly := Channel.startClassic shA seedLocal earlyBase
    let uEarly := { u0 with kind := .classic { c0 with peerBaseNonce := earlyBase }, channel := chEarly }
    let (badPkt, _) ← chPeerA.seal 0 0 5 .empty
    let wouldAdvance :=
      match chEarly.open badPkt with
      | .ok _ chAdv => chAdv.recvBase != earlyBase
      | _ => false
    let invalidKeepsBase :=
      wouldAdvance &&
        match (Session.unconfirmed uEarly).onData badPkt t0 with
        | .authenticatedInvalid (.unconfirmed uAfter) =>
          uAfter.channel.recvBase == earlyBase
        | _ => false
    some
      ( ( rk1 && rk2
        , u2.channel.nextNonce == u1.channel.nextNonce
        , u4.channel.nextNonce == u3.channel.nextNonce
        , u5.channel.nextNonce == seedLocal.base.add 3
        , pkt3.nonceTail != pkt1.nonceTail
        , bOpens && aOpens )
      , sameKeyKept
      , invalidKeepsBase )
  [ equal "item 1: unconfirmed rekey A-B-A keeps sender nonce"
      (res.map (·.1)) (some (true, true, true, true, true, true))
  , equal "item 1: same sessionKey keeps receiver and ignores baseNonce change"
      (res.map (·.2.1)) (some true)
  , equal "item 1: invalid 0x1b keeps unconfirmed receiver base"
      (res.map (·.2.2)) (some true) ]

private def testLostLastPacketTcp : List Check × Nat × Bool :=
  let d0 : Delivery ByteArray := Delivery.init t0
  let idleUnitDue := d0.requestDue (.seconds 1) (.seconds 2) (some .tcp) false ⟨0⟩
  let unackedUnitDue :=
    (d0.append 64 (.mk #[1]) t0 (leaving t0) false).requestDue (.seconds 1) (.seconds 2)
      (some .tcp) false ⟨0⟩
  let w0 := World.connectPair {} .tcp
  let reqDueOf (w : World) : Option Interval :=
    (w.node? 0).bind fun n =>
      (n.state.peers.get? (w.idOf 1)).bind (peerDeadlines.due .request)
  let idleBefore := reqDueOf w0
  let w := { w0 with lose := fun _ => true }
  let w := w.call' 0 (.send (w.idOf 1) .unpaced 64 (.mk #[0xaa, 0xbb]))
  let w := { w with lose := fun _ => false }
  let dueWhileLost := reqDueOf w
  let w := w.runFor (.millis 2500)
  let repaired := w.reliableOf 1
  let idleAfter := reqDueOf w
  -- After sitting idle, a normal TCP send must not trigger an immediate extra request.
  let wQuiet := w.runFor (.seconds 3)
  let wSend := wQuiet.call' 0 (.send (wQuiet.idOf 1) .unpaced 64 (.mk #[0xcc]))
  let noInstantReq := (reqDueOf wSend).all fun win => win.earliest > wSend.now
  ( [ equal "item 4: idle TCP unit requestDue is none" idleUnitDue none
    , equal "item 4: unacked TCP unit requestDue at 1 s"
        unackedUnitDue (some (Interval.at (t0 + Duration.seconds 1)))
    , equal "item 4: idle TCP requestDue before send" idleBefore none
    , equal "item 4: lost last TCP packet arms requestDue" dueWhileLost.isSome true
    , equal "item 4: lost last TCP packet repaired within 2.5 s"
        repaired [.mk #[0xaa, 0xbb]]
    , equal "item 4: idle TCP requestDue returns to none" idleAfter none
    , equal "item 4: fresh TCP send schedules request in the future" noInstantReq true ]
  , wSend.fireViolations, wSend.indexBad )

private def testNodeIdOwnership : List Check × Nat × Bool :=
  -- (a) Unauthenticated claim by Carol or Dave cannot displace Alice.
  let w := World.mkTrio
  let aliceId := w.idOf 0
  let bobId := w.idOf 1
  let carolId := w.idOf 2
  let aliceDht := w.dhtOf 0
  let bobDht := w.dhtOf 1
  let daveId : PublicKey ByteArray .identity :=
    ((Test.FakeCrypto.entropyOfNat 304).secretKey (role := .identity)).1.publicKey
  let w := w.call' 1 (.use .messaging aliceId none)
  let w := w.call' 1 (.use .messaging carolId none)
  let w := w.call' 0 (.use .messaging bobId (some bobDht))
  let w := w.runFor (.millis 200)
  let w := w.hear 1 (.inr (.nodeId carolId aliceDht))
  let w := w.call' 1 (.use .conference carolId (some aliceDht))
  let w := w.call' 1 (.use .messaging daveId (some aliceDht))
  let ownerAfterClaim := (w.node? 1).bind fun n => n.state.dhtOwner? aliceDht
  let carolKey := (w.call 1 (.nodeId carolId)).2.join
  let daveKey := (w.call 1 (.nodeId daveId)).2.join
  let w := w.call' 1 (.release .conference carolId)
  let w := w.call' 1 (.release .messaging carolId)
  let w := w.call' 1 (.release .messaging daveId)
  let removedAlice := (w.node? 1).any fun n => n.lower.removedPeers.contains aliceDht
  let stillInEndpoint := (w.node? 1).any fun n => n.lower.endpointPeers.contains aliceDht
  let w := (w.call' 0 (.send bobId .unpaced 64 (.mk #[0x55]))).runFor (.millis 200)
  let aliceStillWorks := w.stateOf 1 aliceId == some "established"
    && w.reliableOf 1 == [.mk #[0x55]]
  -- Claiming our own node ID is rejected.
  let ws := w.call' 1 (.use .messaging daveId (some bobDht))
  let ws := ws.hear 1 (.inr (.nodeId daveId bobDht))
  let selfKeyRejected := (ws.call 1 (.nodeId daveId)).2.join == none
    && ((ws.node? 1).bind fun n => n.state.dhtOwner? bobDht) == none
  -- (b) Verified 0x1a handshake from Carol holding Alice's node ID displaces Alice cleanly.
  let wb0 := World.connectPair
  let (dispOk, releaseSafe, carolMsgOk, wbV, wbB) :=
    match wb0.node? 0, wb0.node? 1 with
    | some a0, some b0 =>
      let c0 := mkSimNode 2 305 {} .udp none (some a0.nodeSec)
      let c0 := { c0 with
        lower := { c0.lower with knownAddrs := c0.lower.knownAddrs.insert b0.nodePub b0.addr } }
      let wb := { wb0 with nodes := wb0.nodes.push c0 }
      let wb := wb.call' 1 (.use .messaging c0.idPub none)
      let wb := wb.call' 2 (.use .messaging b0.idPub (some b0.nodePub))
      let wb := wb.runFor (.millis 200)
      let ownerIsCarol := ((wb.node? 1).bind fun n => n.state.dhtOwner? a0.nodePub) == some c0.idPub
      let carolUp := wb.stateOf 1 c0.idPub == some "established"
      let aliceDownState := wb.stateOf 1 a0.idPub == none
      let aliceDownEv : Bool := (wb.node? 1).any fun (n : SimNode) =>
        n.events.any (fun (ev : PEvent) => match ev with | .down k _ => k == a0.idPub | _ => false)
          && n.events.any (fun (ev : PEvent) => match ev with | .route k none => k == a0.idPub | _ => false)
          && n.events.any (fun (ev : PEvent) => match ev with | .addr k none => k == a0.idPub | _ => false)
      let aliceCleared : Bool := (wb.node? 1).any fun (n : SimNode) =>
        match n.state.peers.get? a0.idPub with
        | some l =>
          l.nodeId.isNone && l.route.isNone && l.dhtAddr.isNone
            && n.lower.rvCleared.contains a0.idPub
        | none => false
      let remBefore := ((wb.node? 1).map fun (n : SimNode) => n.lower.removedPeers.size).getD 0
      let wb : World := wb.call' 1 (.release .messaging a0.idPub)
      let remAfter := ((wb.node? 1).map fun (n : SimNode) => n.lower.removedPeers.size).getD 99
      let endpointKept := (wb.node? 1).any fun (n : SimNode) => n.lower.endpointPeers.contains a0.nodePub
      let wb : World := (wb.call' 2 (.send b0.idPub .unpaced 64 (ByteArray.mk #[0x77]))).runFor (.millis 200)
      let gotCarol := wb.reliableOf 1 == [ByteArray.mk #[0x77]]
      ( (ownerIsCarol, carolUp, aliceDownState, aliceDownEv, aliceCleared)
      , remAfter == remBefore && endpointKept
      , gotCarol
      , wb.fireViolations, wb.indexBad )
    | _, _ => ((false, false, false, false, false), false, false, 0, true)
  -- (c) Verified 0x1a arriving on a routed relay preserves the endpoint entry.
  let wt0 := World.connectPair {} .tcp
  let relayKeepOk :=
    match wt0.node? 0, wt0.node? 1 with
    | some a0, some b0 =>
      let c0 := mkSimNode 2 306 {} .tcp none (some a0.nodeSec)
      let e := Test.FakeCrypto.entropyOfNat 307
      let (ck?, e) := b0.state.jar.makeWith wt0.now c0.idPub a0.nodePub e
      let (skC, e) := e.secretKey (role := .session)
      let (seedC, e) := e.nonceSeed
      match ck? with
      | none => false
      | some ck =>
        let (hs?, _) := makeHandshakeWith c0.state.jar wt0.now c0.idSec ck seedC.base
          skC.publicKey b0.idPub b0.nodePub e
        match hs? with
        | none => false
        | some hs =>
          let wt : World := wt0.call' 1 (.use .messaging c0.idPub none)
          let wire : ByteArray := Wire.encode (SessionPacket.handshake hs)
          let wt : World := wt.hear 1 (.inl (.nodeRelayed (.relay relayKey a0.nodePub) wire))
          let notRemoved := (wt.node? 1).any fun (n : SimNode) =>
            !n.lower.removedPeers.contains a0.nodePub
          let ownerC := ((wt.node? 1).bind fun n => n.state.dhtOwner? a0.nodePub) == some c0.idPub
          notRemoved && ownerC && wt.stateOf 1 a0.idPub == none
            && wt.stateOf 1 c0.idPub == some "unconfirmed"
    | _, _ => false
  ( [ equal "item 6a: unauthenticated claim keeps first owner" ownerAfterClaim (some aliceId)
    , equal "item 6a: claimants stay without node ID" (carolKey, daveKey) (none, none)
    , equal "item 6a: releasing claimants keeps owner in overlay"
        (removedAlice, stillInEndpoint) (false, true)
    , equal "item 6a: owner stays online and delivers messages" aliceStillWorks true
    , equal "item 6a: claiming self node ID rejected" selfKeyRejected true
    , equal "item 6b: verified 0x1a displaces previous owner cleanly"
        dispOk (true, true, true, true, true)
    , equal "item 6b: releasing displaced owner keeps endpoint peer" releaseSafe true
    , equal "item 6b: new owner delivers messages" carolMsgOk true
    , equal "item 6c: verified 0x1a on routed relay keeps endpoint entry" relayKeepOk true ]
  , ws.fireViolations + wbV, ws.indexBad || wbB )

/-- Node 1 sends files to one of the others, then to both. -/
private def testLoad : List Check × Nat × Bool :=
  let w := World.mkTrio
  let w := [0, 2].foldl (init := w) fun w i =>
    (w.call' 1 (.use .messaging (w.idOf i) (some (w.dhtOf i)))).call' i
      (.use .messaging (w.idOf 1) (some (w.dhtOf 1)))
  let w := w.runFor (.millis 200)
  let send (w : World) (i : Nat) := w.call' 1 (.send (w.idOf i) .paced 82 (.mk #[1]))
  let loads (w : World) : List Load :=
    (w.node? 1).toList.flatMap fun n => [0, 2].map fun i => n.state.load (w.idOf i) w.now
  let one := send w 0
  let both := send one 2
  let call := both.call' 1 (.sendUnreliable (w.idOf 0) 200 (.mk #[1]))
  ( [ equal "sends no files yet" (loads w) [.normal, .normal]
    , equal "knows if somebody else gets files" (loads one) [.normal, .severalFiles]
    , equal "knows if both get files" (loads both) [.severalFiles, .severalFiles]
    , equal "forgets files after a second" (loads (both.runFor (.millis 1100))) [.normal, .normal]
    , equal "a call matters more" (loads call) [.call, .call] ]
  , call.fireViolations, call.indexBad )

/-- Nothing is on the way. -/
private def idle : Flight := { packets := 0, missing := false }

/-- Wake up whenever the pacing asks for it. Send all packets that it allows if `consume` is set.
Returns the number of wake-ups and packets, and whether each wake-up obeyed the fire law. -/
private def simPacing (consume : Bool) (limit : Time) :
    Nat → Pacing → Nat → Nat → Bool → Nat × Nat × Bool
  | 0, _, wakes, sent, ok => (wakes, sent, ok)
  | fuel + 1, p, wakes, sent, ok =>
    match p.due idle false with
    | none => (wakes, sent, ok)
    | some t =>
      if t > limit then (wakes, sent, ok)
      else
        let p := p.refill t .normal idle
        let ok := ok && (p.due idle false).all (· > t)
        let packets := if consume then p.credit else 0
        let p := (List.range packets).foldl (fun p _ => (p.depart t idle).2) p
        simPacing consume limit fuel p (wakes + 1) (sent + packets) ok

private def testRefillWakeRate : List Check × Nat × Bool :=
  let fast : Pacing := { Pacing.init t0 with mode := .steady 3, best := ⟨2_000_000⟩, saved := 0 }
  let (fastWakes, fastSent, fastOk) :=
    simPacing true (t0 + Duration.seconds 1) 2000 fast 0 0 true
  let (partWakes, _, partOk) := simPacing false (t0 + Duration.seconds 2) 200 fast 0 0 true
  -- Receive rate also decays over a TCP session, stopping dataRequest wake-ups.
  let wt0 := World.connectPair {} .tcp
  let aliceId := wt0.idOf 0
  let bobRecvRate (w : World) : Option Rate :=
    (w.node? 1).bind fun (n : SimNode) =>
      match (n.state.peers.get? aliceId).bind PeerEntry.established? with
      | some (e, _) => some e.arrivals.rate
      | none => none
  let bobReqDue (w : World) : Option Interval :=
    (w.node? 1).bind fun (n : SimNode) =>
      (n.state.peers.get? aliceId).bind (peerDeadlines.due .request)
  let wtBurst := ((sendAll wt0 0 1 (payloads 10)).deliver 50).runFor (.millis 100)
  let burstFast := (bobRecvRate wtBurst).any (fun r => r.milliPps > fastRequestMinMilliPps)
    && (bobReqDue wtBurst).isSome
  let wtSettled := wtBurst.runFor (.seconds 2)
  let settledRate := bobRecvRate wtSettled
  let settledDue := bobReqDue wtSettled
  let sentAtQuiet := wtSettled.sentCount
  let wtQuiet := wtSettled.resetWakeups.runFor (.seconds 2)
  let quietWakes := ((wtQuiet.node? 1).map fun (n : SimNode) => n.wakeups).getD 99
  ( [ equal "item 12: 2,000 packets in a second take a wake-up for 16 each" fastWakes 125
    , holds s!"item 12: fast send throughput preserved (got {fastSent})" (fastSent ≥ 1900)
    , equal "item 12: fast send obeys fire law" fastOk true
    , equal "item 12: unused credit wakes us once" partWakes 1
    , equal "item 12: unused credit obeys fire law" partOk true
    , equal "item 12: TCP recvRate decays and stops dataRequest"
        (burstFast, settledRate, settledDue, wtQuiet.sentCount == sentAtQuiet, quietWakes)
        (true, some (Rate.mk 0), none, true, 0)
      ]
  , wtQuiet.fireViolations, wtQuiet.indexBad )

private def testLastRoute : List Check × Nat × Bool :=
  -- (a) Messaging attaching to a conference session sees the preserved lastRoute after route loss.
  let w := World.mkPair
  let aliceId := w.idOf 0
  let bobId := w.idOf 1
  let bobDht := w.dhtOf 1
  let w := w.call' 1 (.use .conference aliceId none)
  let w := w.call' 0 (.use .conference bobId (some bobDht))
  let w := w.runFor (.millis 200)
  let w := w.hear 0 (.inl (.nodePeerRoute bobDht none none))
  let droppedRoute := (w.node? 0).bind fun (n : SimNode) =>
    (n.state.peers.get? bobId).bind (·.route)
  let (w, connUdp?) := w.call 0 (.use .messaging bobId none)
  let keptUdp := connUdp?.bind (·.session) |>.map (·.lastRoute)
  let w := w.hear 0 (.inl (.nodePeerRoute bobDht (some .tcp) none))
  let w := w.hear 0 (.inl (.nodePeerRoute bobDht none none))
  let (w, connTcp?) := w.call 0 (.use .messaging bobId none)
  let keptTcp := connTcp?.bind (·.session) |>.map (·.lastRoute)
  -- (b) Confirming 0x1b seeds lastRoute from the arriving transport when authenticated returns none.
  let runAuthNone (mode : NetMode) :
      Option Transport × Option Transport × Nat × Bool :=
    let wa := World.mkPair {} mode
    let wa := { wa with nodes := wa.nodes.modify 1 fun (n : SimNode) =>
      { n with lower := { n.lower with authReturnsNone := true } } }
    let aId := wa.idOf 0
    let bId := wa.idOf 1
    let wa := wa.call' 1 (.use .messaging aId none)
    let wa := wa.call' 0 (.use .messaging bId (some (wa.dhtOf 1)))
    let wa := wa.runFor (.millis 200)
    let upRoute := (wa.node? 1).bind fun (n : SimNode) =>
      n.events.findSome? fun (ev : PEvent) =>
        match ev with
        | .up k info => if k == aId then some info.lastRoute else none
        | _ => none
    let linkRoute := (wa.node? 1).bind fun (n : SimNode) =>
      (n.state.peers.get? aId).bind (·.route)
    (upRoute, linkRoute, wa.fireViolations, wa.indexBad)
  let (relayUp, relayLink, rv, rb) := runAuthNone .tcp
  let (directUp, directLink, dv, db) := runAuthNone .udp
  ( [ equal "item 33a: use keeps UDP lastRoute across none"
        (droppedRoute, keptUdp) (none, some Transport.udp)
    , equal "item 33a: lastRoute updates to TCP and survives none"
        keptTcp (some Transport.tcp)
    , equal "item 33b: relay 0x1b reports TCP when authenticated returns none"
        (relayUp, relayLink) (some Transport.tcp, none)
    , equal "item 33b: direct 0x1b reports UDP when authenticated returns none"
        (directUp, directLink) (some Transport.udp, none) ]
  , w.fireViolations + rv + dv, w.indexBad || rb || db )

private def testRetieStoredRelays : List Check × Nat × Bool :=
  let r1 : NodeInfo ByteArray := ⟨mkAddr 21, mkNodeId 21⟩
  let r2 : NodeInfo ByteArray := ⟨mkAddr 22, mkNodeId 22⟩
  let peerRelaysOf (w : World) (i : Nat) :
      Array (PublicKey ByteArray .node × NodeInfo ByteArray) :=
    ((w.node? i).map fun (n : SimNode) => n.lower.addedPeerRelays).getD #[]
  -- Not established: same-key nodeId re-issues addPeerRelay for stored relays.
  let wu := World.mkPair {} .blocked
  let bobId := wu.idOf 1
  let bobDht := wu.dhtOf 1
  let wu := wu.call' 0 (.use .messaging bobId (some bobDht))
  let wu := wu.hear 0 (.inr (.relay bobId r1))
  let wu := wu.hear 0 (.inr (.relay bobId r2))
  let beforeUnest := (peerRelaysOf wu 0).size
  let wu := wu.hear 0 (.inr (.nodeId bobId bobDht))
  let afterUnest := peerRelaysOf wu 0
  let retied := afterUnest.extract beforeUnest afterUnest.size
  -- Established: same-key nodeId does not re-issue addPeerRelay.
  let we := mkConnected
  let we := we.hear 0 (.inr (.relay bobId r1))
  let we := we.hear 0 (.inr (.relay bobId r2))
  let beforeEst := (peerRelaysOf we 0).size
  let we := we.hear 0 (.inr (.nodeId bobId bobDht))
  let afterEst := (peerRelaysOf we 0).size
  ( [ equal "item 31: same nodeId re-ties stored relays when not established"
        (wu.stateOf 0 bobId != some "established", retied)
        (true, #[(bobDht, r2), (bobDht, r1)])
    , equal "item 31: same nodeId skips re-tie when established"
        (we.stateOf 0 bobId == some "established", afterEst - beforeEst)
        (true, 0) ]
  , wu.fireViolations + we.fireViolations, wu.indexBad || we.indexBad )

private def testWants : List Check :=
  let dk := mkNodeId 42
  let ik := PublicKey.zero (β := ByteArray) .identity
  let mk := PublicKey.zero (β := ByteArray) .member
  let gk : SignPublicKey ByteArray .group := ⟨Fixed.zero 32⟩
  let ni : NodeInfo ByteArray := ⟨mkAddr 1, dk⟩
  let accepted : List (Session.Below ByteArray).Event :=
    [ .inl (.datagram .session 0x18 (mkAddr 1) none .empty)
    , .inl (.nodeRelayed (.relay relayKey dk) .empty)
    , .inl (.nodePeerRoute dk (some .udp) none)
    , .inl (.nodePeerWritable dk)
    , .inl (.sharedRelays #[] #[])
    , .inl (.dhtReach {})
    , .inr (.announced true)
    , .inr (.nodeId ik dk)
    , .inr (.relay ik ni)
    , .inr (.dataReady ik true)
    , .inr (.data ik ⟨32, .empty⟩) ]
  let rejected : List (Session.Below ByteArray).Event :=
    [ .inl (.datagram .group 0x50 (mkAddr 1) none .empty)
    , .inl (.datagram .dht 0x00 (mkAddr 1) none .empty)
    , .inl (.datagram .rendezvous 0x8c (mkAddr 1) none .empty)
    , .inl (.groupRelayed ⟨1⟩ (.relay relayKey mk) .empty)
    , .inl (.onionResponse .empty)
    , .inl (.dhtRequest (mkAddr 1) dk ⟨0, .empty⟩)
    , .inl (.bootstrap ni)
    , .inl (.groupPeerRoute ⟨1⟩ mk none)
    , .inl (.groupPeerWritable ⟨1⟩ mk)
    , .inl (.selfAddr none)
    , .inl (.groupRelays ⟨1⟩ #[])
    , .inl (.randomNodes 0)
    , .inr (.groupAnnounces gk .empty) ]
  [ equal "item 15: filter accepts all handled events" (accepted.all peerLayer.filter) true
  , equal "item 15: filter rejects all unhandled events" (rejected.all (!peerLayer.filter ·)) true ]

private def handshakeOf (w : World) (i : Nat)
    (peer : PublicKey ByteArray .identity) : Option HandshakeKind :=
  (w.node? i).bind fun n =>
    (n.state.peers.get? peer).bind PeerEntry.sessionInfo? |>.map (·.handshake)

private def windowEventsOf (w : World) (i : Nat) : Nat :=
  ((w.node? i).map fun n => (n.events.filter fun | .window .. => true | _ => false).size).getD 0

private def mkClassicHsWire (sender receiver : SimNode) (senderDht : PublicKey ByteArray .node)
    (now : Time) (seedNum : Nat) : Option (ByteArray × Cookie ByteArray) := do
  let e := Test.FakeCrypto.entropyOfNat seedNum
  let (ck?, e) := receiver.state.jar.makeWith now sender.idPub senderDht e
  let ck ← ck?
  let (sk, e) := e.secretKey (role := .session)
  let (ns, e) := e.nonceSeed
  let (hs?, _) := makeHandshakeWith sender.state.jar now sender.idSec ck ns.base
    sk.publicKey receiver.idPub receiver.nodePub e
  let hs ← hs?
  let opened ← openHandshakeWith receiver.state.jar receiver.idSec now hs
  some (Wire.encode (SessionPacket.handshake hs), opened.cookie)

private def testNoise : List Check × Nat × Bool × Bool :=
  let cClassic : Config := { handshakeMode := .classic }
  let cPrefer : Config := { handshakeMode := .preferNoise }
  let cNoise : Config := { handshakeMode := .noiseOnly }
  let runOneWay (cfg0 cfg1 : Config) : World :=
    let w := World.mkPairWith cfg0 cfg1
    let w := w.call' 1 (.use .messaging (w.idOf 0) none)
    let w := w.call' 0 (.use .messaging (w.idOf 1) (some (w.dhtOf 1)))
    w.runFor (.millis 200)
  let runBoth (cfg0 cfg1 : Config) (s0 : Nat := 101) (s1 : Nat := 202) : World :=
    let w := World.mkPairWith cfg0 cfg1 .udp s0 s1
    let w := w.call' 0 (.use .messaging (w.idOf 1) (some (w.dhtOf 1)))
    let w := w.call' 1 (.use .messaging (w.idOf 0) (some (w.dhtOf 0)))
    w.runFor (.seconds 2)
  let kindsOf (w : World) :=
    (handshakeOf w 0 (w.idOf 1), handshakeOf w 1 (w.idOf 0))
  -- Mode matrix.
  let wCC := runOneWay cClassic cClassic
  let wNN := runOneWay cNoise cNoise
  let wNNMsg := (wNN.call' 0 (.send (wNN.idOf 1) .unpaced 64 (.mk #[1, 2])))
    |>.call' 1 (.send (wNN.idOf 0) .unpaced 64 (.mk #[3, 4]))
    |>.runFor (.millis 200)
  let wPP := runOneWay cPrefer cPrefer
  -- Wire sizes on live Noise handshake (0x18, 0x19, 0x1c init 322 B, 0x1c resp 162 B).
  let ws0 := World.mkPairWith cNoise cNoise
  let ws0 := ws0.call' 1 (.use .messaging (ws0.idOf 0) none)
  let ws0 := ws0.call' 0 (.use .messaging (ws0.idOf 1) (some (ws0.dhtOf 1)))
  let ws2 := ws0.deliver 2
  let initMsg? := ws2.queue[0]?
  let ws3 := ws2.deliver 1
  let respMsg? := ws3.queue.find? fun m => m.data[0]? == some 0x1c
  -- preferNoise <-> classic: passive preferNoise, both directions from offered .noise, and from requesting.
  let wCP := runOneWay cClassic cPrefer
  let wPCBoth :=
    let w := World.mkPairWith cPrefer cClassic
    let w := w.call' 1 (.use .messaging (w.idOf 0) none)
    let w := w.call' 0 (.use .messaging (w.idOf 1) (some (w.dhtOf 1)))
    let w := w.deliver 3
    let wasOffered := w.stateOf 0 (w.idOf 1) == some "offered"
      && w.stateOf 1 (w.idOf 0) == none
    let w := w.hear 1 (.inr (.nodeId (w.idOf 0) (w.dhtOf 0)))
    (w.runFor (.seconds 1), wasOffered)
  let wCPBoth :=
    let w := World.mkPairWith cClassic cPrefer
    let w := w.call' 0 (.use .messaging (w.idOf 1) none)
    let w := w.call' 1 (.use .messaging (w.idOf 0) (some (w.dhtOf 0)))
    let w := w.deliver 3
    let wasOffered := w.stateOf 1 (w.idOf 0) == some "offered"
    let w := w.hear 0 (.inr (.nodeId (w.idOf 1) (w.dhtOf 1)))
    (w.runFor (.seconds 1), wasOffered)
  let (wPCReq, reqFallbackOk) :=
    let w := World.mkPairWith cPrefer cClassic
    let w := w.call' 0 (.use .messaging (w.idOf 1) (some (w.dhtOf 1)))
    let w := { w with queue := #[] }
    let w := w.call' 1 (.use .messaging (w.idOf 0) (some (w.dhtOf 0)))
    let inReq := w.stateOf 0 (w.idOf 1) == some "requesting"
    let w := w.runFor (.millis 500)
    (w, inReq && kindsOf w == (some .classic, some .classic))
  -- noiseOnly <-> classic blocked both ways.
  let wNC := runBoth cNoise cClassic
  let wCN := runBoth cClassic cNoise
  let wNCOne := runOneWay cNoise cClassic
  let wCNOne := runOneWay cClassic cNoise
  -- Simultaneous open in both key orders, checking role tie-break explicitly.
  let checkSimOpen (s0 s1 : Nat) : Bool × World :=
    let w := World.mkPairWith cNoise cNoise .udp s0 s1
    let w := w.call' 0 (.use .messaging (w.idOf 1) (some (w.dhtOf 1)))
    let w := w.call' 1 (.use .messaging (w.idOf 0) (some (w.dhtOf 0)))
    let w := w.deliver 3
    let (hi, lo) := if compare (w.idOf 0) (w.idOf 1) == .gt then (0, 1) else (1, 0)
    let rolesOk := w.stateOf hi (w.idOf lo) == some "offered"
      && w.stateOf lo (w.idOf hi) == some "unconfirmed"
    let w := w.runFor (.seconds 1)
    let w := (w.call' 0 (.send (w.idOf 1) .unpaced 64 (.mk #[9]))).runFor (.millis 200)
    (rolesOk && kindsOf w == (some .noise, some .noise) && w.reliableOf 1 == [.mk #[9]], w)
  let (simOkA, wSimA) := checkSimOpen 101 202
  let (simOkB, wSimB) := checkSimOpen 202 101
  let simOppositeOrders :=
    compare (wSimA.idOf 0) (wSimA.idOf 1) != compare (wSimB.idOf 0) (wSimB.idOf 1)
  -- Simultaneous open when peer restarted with a new node ID (both .gt and .lt).
  let simNewDht (s0 s1 : Nat) : Bool × World :=
    let w := World.mkPairWith cNoise cNoise .udp s0 s1
    let staleDht := mkNodeId 7777
    let w := w.call' 0 (.use .messaging (w.idOf 1) (some staleDht))
    let w := w.call' 1 (.use .messaging (w.idOf 0) (some (w.dhtOf 0)))
    let w := w.runFor (.seconds 1)
    (kindsOf w == (some .noise, some .noise), w)
  let (simNewA, wSimNewA) := simNewDht 101 202
  let (simNewB, wSimNewB) := simNewDht 202 101
  -- Downgrade rejection: classic 0x1a rejected once Noise is unconfirmed or established.
  let downgradeOk :=
    let wd := World.mkPairWith cPrefer cPrefer
    let wd := wd.call' 1 (.use .messaging (wd.idOf 0) none)
    let wd := wd.call' 0 (.use .messaging (wd.idOf 1) (some (wd.dhtOf 1)))
    let wd := wd.deliver 3
    match wd.node? 0, wd.node? 1 with
    | some a, some b =>
      match mkClassicHsWire a b a.nodePub wd.now 901,
          mkClassicHsWire a b (mkNodeId 902) wd.now 903 with
      | some (hsSame, _), some (hsNewDht, _) =>
        let qBefore := wd.queue.size
        let wd1 := wd.hear 1 (.inl (.datagram .session 0x1a a.addr (some a.nodePub) hsSame))
        let wd2 := wd1.hear 1 (.inl (.datagram .session 0x1a a.addr none hsNewDht))
        let stillNoiseUnc := wd2.queue.size == qBefore &&
          ((wd2.node? 1).bind fun n => (n.state.peers.get? a.idPub).map (·.hasCommittedNoise)) == some true
        let wdEst := wd2.runFor (.millis 200)
        let wdEst' := wdEst.hear 1 (.inl (.datagram .session 0x1a a.addr (some a.nodePub) hsSame))
        let wdEst'' := wdEst'.hear 1 (.inl (.datagram .session 0x1a a.addr none hsNewDht))
        stillNoiseUnc && kindsOf wdEst'' == (some .noise, some .noise)
      | _, _ => false
    | _, _ => false
  -- Initiator in Noise unconfirmed does not resend 0x1c and times out after maxTries;
  -- responder ignores retransmitted 0x1c initiation.
  let (initNoResendOk, initTimeoutOk, respIgnoresRetx, wInitT) :=
    match initMsg?, respMsg?, ws3.node? 0, ws3.node? 1 with
    | some im, some rm, some a, some b =>
      let wi := { ws3 with queue := #[] }
      let wi := wi.hear 0 (.inl (.datagram .session 0x1c b.addr (some b.nodePub) rm.data))
      let noPending := ((wi.node? 0).bind fun n =>
        (n.state.peers.get? b.idPub).bind (·.session) |>.bind (·.state.setupPacket?)).isNone
      let sentReq := wi.queue.any fun m => m.data[0]? == some 0x1b
      let wi1 := { wi with queue := #[], now := wi.now + Duration.seconds 1 }.wakeNode 0
      let no1c := wi1.queue.all (fun m => m.data[0]? == some 0x1b) && !wi1.queue.isEmpty
      let wiSilent := { wi with queue := #[], lose := fun _ => true }
      let wi75 := wiSilent.runFor (.millis 7500)
      let wi80 := wi75.runFor (.millis 500)
      let wr := { ws3 with queue := #[] }
      let wr' := wr.hear 1 (.inl (.datagram .session 0x1c a.addr (some a.nodePub) im.data))
      ( wi.stateOf 0 b.idPub == some "unconfirmed" && noPending && sentReq && no1c
      , wi75.stateOf 0 b.idPub == some "unconfirmed" && wi80.stateOf 0 b.idPub == none
      , wr'.queue.isEmpty && wr'.stateOf 1 a.idPub == some "unconfirmed"
      , wi80 )
    | _, _, _, _ => (false, false, false, ws3)
  -- OOB NoiseInitiation and NoiseResponse (matching vs mismatched sender).
  let oobNoiseOk :=
    match initMsg?, respMsg? with
    | some im, some rm =>
      let wrong := mkNodeId 8888
      let badInit := ws2.hear 1 (.inl (.nodeRelayed (.oob relayKey wrong false) im.data))
      let goodInit := ws2.hear 1 (.inl (.nodeRelayed (.oob relayKey (ws2.dhtOf 0) false) im.data))
      let badResp := ws3.hear 0 (.inl (.nodeRelayed (.oob relayKey wrong false) rm.data))
      let goodResp := ws3.hear 0 (.inl (.nodeRelayed (.oob relayKey (ws3.dhtOf 1) false) rm.data))
      badInit.stateOf 1 (ws2.idOf 0) == none
        && goodInit.stateOf 1 (ws2.idOf 0) == some "unconfirmed"
        && badResp.stateOf 0 (ws3.idOf 1) == some "offered"
        && goodResp.stateOf 0 (ws3.idOf 1) == some "unconfirmed"
    | _, _ => false
  -- NAT port reuse for NoiseInitiation (by cookie) and NoiseResponse (same IP, bounded at 8).
  let natNoiseOk :=
    match initMsg?, respMsg?, ws3.node? 1 with
    | some im, some rm, some b =>
      let wrong := mkNodeId 8889
      let initReuse := ws2.hear 1 (.inl (.datagram .session 0x1c (mkAddr 99 40000) (some wrong) im.data))
      let newPort : SocketAddr := { b.addr with port := 44444 }
      let respNone := ws3.hear 0 (.inl (.datagram .session 0x1c newPort none rm.data))
      let respStale := ws3.hear 0 (.inl (.datagram .session 0x1c newPort (some wrong) rm.data))
      let respDiffIp := ws3.hear 0 (.inl (.datagram .session 0x1c (mkAddr 88 44444) none rm.data))
      -- Cap check: 10 pending Noise initiators on the same IP yield at most 8 candidates.
      let capOk :=
        match ws3.node? 0 with
        | none => false
        | some a0 =>
          match (a0.state.peers.get? b.idPub).bind (·.session) with
          | none => false
          | some sess =>
            let st := (List.range 10).foldl (init := a0.state) fun st k =>
              let pk : PublicKey ByteArray .identity :=
                ((Test.FakeCrypto.entropyOfNat (1200 + k)).secretKey (role := .identity)).1.publicKey
              let dk := mkNodeId (1300 + k)
              st.putPeer pk
                { cfg := cNoise, messagingUsed := true, dht := some ⟨dk, t0, false⟩
                  addr := some ⟨{ b.addr with port := (30000 + k).toUInt16 }, t0⟩
                  session := some { sess with node := dk } }
            (st.noiseReplyCandidates b.addr.ip #[]).size == maxNoiseReplyProbes
      initReuse.stateOf 1 (ws2.idOf 0) == some "unconfirmed"
        && respNone.stateOf 0 b.idPub == some "unconfirmed"
        && respStale.stateOf 0 b.idPub == some "unconfirmed"
        && respDiffIp.stateOf 0 b.idPub == some "offered"
        && capOk
    | _, _, _ => false
  -- Reflected 0x19 stays in requesting under noiseOnly.
  let noiseReflectStays :=
    let wr := World.mkPairWith cNoise cNoise
    let wr := wr.call' 0 (.use .messaging (wr.idOf 1) (some (wr.dhtOf 1)))
    match wr.node? 0, wr.node? 1 with
    | some a, some b =>
      match (a.state.peers.get? b.idPub).bind (·.session) with
      | some { state := .requesting r, .. } =>
        let e := Test.FakeCrypto.entropyOfNat 950
        let (own?, e) := a.state.jar.makeWith t0 b.idPub b.nodePub e
        match own?, b.nodeSec.shared a.nodePub with
        | some c, some sh =>
          let (nonce, sealed, _) := sh.sealFresh (CookieResponseContents.mk c r.cookieEcho) e
          let wire := Wire.encode (SessionPacket.cookieResponse ⟨nonce, sealed⟩)
          let wr' := wr.hear 0 (.inl (.datagram .session 0x19 b.addr (some b.nodePub) wire))
          wr'.stateOf 0 b.idPub == some "requesting"
        | _, _ => false
      | _ => false
    | _, _ => false
  -- Check Delivers safety and progress over Noise with loss, duplicates and reordering.
  let p30 := payloads 30
  let wChaos :=
    { wNN with
      lose := fun n => n % 4 == 1
      dup := fun n => n % 4 == 2
      reverseBatch := true
      expectedSent := some p30 }
  let wChaos := (sendAll wChaos 0 1 p30).runFor (.seconds 10)
  let wChaos := { wChaos with lose := fun _ => false, dup := fun _ => false }.runFor (.seconds 5)
  let ws := [wCC, wNNMsg, wPP, wCP, wPCBoth.1, wCPBoth.1, wPCReq, wNC, wCN,
    wNCOne, wCNOne, wSimA, wSimB, wSimNewA, wSimNewB, wInitT, wChaos]
  ( [ equal "noise: classic <-> classic" (kindsOf wCC) (some .classic, some .classic)
    , equal "noise: noiseOnly <-> noiseOnly"
        (kindsOf wNNMsg, wNNMsg.reliableOf 1, wNNMsg.reliableOf 0)
        ((some .noise, some .noise), [.mk #[1, 2]], [.mk #[3, 4]])
    , equal "noise: preferNoise <-> preferNoise" (kindsOf wPP) (some .noise, some .noise)
    , equal "noise: live wire sizes 322 and 162"
        (initMsg?.map (·.data.size), respMsg?.map (·.data.size)) (some 322, some 162)
    , equal "noise: classic -> passive preferNoise" (kindsOf wCP) (some .classic, some .classic)
    , equal "noise: preferNoise offered falls back (0->1)"
        (wPCBoth.2, kindsOf wPCBoth.1) (true, (some .classic, some .classic))
    , equal "noise: preferNoise offered falls back (1->0)"
        (wCPBoth.2, kindsOf wCPBoth.1) (true, (some .classic, some .classic))
    , equal "noise: preferNoise requesting falls back" reqFallbackOk true
    , equal "noise: noiseOnly <-> classic blocked both ways"
        (kindsOf wNC, kindsOf wCN, kindsOf wNCOne, kindsOf wCNOne)
        ((none, none), (none, none), (none, none), (none, none))
    , equal "noise: simultaneous open both key orders"
        (simOkA, simOkB, simOppositeOrders) (true, true, true)
    , equal "noise: simultaneous open with new nodeId" (simNewA, simNewB) (true, true)
    , equal "noise: downgrade rejected in unconfirmed and established" downgradeOk true
    , equal "noise: initiator clears pending and skips 0x1c resend" initNoResendOk true
    , equal "noise: initiator unconfirmed times out after maxTries" initTimeoutOk true
    , equal "noise: responder ignores retransmitted 0x1c" respIgnoresRetx true
    , equal "noise: OOB init and resp check sender" oobNoiseOk true
    , equal "noise: NAT port reuse and same-IP reply cap" natNoiseOk true
    , equal "noise: reflected 0x19 stays requesting" noiseReflectStays true
    , equal "noise: Delivers under loss, dup, reorder"
        (wChaos.deliversOk, wChaos.reliableOf 1 == p30) (true, true) ]
  , ws.foldl (· + ·.fireViolations) 0
  , ws.any (·.indexBad)
  , ws.any (·.sizesBad) )

/-- Deliver all relay packets out of band and drop data packets. Returns the number of
handshakes. -/
private def crossOob (w : World) (rounds : Nat) : Nat × World :=
  (List.range rounds).foldl (init := (0, w)) fun (count, w) _ =>
    let isHandshake (m : WireMsg) : Bool := m.data[0]? == some 0x1a
    let batch := w.queue.filter fun m => m.data[0]? != some 0x1b
    let w := (batch.map ({ · with oob := true })).foldl World.deliverOne { w with queue := #[] }
    (count + (batch.filter isHandshake).size, w)

private def testBugFixes : List Check × Nat × Bool × Bool :=
  -- 0. Two `unconfirmed` nodes stop replying to handshakes.
  let wOob := World.mkPair { handshakeMode := .classic } (mode := .tcp)
  let wOob := wOob.call' 1 (.use .messaging (wOob.idOf 0) (some (wOob.dhtOf 0)))
  let wOob := wOob.call' 0 (.use .messaging (wOob.idOf 1) (some (wOob.dhtOf 1)))
  let (oobHandshakes, wOob) := crossOob wOob 100
  let oobStates := (wOob.stateOf 0 (wOob.idOf 1), wOob.stateOf 1 (wOob.idOf 0))
  let wOobLater := wOob.runFor (.seconds 5)
  let estOf (w : World) (i : Nat) (peer : PublicKey ByteArray .identity) :
      Option (Established ByteArray Sec) :=
    (w.node? i).bind fun n => (n.state.peers.get? peer).bind PeerEntry.established? |>.map (·.1)
  -- 1. Classic unconfirmed rekey rebuilds pending 0x1a with opened.cookie and keeps nonce.
  let rekeyCookieOk :=
    let w := World.mkPair { handshakeMode := .classic }
    let w := w.call' 1 (.use .messaging (w.idOf 0) none)
    let w := w.call' 0 (.use .messaging (w.idOf 1) (some (w.dhtOf 1)))
    let w := w.deliver 3
    match w.node? 0, w.node? 1 with
    | some a, some b =>
      let before := (b.state.peers.get? a.idPub).bind (·.session) |>.bind fun s =>
        match s.state with
        | .unconfirmed u =>
          match u.kind with
          | .classic c => some (c.pending.packet.cookie, u.channel.nextNonce)
          | _ => none
        | _ => none
      match before, mkClassicHsWire a b a.nodePub w.now 1501 with
      | some (oldCk, nBefore), some (wire, newCk) =>
        let w' := w.hear 1 (.inl (.datagram .session 0x1a a.addr (some a.nodePub) wire))
        let after := (w'.node? 1).bind fun n =>
          (n.state.peers.get? a.idPub).bind (·.session) |>.bind fun s =>
            match s.state with
            | .unconfirmed u =>
              match u.kind with
              | .classic c => some (c.pending.packet.cookie, u.channel.nextNonce)
              | _ => none
            | _ => none
        match after with
        | some (gotCk, nAfter) =>
          oldCk != newCk && gotCk == newCk && nAfter == nBefore.add 1
        | none => false
      | _, _ => false
    | _, _ => false
  -- 2. Double-charged pacing: blocked paced send does not charge; resend charges once.
  let wp0 := mkConnected
  let bob := wp0.idOf 1
  let alice := wp0.idOf 0
  let wp1 := (wp0.setMode 0 .blocked).call' 0 (.send bob .paced 82 (.mk #[1, 2, 3]))
  let creditBlocked := (estOf wp1 0 bob).map (·.pacing.credit)
  let wp2 := (wp1.setMode 0 .udp).hear 0 (.inl (.nodePeerWritable (wp1.dhtOf 1)))
  let creditAfterResend := (estOf wp2 0 bob).map (·.pacing.credit)
  let cntBlocked :=
    ((wp1.node? 0).bind fun n => (peerLayer.counts n.state)[(82 : UInt8)]?.map (·.packets)).getD 0
  let cntSent :=
    ((wp2.node? 0).bind fun n => (peerLayer.counts n.state)[(82 : UInt8)]?.map (·.packets)).getD 0
  -- 3. Stuck blocked sends: handleData should retry on .ok and .authenticatedInvalid.
  let ws0 := (mkConnected.setMode 0 .blocked).call' 0 (.send bob .unpaced 64 (.mk #[0x11]))
  let ws0 := ws0.hear 0 (.inl (.nodePeerRoute (ws0.dhtOf 1) none none))
  let ws0 := ws0.setMode 0 .udp
  let wsOk := (ws0.call' 1 (.send alice .unpaced 64 (.mk #[0x22]))).deliver 10
  let stuckOk := wsOk.reliableOf 1 == [.mk #[0x11]]
    && (estOf wsOk 0 bob).any (!·.delivery.sendBlocked)
    && windowEventsOf wsOk 0 > windowEventsOf ws0 0
  let stuckInvalidOk :=
    match estOf ws0 1 alice, ws0.node? 1 with
    | some bEst, some b =>
      match bEst.channel.seal bEst.delivery.recv.start bEst.delivery.send.stop 5 .empty with
      | some (badPkt, _) =>
        let wire := Wire.encode (SessionPacket.data badPkt)
        let wi := ws0.hear 0 (.inl (.datagram .session 0x1b b.addr (some b.nodePub) wire))
        let wi := wi.deliver 10
        wi.reliableOf 1 == [.mk #[0x11]] && windowEventsOf wi 0 > windowEventsOf ws0 0
      | none => false
    | _, _ => false
  -- 4. Silent sendBlocked clearing: sendAlive, tryShareRelays, and Op.send.
  let mkBlocked :=
    let w := (mkConnected.setMode 0 .blocked).call' 0 (.send bob .unpaced 64 (.mk #[0x33]))
    w.setMode 0 .udp
  let wAlive := { mkBlocked with now := mkBlocked.now + Duration.seconds 8 }.wakeNode 0
  let aliveRooms := windowEventsOf wAlive 0
  let wAlive := wAlive.deliver 10
  let aliveOk := wAlive.reliableOf 1 == [.mk #[0x33]] && aliveRooms > windowEventsOf mkBlocked 0
  let rTcp : NodeInfo ByteArray := ⟨mkAddr 31, mkNodeId 31⟩
  let wShare := mkBlocked.hear 0 (.inl (.sharedRelays #[rTcp] #[]))
  let shareRooms := windowEventsOf wShare 0
  let wShare := wShare.deliver 10
  let shareOk := wShare.reliableOf 1 == [.mk #[0x33]] && shareRooms > windowEventsOf mkBlocked 0
  let wCall := mkBlocked.call' 0 (.send bob .unpaced 64 (.mk #[0x44]))
  let callRoomsBefore := windowEventsOf wCall 0
  let callWakeNow := (wCall.node? 0).bind (fun n => peerLayer.latest n.state) == some wCall.now
  let wCallWoke := wCall.wakeNode 0
  let callRoomsAfter := windowEventsOf wCallWoke 0
  let callNotifyCleared := ((wCallWoke.node? 0).bind fun n =>
    (n.state.peers.get? bob).bind (peerDeadlines.due .windowNotify)).isNone
  let wCallDone := wCallWoke.deliver 10
  let callOk := callRoomsBefore == windowEventsOf mkBlocked 0 && callWakeNow
    && callRoomsAfter == callRoomsBefore + 1
    && callNotifyCleared && wCallDone.reliableOf 1 == [.mk #[0x33], .mk #[0x44]]
  -- 5. Shared relays: ignore UDP entries in dataShareRelays (17).
  let rUdp : NodeInfo ByteArray := ⟨mkAddr 32, mkNodeId 32⟩
  let rTcp2 : NodeInfo ByteArray := ⟨mkAddr 33, mkNodeId 33⟩
  let shareTcpOnlyOk :=
    let wc := mkConnected
    match estOf wc 0 bob, wc.node? 0 with
    | some aEst, some a =>
      let codec : Codec ByteArray .toEnd (Array (AnyNode ByteArray)) :=
        Codec.untilEnd 3 (Wire.codec (β := ByteArray) (α := AnyNode ByteArray))
      let body := codec.encode #[AnyNode.ofUdp rUdp, AnyNode.ofTcp rTcp2]
      match aEst.channel.seal aEst.delivery.recv.start aEst.delivery.send.stop dataShareRelays body with
      | some (pkt, _) =>
        let wire := Wire.encode (SessionPacket.data pkt)
        let wc' := wc.hear 1 (.inl (.datagram .session 0x1b a.addr (some a.nodePub) wire))
        let stored := ((wc'.node? 1).bind fun n =>
          (n.state.peers.get? alice).map (·.relays.items)).getD #[]
        stored == #[rTcp2]
      | none => false
    | _, _ => false
  -- 6. H3: nodeId == none skips loopback and caps NetOp.addSharedRelay at 3.
  let wh := World.mkPair.call' 0 (.use .messaging bob none)
  let wh := wh.hear 0 (.inr (.relay bob ⟨loopbackAddr 443, mkNodeId 40⟩))
  let wh := wh.hear 0 (.inr (.relay bob ⟨mkAddr 41, mkNodeId 41⟩))
  let wh := wh.hear 0 (.inr (.relay bob ⟨mkAddr 41, mkNodeId 41⟩))
  let wh := (List.range 5).foldl (init := wh) fun w k =>
    w.hear 0 (.inr (.relay bob ⟨mkAddr (42 + k).toUInt8, mkNodeId (42 + k)⟩))
  let h3Forwarded := ((wh.node? 0).map (·.lower.addedSharedRelays)).getD #[]
  let h3Ok := h3Forwarded.size == initialPeerRelays
    && h3Forwarded.all (!·.addr.ip.isLoopback)
    && h3Forwarded.map (·.key) == #[mkNodeId 41, mkNodeId 42, mkNodeId 43]
  -- 7. Session.stop should clear all states and reconnectAt. It sends a close packet only when
  -- established.
  let stopCheck (w : World) (i : Nat) (peer : PublicKey ByteArray .identity) : Bool × Bool :=
    let ws := ({ w with queue := #[] }).stopNode i
    let cleared := (ws.node? i).any fun n =>
      match n.state.peers.get? peer with
      | some l => l.session.isNone && l.reconnectAt.isNone
      | none => false
    (cleared, !ws.queue.isEmpty)
  let wReq := World.mkPair.call' 0 (.use .messaging bob (some (World.mkPair.dhtOf 1)))
  let wOff := (wReq.call' 1 (.use .messaging alice none)).deliver 2
  let wUnc := wOff.deliver 1
  let wRec := ({ wReq with lose := fun _ => true }).runFor (.seconds 8)
  let hasRec := (wRec.node? 0).any fun n =>
    (n.state.peers.get? bob).any (·.reconnectAt.isSome)
  -- 8. M8: relayed displacement on mismatched relay peer drops stale endpoint entry;
  --    multiple unverified claimants coexist up to maxDhtClaimants and get displaced on verify.
  let wt0 := World.connectPair {} .tcp
  let relayMismatchDrops :=
    match wt0.node? 0, wt0.node? 1 with
    | some a0, some b0 =>
      let c0 := mkSimNode 2 308 {} .tcp none (some a0.nodeSec)
      match mkClassicHsWire c0 b0 a0.nodePub wt0.now 309 with
      | some (wire, _) =>
        let wt := wt0.call' 1 (.use .messaging c0.idPub none)
        let wt := wt.hear 1 (.inl (.nodeRelayed (.relay relayKey (mkNodeId 998)) wire))
        (wt.node? 1).any fun n =>
          n.lower.removedPeers.contains a0.nodePub && n.lower.rvCleared.contains a0.idPub
      | none => false
    | _, _ => false
  let wm := World.mkTrio
  let aId := wm.idOf 0
  let bId := wm.idOf 1
  let cId := wm.idOf 2
  let aDht := wm.dhtOf 0
  let extraId (k : Nat) : PublicKey ByteArray .identity :=
    ((Test.FakeCrypto.entropyOfNat (1600 + k)).secretKey (role := .identity)).1.publicKey
  let wm := wm.call' 1 (.use .messaging cId (some aDht))
  let wm := wm.call' 1 (.use .messaging (extraId 1) (some aDht))
  let wm := wm.call' 1 (.use .messaging (extraId 2) (some aDht))
  let wm := wm.call' 1 (.use .messaging aId (some aDht))
  let wm := wm.call' 1 (.use .messaging (extraId 3) (some aDht))
  let fifthRejected := (wm.call 1 (.nodeId (extraId 3))).2.join == none
  let wm := wm.call' 1 (.release .messaging (extraId 2))
  let keptOnRelease := (wm.node? 1).any fun n => !n.lower.removedPeers.contains aDht
  let wm := wm.call' 0 (.use .messaging bId none)
  let wm := wm.runFor (.millis 500)
  let multiClaimOk := fifthRejected && keptOnRelease
    && wm.stateOf 1 aId == some "established"
    && (wm.node? 1).any fun n =>
      n.state.dhtOwners aDht == #[aId]
        && n.lower.rvCleared.contains cId
        && n.lower.rvCleared.contains (extraId 1)
  -- 8b. M8 gap: rejected Rendezvous.Event.nodeId resyncs Rendezvous (clearNodeId / setNodeId);
  --     H3 gap: detachNodeId resets forwardedRelays to 0.
  let wmSync := World.mkTrio
  let wmSync := wmSync.call' 1 (.use .messaging (wmSync.idOf 2) (some (wmSync.dhtOf 0)))
  let wmSync := wmSync.call' 1 (.use .messaging (extraId 1) (some (wmSync.dhtOf 0)))
  let wmSync := wmSync.call' 1 (.use .messaging (extraId 2) (some (wmSync.dhtOf 0)))
  let wmSync := wmSync.call' 1 (.use .messaging (wmSync.idOf 0) (some (wmSync.dhtOf 0)))
  let wmSync := wmSync.call' 1 (.use .messaging (extraId 3) none)
  let wmSync := wmSync.hear 1 (.inr (.nodeId (extraId 3) (wmSync.dhtOf 0)))
  let rejClearsRv := (wmSync.node? 1).any fun n => n.lower.rvCleared.contains (extraId 3)
  let wDetach := World.mkPair.call' 0 (.use .messaging bob none)
  let wDetach := wDetach.hear 0 (.inr (.relay bob ⟨mkAddr 61, mkNodeId 61⟩))
  let wDetach := wDetach.hear 0 (.inr (.relay bob ⟨mkAddr 62, mkNodeId 62⟩))
  let wDetach := wDetach.hear 0 (.inr (.nodeId bob (wDetach.dhtOf 1)))
  let fwdBefore := ((wDetach.node? 0).bind fun n => (n.state.peers.get? bob).map (·.forwardedRelays)).getD 99
  let wDetach := wDetach.runFor (.seconds 125)
  let fwdAfter := ((wDetach.node? 0).bind fun n => (n.state.peers.get? bob).map (·.forwardedRelays)).getD 99
  let detachResetsFwd := fwdBefore == 2 && fwdAfter == 0
  -- 9. Contacts connect during a flood of useless cookie requests.
  let useless := (ByteArray.empty.push 0x18) ++ ⟨Array.replicate 144 7⟩
  let flood (w : World) : World := (List.range 40).foldl (init := w) fun w k =>
    w.hear (k % 2) (.inl (.datagram .session 0x18 (mkAddr 1) none useless))
  let wFlood := flood World.mkPair
  let wFlood := wFlood.call' 1 (.use .messaging (wFlood.idOf 0) none)
  let wFlood := wFlood.call' 0 (.use .messaging (wFlood.idOf 1) (some (wFlood.dhtOf 1)))
  let wFlood := (List.range 10).foldl (init := wFlood) fun w _ => flood (w.runFor (.millis 50))
  -- 10. sizes (relays, unsent, sharedRelays) and counts.
  let wsz := (mkConnected.setMode 0 .blocked).call' 0 (.send bob .unpaced 64 (.mk #[1, 2]))
  let wsz := (List.range 30).foldl (init := wsz) fun w k =>
    w.hear 0 (.inr (.relay bob ⟨mkAddr (100 + k).toUInt8, mkNodeId (2000 + k)⟩))
  let wsz := wsz.hear 0 (.inl (.sharedRelays #[rTcp, rTcp2] #[]))
  let szOf (name : String) : Option (Nat × Option Nat) :=
    (wsz.node? 0).bind fun n =>
      (peerLayer.sizes n.state).find? (·.name == name) |>.map fun s => (s.count, s.limit)
  let wCnt := (mkConnected.call' 0 (.send bob .unpaced 64 (.mk #[1, 2, 3])))
    |>.call' 0 (.sendUnreliable bob 200 (.mk #[9]))
    |>.deliver 10
  let wCnt := (wCnt.stopNode 0).deliver 10
  let cntOf (i : Nat) (k : UInt8) : Option PacketCount :=
    (wCnt.node? i).bind fun n => (peerLayer.counts n.state)[k]?
  let ws := [wp2, wsOk, wAlive, wShare, wCallDone, wh, wRec, wm, wFlood, wsz, wCnt]
  ( [ equal "bug: handshakes that cross out of band stop" (oobStates, oobHandshakes, wOob.queue.size)
        ((some "unconfirmed", some "unconfirmed"), 4, 0)
    , equal "bug: and data confirms both later"
        (wOobLater.stateOf 0 (wOob.idOf 1), wOobLater.stateOf 1 (wOob.idOf 0))
        (some "established", some "established")
    , equal "bug: classic unconfirmed rekey rebuilds cookie and keeps nonce" rekeyCookieOk true
    , equal "bug: blocked paced send not double-charged"
        (creditBlocked, cntBlocked, cntSent) (creditAfterResend.map (· + 1), 0, 1)
    , equal "bug: handleData .ok retries blocked send" stuckOk true
    , equal "bug: handleData .authenticatedInvalid retries blocked send" stuckInvalidOk true
    , equal "bug: sendAlive unblock resends and emits a window event" aliveOk true
    , equal "bug: tryShareRelays unblock resends and emits a window event" shareOk true
    , equal "bug: Op.send unblock resends and defers the window event to the wake-up" callOk true
    , equal "bug: dataShareRelays ignores UDP entries" shareTcpOnlyOk true
    , equal "bug: H3 skips loopback and caps addSharedRelay at 3" h3Ok true
    , equal "bug: stop clears all states and reconnectAt"
        ( stopCheck wReq 0 bob, stopCheck wOff 0 bob, stopCheck wUnc 1 alice
        , stopCheck mkConnected 0 bob, hasRec, stopCheck wRec 0 bob )
        ((true, false), (true, false), (true, false), (true, true), true, (true, false))
    , equal "bug: M8 mismatched relay peer drops stale endpoint entry" relayMismatchDrops true
    , equal "bug: M8 unverified claimants coexist and displace on verify" multiClaimOk true
    , equal "bug: M8 rejected Rendezvous nodeId clears Rendezvous nodeId" rejClearsRv true
    , equal "bug: H3 detachNodeId resets forwardedRelays" detachResetsFwd true
    , equal "bug: M10 contacts connect during a flood of cookie requests"
        (wFlood.stateOf 0 (wFlood.idOf 1), wFlood.stateOf 1 (wFlood.idOf 0))
        (some "established", some "established")
    , equal "sizes: relays, unsent, and sharedRelays reported"
        (szOf "relays", szOf "unsent", szOf "sharedRelays")
        (some (maxStoredRelays, some maxStoredRelays), some (2, some windowCapacity), some (2, none))
    , equal "counts: inner 0x1b kinds and unpadded bytes"
        ( cntOf 0 64, cntOf 1 64, cntOf 0 200, cntOf 1 200
        , cntOf 0 dataClose, cntOf 1 dataClose
        , (cntOf 0 dataAlive).isSome, (cntOf 0 dataRequest).isSome )
        ( some ⟨1, 4⟩, some ⟨1, 4⟩, some ⟨1, 2⟩, some ⟨1, 2⟩
        , some ⟨1, 1⟩, some ⟨1, 1⟩, true, true ) ]
  , ws.foldl (· + ·.fireViolations) 0
  , ws.any (·.indexBad)
  , ws.any (·.sizesBad) )

def allChecks : List Check :=
  let conn := mkConnected
  let p20 := payloads 20
  let clean := (sendAll conn 0 1 p20).runFor (.seconds 1)
  let cleanSend := (clean.node? 0).bind fun n =>
    (peerLayer.sizes n.state).find? (·.name == "sendWindow") |>.map fun sz => (sz.count, sz.bytes)
  let p50 := payloads 50
  -- Shift the dropped residue every 6 packets so the exact one-third loss
  -- cannot lock onto the 3-packet (request, resend, request) repair cycle.
  let withLoss := (sendAll { conn with lose := fun n => (n + n / 6) % 3 == 1 } 0 1 p50).runFor (.seconds 20)
  -- Delivers safety + progress under loss, duplication, and reordering.
  let p40 := payloads 40
  let chaotic :=
    { conn with
      lose := fun n => n % 4 == 1
      dup := fun n => n % 4 == 2
      reverseBatch := true
      expectedSent := some p40 }
  let chaotic := (sendAll chaotic 0 1 p40).runFor (.seconds 10)
  let chaotic := { chaotic with lose := fun _ => false, dup := fun _ => false }.runFor (.seconds 5)
  -- Simultaneous open.
  let both := World.mkPair
  let both := both.call' 0 (.use .messaging (both.idOf 1) (some (both.dhtOf 1)))
  let both := both.call' 1 (.use .messaging (both.idOf 0) (some (both.dhtOf 0)))
  let both := both.runFor (.seconds 2)
  -- Unaccepted peer.
  let refused := (World.mkPair.call' 0 (.use .messaging (World.mkPair.idOf 1) (some (World.mkPair.dhtOf 1)))).runFor (.seconds 10)
  -- 8-try timeout waits full sendInterval after 8th send.
  let silent0 := { World.mkPair with lose := fun _ => true }
  let silent0 := silent0.call' 0 (.use .messaging (silent0.idOf 1) (some (silent0.dhtOf 1)))
  let silent75 := silent0.runFor (.millis 7500)
  let tries75 := (silent75.node? 0).bind fun n =>
    (n.state.peers.get? (silent75.idOf 1)).bind (·.session) |>.bind fun a =>
      a.state.setupPacket?.map (·.2.1)
  let silent80 := silent75.runFor (.millis 500)
  let silentDown := (silent80.node? 0).any fun n => n.events.any fun | .down .. => true | _ => false
  -- No-route blocking waits for nodePeerRoute without polling.
  let blocked := World.mkPair {} .blocked
  let blocked := blocked.call' 1 (.use .messaging (blocked.idOf 0) none)
  let blocked := blocked.call' 0 (.use .messaging (blocked.idOf 1) (some (blocked.dhtOf 1)))
  let blockedSetupDue := (blocked.node? 0).bind fun n =>
    (n.state.peers.get? (blocked.idOf 1)).bind (peerDeadlines.due .setup)
  let unblocked := (blocked.setMode 0 .udp).setMode 1 .udp
  let unblocked := unblocked.hear 0 (.inl (.nodePeerRoute (unblocked.dhtOf 1) none (some (mkAddr 2))))
  let unblocked := unblocked.runFor (.millis 200)
  -- Idle wake-ups on UDP (2 s, window [1.5 s, 2 s], no 50 ms polling).
  let udpIdle0 := conn.resetWakeups
  let udpPaceDue := (udpIdle0.node? 0).bind fun n =>
    (n.state.peers.get? (udpIdle0.idOf 1)).bind (peerDeadlines.due .pace)
  let udpReqWin := (udpIdle0.node? 0).bind fun n =>
    (n.state.peers.get? (udpIdle0.idOf 1)).bind (peerDeadlines.due .request)
  let udpWinSpan := udpReqWin.map fun win => (win.latest.since win.earliest).toMillis
  let udpIdle20 := udpIdle0.runFor (.seconds 20)
  let udpWakes := ((udpIdle20.node? 0).map (·.wakeups)).getD 999
  -- Idle wake-ups on TCP (no 2 s dataRequest; prompt ACK on message).
  let tcpConn := World.connectPair {} .tcp
  let tcpReqDue := (tcpConn.node? 0).bind fun n =>
    (n.state.peers.get? (tcpConn.idOf 1)).bind (peerDeadlines.due .request)
  let tcpMsg := (tcpConn.call' 0 (.send (tcpConn.idOf 1) .unpaced 64 (.mk #[7]))).runFor (.millis 150)
  let tcpAcked := (tcpMsg.node? 0).bind fun n =>
    (peerLayer.sizes n.state).find? (·.name == "sendWindow") |>.map (·.count)
  -- Graceful stop sends PACKET_ID_KILL.
  let stopped := (conn.stopNode 0).deliver 10
  let stoppedDown := (stopped.node? 1).any fun n => n.events.any fun | .down .. => true | _ => false
  -- Unreliable delivery and status line.
  let unreliable := (conn.call' 0 (.sendUnreliable (conn.idOf 1) 200 (.mk #[5]))).deliver 10
  let gotUnreliable := (unreliable.node? 1).any fun n =>
    n.events.any fun | .unreliable _ _ 200 p => p == .mk #[5] | _ => false
  let statusText := ((conn.node? 0).map fun n => peerLayer.status n.state conn.now).getD ""
  -- Sleep jump fire-law check.
  let jumped := ({ conn with now := conn.now + Duration.hours 1 }).wakeNode 0
  let (bpChecks, bpV, bpB) := testBackpressure
  let (fdChecks, fdV, fdB) := testFairDrain
  let (ldChecks, ldV, ldB) := testLoad
  let (rlChecks, rlV, rlB) := testRelaysExpiryAndSelfConnection
  let (llChecks, llV, llB) := testLostLastPacketTcp
  let (nkChecks, nkV, nkB) := testNodeIdOwnership
  let (rwChecks, rwV, rwB) := testRefillWakeRate
  let (lrChecks, lrV, lrB) := testLastRoute
  let (rtChecks, rtV, rtB) := testRetieStoredRelays
  let (nsChecks, nsV, nsB, nsS) := testNoise
  let (bfChecks, bfV, bfB, bfS) := testBugFixes
  let worlds := [conn, clean, withLoss, chaotic, both, refused, silent80, unblocked, udpIdle20, tcpMsg, jumped]
  let totalViolations :=
    worlds.foldl (· + ·.fireViolations) 0 + bpV + fdV + ldV + rlV + llV + nkV + rwV + lrV + rtV +
      nsV + bfV
  let anyIndexBad :=
    worlds.any (·.indexBad) || bpB || fdB || ldB || rlB || llB || nkB || rwB || lrB || rtB || nsB ||
      bfB
  let anySizesBad := worlds.any (·.sizesBad) || nsS || bfS
  [ equal "connection established"
      (conn.stateOf 0 (conn.idOf 1), conn.stateOf 1 (conn.idOf 0))
      (some "established", some "established")
  , equal "acceptor learns nodeId"
      ((conn.call 1 (.nodeId (conn.idOf 0))).2.join) (some (conn.dhtOf 0))
  , equal "messages arrive in order" (clean.reliableOf 1) p20
  , equal "send window empty after ack" cleanSend (some (0, some 0))
  , equal "messages arrive with one third lost" (withLoss.reliableOf 1) p50
  , equal "Delivers safety under loss, dup, reorder" chaotic.deliversOk true
  , equal "Delivers progress after faults settle" (chaotic.reliableOf 1) p40
  , equal "both connect at once"
      (both.stateOf 0 (both.idOf 1), both.stateOf 1 (both.idOf 0))
      (some "established", some "established")
  , equal "unaccepted peer has no session" (refused.stateOf 1 (refused.idOf 0)) none
  , equal "still waiting at 7.5 s after 8th send"
      (silent75.stateOf 0 (silent75.idOf 1), tries75) (some "requesting", some 8)
  , equal "times out at 8.0 s without down event"
      (silent80.stateOf 0 (silent80.idOf 1), silentDown) (none, false)
  , equal "no-route setup has no polling deadline" blockedSetupDue none
  , equal "retries setup when nodePeerRoute arrives"
      (unblocked.stateOf 0 (unblocked.idOf 1)) (some "established")
  , equal "UDP idle has no pacing timer" udpPaceDue none
  , equal "UDP idle keepalive has 500 ms slack" udpWinSpan (some 500)
  , holds s!"UDP idle wakeups over 20 s bounded (got {udpWakes})" (udpWakes ≥ 8 && udpWakes ≤ 16)
  , equal "TCP idle has no dataRequest timer" tcpReqDue none
  , equal "TCP sends prompt ACK within 150 ms" tcpAcked (some 0)
  , equal "stop sends PACKET_ID_KILL" (stopped.stateOf 1 (stopped.idOf 0), stoppedDown) (none, true)
  , equal "unreliable packet delivered" gotUnreliable true
  , holds "status includes contact line" ((statusText.splitOn "contact: node ID ").length == 2)
  , equal "fire law violations" totalViolations 0
  , equal "timer queue schedule index valid" anyIndexBad false
  , equal "sizes stay within limits across sweep" anySizesBad false ]
    ++ testBusyRelay ++ testCloseRelay ++ testFullWindows ++ testRouteWatch
    ++ bpChecks ++ fdChecks ++ testRefcount
    ++ testSecurityAndEdgeCases ++ rlChecks
    ++ testDelivery ++ testNonceRewind ++ llChecks ++ nkChecks ++ rwChecks
    ++ lrChecks ++ ldChecks ++ rtChecks ++ testWants ++ nsChecks ++ bfChecks ++ testDataKeepsAlive

end SessionsTest

def main : IO UInt32 :=
  run SessionsTest.allChecks
