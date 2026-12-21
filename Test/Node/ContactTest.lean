import Test.Check
import Test.FakeCrypto
import Tox.Node.Node

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Test
open scoped Test.FakeCrypto

abbrev Sec := Test.FakeCrypto.Secret

def startTime : Time := Time.ofSeconds 1_000
def startUnix : UnixTime := UnixTime.ofSeconds 1_700_000_000

def hostAddr (i : Nat) : SocketAddr :=
  ⟨.v4 ((Bytes.ofByteArray? (ByteArray.mk #[5, 6, (i / 256).toUInt8, (i % 256).toUInt8])).getD
    default), 33445⟩

def errOf {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

def eventRank : Api.Event ByteArray → Nat
  | .messaging _ => 0
  | .conference _ => 1
  | .group _ => 2

def eventSource : Api.Event ByteArray → String
  | .messaging _ => "messaging"
  | .conference _ => "conference"
  | .group _ => "group"

def eventTag : Api.Event ByteArray → Option String
  | .messaging (.contactMessage _ false _) => some "messaging:message"
  | .conference (.invite ..) => some "conference:invite"
  | .group (.invite ..) => some "group:invite"
  | _ => none

def isSourceOrdered (evs : Array (Api.Event ByteArray)) : Bool :=
  (evs.foldl (init := (true, 0)) fun (ok, prev) ev =>
    let r := eventRank ev
    (ok && prev ≤ r, r)).1

def pushBounded (xs : Array String) (msg : String) : Array String :=
  if xs.size < 10 then xs.push msg else xs

/-- Per-node client's window ledger used to check exact window accounting. -/
structure WindowLedger where
  initial : Nat
  took : Nat := 0
  emitted : Nat := 0
  deriving DecidableEq, Repr

/-- One simulated host: either a standalone bootstrap node or a full node. -/
inductive Host where
  | boot (b : Node.Bootstrap ByteArray Sec)
  | full (n : Node ByteArray Sec)

namespace Host

def isFull : Host → Bool
  | .boot _ => false
  | .full _ => true

def nodePublic : Host → PublicKey ByteArray .node
  | .boot b => b.nodePublic
  | .full n => n.nodePublic

def identityPublic? : Host → Option (PublicKey ByteArray .identity)
  | .boot _ => none
  | .full n => some n.identityPublic

def latest : Host → Option Time
  | .boot b => b.latest
  | .full n => n.latest

def sizes : Host → List Size
  | .boot b => b.sizes
  | .full n => n.sizes

def announceCount : Host → Nat
  | .boot b => b.announceCount
  | .full n => ((n.sizes.find? (·.name == "onion_router.entries")).map (·.count)).getD 0

def stepIo (h : Host) (clock : Clock) (e : Entropy ByteArray Sec) (ev : Io.Event ByteArray) :
    Host × Array (Io.Out ByteArray) × Array (Api.Event ByteArray) :=
  match h with
  | .boot b =>
    let (b', out) := b.step clock e (.io #[ev])
    (.boot b', out.io, #[])
  | .full n =>
    let (n', out) := n.step clock e (.io #[ev])
    (.full n', out.io, out.events)

def stepWoke (h : Host) (clock : Clock) (e : Entropy ByteArray Sec) :
    Host × Array (Io.Out ByteArray) × Array (Api.Event ByteArray) :=
  match h with
  | .boot b =>
    let (b', out) := b.step clock e .wakeUp
    (.boot b', out.io, #[])
  | .full n =>
    let (n', out) := n.step clock e .wakeUp
    (.full n', out.io, out.events)

def stop (h : Host) (clock : Clock) (e : Entropy ByteArray Sec) :
    Host × Array (Io.Out ByteArray) :=
  match h with
  | .boot b =>
    let (b', out) := b.stop clock e
    (.boot b', out.io)
  | .full n =>
    let (n', out) := n.stop clock e
    (.full n', out.io)

end Host

/-- In-memory UDP network of bootstrap and full nodes. -/
structure Network where
  nodes : Array (SocketAddr × Host) := #[]
  queue : Array (SocketAddr × SocketAddr × ByteArray) := #[]
  now : Time := startTime
  steps : Nat := 0
  /-- Indices of nodes currently offline. -/
  dead : List Nat := []
  /-- Recorded contact events as (node index, peer key, label). -/
  events : Array (Nat × PublicKey ByteArray .identity × String) := #[]
  /-- Recorded read receipts as (node index, message ID). -/
  receipts : Array (Nat × UInt32) := #[]
  /-- Distinct (source, destination) pairs that sent a direct `0x1b` datagram. -/
  directData : Array (SocketAddr × SocketAddr) := #[]
  /-- True if a delivery or wake-up loop ran out of fuel. -/
  exhausted : Bool := false
  /-- Client's window ledger for each host (`none` for bootstrap nodes). -/
  ledgers : Array (Option WindowLedger) := #[]
  /-- Room-accounting invariant violations observed across steps and calls. -/
  windowErrors : Array String := #[]
  /-- Single-step source-layer ordering violations observed across steps. -/
  orderErrors : Array String := #[]
  /-- Number of `stepWoke` calls delivered to each host. -/
  wokeCounts : Array Nat := #[]

namespace Network

def clock (n : Network) : Clock :=
  ⟨n.now, startUnix + (n.now.since startTime).toSeconds⟩

def entropy (n : Network) : Entropy ByteArray Sec :=
  FakeCrypto.entropyOfNat (10_000 + n.steps)

private def recordOuts (n : Network) (i : Nat) (source : SocketAddr)
    (outs : Array (Io.Out ByteArray)) (evs : Array (Api.Event ByteArray))
    (took : Nat := 0) : Network :=
  let sent := outs.filterMap fun
    | .send to data => some (to, source, data)
    | _ => none
  let directData := sent.foldl (init := n.directData) fun acc (to, src, data) =>
    if data[0]? == some PacketType.cryptoData && !acc.contains (src, to) then
      acc.push (src, to)
    else acc
  let newEvents := evs.filterMap fun
    | .messaging (.contactConnection k (some .udp)) => some (i, k, "online:udp")
    | .messaging (.contactConnection k (some .tcp)) => some (i, k, "online:tcp")
    | .messaging (.contactConnection k none) => some (i, k, "offline")
    | .messaging (.contactReliable k data) => some (i, k, s!"reliable {data.toList}")
    | .messaging (.contactMessage k action text) => some (i, k, s!"msg:{action} {text.toList}")
    | _ => none
  let newReceipts := evs.filterMap fun
    | .messaging (.readReceipt _ id) => some (i, id)
    | _ => none
  let orderErrors :=
    if isSourceOrdered evs then n.orderErrors
    else pushBounded n.orderErrors s!"node {i} step {n.steps}: {evs.map eventSource}"
  let (ledgers, windowErrors) :=
    match n.nodes[i]?, n.ledgers[i]? with
    | some (_, .full node), some (some l) =>
      let l' : WindowLedger := { l with took := l.took + took, emitted := l.emitted + evs.size }
      let balanced := ((l'.initial + l'.took : Nat) : Int) == node.clientWindow + l'.emitted
      let counter := node.metrics.eventCount .api .client == l'.emitted
      let errs :=
        if balanced && counter then n.windowErrors
        else
          pushBounded n.windowErrors
            s!"node {i} step {n.steps}: init={l'.initial} took={l'.took} window={node.clientWindow} emitted={l'.emitted}"
      (n.ledgers.setIfInBounds i (some l'), errs)
    | _, _ => (n.ledgers, n.windowErrors)
  { n with
    queue := n.queue ++ sent
    events := n.events ++ newEvents
    receipts := n.receipts ++ newReceipts
    directData, ledgers, windowErrors, orderErrors }

private def checkCallWindow (n : Network) (i : Nat) (before after : Node ByteArray Sec)
    (evs : Array (Api.Event ByteArray)) : Network :=
  if before.clientWindow == after.clientWindow && evs.isEmpty then
    n
  else
    { n with
      windowErrors := pushBounded n.windowErrors
        s!"node {i} call changed window {before.clientWindow} to {after.clientWindow}" }

/-- Add a full node with explicit startup options. -/
def addFull (n : Network) (opts : Node.Options := {}) : Network :=
  let i := n.nodes.size
  let source := hostAddr i
  let (node, out, _) := Node.start opts n.clock n.entropy
  let n :=
    { n with
      nodes := n.nodes.push (source, .full node)
      ledgers := n.ledgers.push (some { initial := opts.initialClientWindow })
      wokeCounts := n.wokeCounts.push 0
      steps := n.steps + 1 }
  n.recordOuts i source out #[]

/-- Add a full node when `full` is true, or a bootstrap node otherwise. -/
def add (n : Network) (full : Bool) (initialRoom : Nat := 1_000_000) : Network :=
  if full then n.addFull { initialClientWindow := initialRoom }
  else
    let i := n.nodes.size
    let source := hostAddr i
    let (boot, out, _) := Node.Bootstrap.start {} n.clock n.entropy
    let n :=
      { n with
        nodes := n.nodes.push (source, .boot boot)
        ledgers := n.ledgers.push none
        wokeCounts := n.wokeCounts.push 0
        steps := n.steps + 1 }
    n.recordOuts i source out #[]

def stepIo (n : Network) (i : Nat) (ev : Io.Event ByteArray) : Network :=
  if n.dead.contains i then n
  else match n.nodes[i]? with
    | none => n
    | some (source, h) =>
      let (h', outs, evs) := h.stepIo n.clock n.entropy ev
      let n := { n with nodes := n.nodes.setIfInBounds i (source, h'), steps := n.steps + 1 }
      n.recordOuts i source outs evs

def stepWokeEvs (n : Network) (i : Nat) : Network × Array (Api.Event ByteArray) :=
  if n.dead.contains i then (n, #[])
  else match n.nodes[i]? with
    | none => (n, #[])
    | some (source, h) =>
      let (h', outs, evs) := h.stepWoke n.clock n.entropy
      let n :=
        { n with
          nodes := n.nodes.setIfInBounds i (source, h')
          wokeCounts := n.wokeCounts.modify i (· + 1)
          steps := n.steps + 1 }
      (n.recordOuts i source outs evs, evs)

def stepWoke (n : Network) (i : Nat) : Network :=
  (n.stepWokeEvs i).1

def stepTook (n : Network) (i : Nat) (room : Nat) :
    Network × Array (Api.Event ByteArray) :=
  if n.dead.contains i then (n, #[])
  else match n.nodes[i]? with
    | some (source, .full node) =>
      let (node', out) := node.step n.clock n.entropy (.clientTook room)
      let n := { n with nodes := n.nodes.setIfInBounds i (source, .full node'), steps := n.steps + 1 }
      (n.recordOuts i source out.io out.events room, out.events)
    | _ => (n, #[])

def callMessaging (n : Network) (i : Nat) {α : Type} (op : Messaging.ClientOp ByteArray α) :
    Option α × Network :=
  if n.dead.contains i then (none, n)
  else match n.nodes[i]? with
    | some (source, .full node) =>
      let (res, node', out) := node.callMessaging n.clock n.entropy op
      let n := n.checkCallWindow i node node' out.events
      let n := { n with nodes := n.nodes.setIfInBounds i (source, .full node'), steps := n.steps + 1 }
      (some res, n.recordOuts i source out.io out.events)
    | _ => (none, n)

def callConference (n : Network) (i : Nat) {α : Type} (op : Conference.ClientOp ByteArray α) :
    Option α × Network :=
  if n.dead.contains i then (none, n)
  else match n.nodes[i]? with
    | some (source, .full node) =>
      let (res, node', out) := node.callConference n.clock n.entropy op
      let n := n.checkCallWindow i node node' out.events
      let n := { n with nodes := n.nodes.setIfInBounds i (source, .full node'), steps := n.steps + 1 }
      (some res, n.recordOuts i source out.io out.events)
    | _ => (none, n)

def callGroup (n : Network) (i : Nat) {α : Type} (op : Group.Op ByteArray α) :
    Option α × Network :=
  if n.dead.contains i then (none, n)
  else match n.nodes[i]? with
    | some (source, .full node) =>
      let (res, node', out) := node.callGroup n.clock n.entropy op
      let n := n.checkCallWindow i node node' out.events
      let n := { n with nodes := n.nodes.setIfInBounds i (source, .full node'), steps := n.steps + 1 }
      (some res, n.recordOuts i source out.io out.events)
    | _ => (none, n)

/-- Stop node `i`, enqueue shutdown datagrams, and mark it offline. -/
def stopNode (n : Network) (i : Nat) : Network × Array (SocketAddr × ByteArray) :=
  match n.nodes[i]? with
  | none => (n, #[])
  | some (source, h) =>
    let (h', outs) := h.stop n.clock n.entropy
    let n := match h, h' with
      | .full before, .full after => n.checkCallWindow i before after #[]
      | _, _ => n
    let sent := outs.filterMap fun | .send to data => some (to, data) | _ => none
    let n :=
      { n with
        nodes := n.nodes.setIfInBounds i (source, h')
        dead := i :: n.dead
        steps := n.steps + 1 }
    (n.recordOuts i source outs #[], sent)

def deliver (n : Network) : Nat → Network
  | 0 => if n.queue.isEmpty then n else { n with exhausted := true }
  | fuel + 1 =>
    if n.queue.isEmpty then n
    else
      let queue := n.queue
      let n := queue.foldl (init := { n with queue := #[] }) fun n (to, source, data) =>
        match n.nodes.findIdx? (·.1 == to) with
        | some i => n.stepIo i (.datagram source data)
        | none => n
      n.deliver fuel

def nextWake (n : Network) : Option Time :=
  (List.range n.nodes.size).foldl (init := none) fun acc i =>
    if n.dead.contains i then acc
    else match n.nodes[i]? with
      | some (_, h) => Time.earliest acc h.latest
      | none => acc

/-- Advance to `stopAt` by jumping to the soonest `latest` deadline across live
nodes and delivering queued datagrams after each round. -/
def runUntil (n : Network) (stopAt : Time) : Nat → Network
  | 0 => { n with exhausted := true }
  | fuel + 1 =>
    let n := n.deliver 500
    if n.exhausted then n
    else match n.nextWake with
      | none => { n with now := stopAt }
      | some t =>
        if t > stopAt then { n with now := stopAt }
        else
          let now := Time.max n.now t
          let n := { n with now }
          let n := (List.range n.nodes.size).foldl (init := n) fun n i =>
            if n.dead.contains i then n
            else match n.nodes[i]? with
              | some (_, h) => if h.latest.any (· ≤ now) then n.stepWoke i else n
              | none => n
          n.runUntil stopAt fuel

def runFor (n : Network) (d : Duration) (fuel : Nat := 20_000) : Network :=
  n.runUntil (n.now + d) fuel

def host? (n : Network) (i : Nat) : Option Host :=
  n.nodes[i]?.map (·.2)

def full? (n : Network) (i : Nat) : Option (Node ByteArray Sec) :=
  match n.host? i with
  | some (.full node) => some node
  | _ => none

def windowState? (n : Network) (i : Nat) : Option (Int × Bool) :=
  (n.full? i).map fun node => (node.clientWindow, node.buffered)

def identity? (n : Network) (i : Nat) : Option (PublicKey ByteArray .identity) :=
  (n.host? i).bind Host.identityPublic?

def nodeId? (n : Network) (i : Nat) : Option (PublicKey ByteArray .node) :=
  (n.host? i).map Host.nodePublic

def selfConnection? (n : Network) (i : Nat) : Option (Option Transport) :=
  (n.callMessaging i .selfConnection).1

def contactState? (n : Network) (i j : Nat) : Option Messaging.ContactState := do
  let key ← n.identity? j
  let info ← (n.callMessaging i (.contactInfo key)).1.join
  some info.state

def totalAnnounces (n : Network) : Nat :=
  n.nodes.foldl (fun sum (_, h) => sum + h.announceCount) 0

def overLimitSizes (n : Network) : List (Nat × Size) :=
  (List.range n.nodes.size).foldl (init := []) fun acc i =>
    match n.nodes[i]? with
    | none => acc
    | some (_, h) =>
      let bad := h.sizes.filter fun s =>
        match s.limit with
        | some lim => s.count > lim
        | none => false
      acc ++ bad.map (i, ·)

end Network

/-- Build 20 nodes bootstrapped from node 0: 18 bootstrap nodes and 2 full
nodes at indices 1 and 2. -/
def mkNetwork (room2 : Nat := 1_000_000) : Network :=
  let n := (List.range 20).foldl (init := {}) fun (n : Network) i =>
    n.add (i == 1 || i == 2) (if i == 2 then room2 else 1_000_000)
  let first : Option (NodeInfo ByteArray) := (n.nodeId? 0).map (⟨hostAddr 0, ·⟩)
  (List.range 20).foldl (init := n) fun n i =>
    match first with
    | some info => if i == 0 then n else n.stepIo i (.bootstrap info)
    | none => n

/-- Drain held events on node `i` one slot at a time. Uses `.wakeUp` whenever an
internal packet left `clientWindow > 0` with `pending` still true. -/
def drainOneByOne (n : Network) (i : Nat) (sawDrainAt sawDrainWoke : Bool) :
    Nat → Network × Bool × Bool
  | 0 => (n, sawDrainAt, sawDrainWoke)
  | fuel + 1 =>
    match n.full? i with
    | none => (n, sawDrainAt, sawDrainWoke)
    | some node =>
      if !node.buffered then (n, sawDrainAt, sawDrainWoke)
      else if node.clientWindow > 0 then
        let (n', evs) := n.stepWokeEvs i
        drainOneByOne n' i sawDrainAt (sawDrainWoke || !evs.isEmpty) fuel
      else
        let (n', evs) := n.stepTook i ((-node.clientWindow).toNat + 1)
        let armed := match n'.full? i with
          | some after =>
            evs.isEmpty && after.buffered && after.clientWindow > 0 && after.latest == some n'.now
          | none => false
        drainOneByOne n' i (sawDrainAt || armed) sawDrainWoke fuel

/-- Send single messages from `sender` to `receiver` until `receiver` has no
remaining `clientWindow`. -/
def consumeWindow (n : Network) (sender receiver : Nat) : Nat → Network
  | 0 => n
  | fuel + 1 =>
    match n.full? receiver, n.identity? receiver with
    | some node, some key =>
      if node.clientWindow ≤ 0 then n
      else
        let (_, n') := n.callMessaging sender (.sendMessage key false "pad".toUTF8)
        consumeWindow (n'.deliver 500) sender receiver fuel
    | _, _ => n

def befriend (n : Network) (i j : Nat) : Network :=
  match n.identity? j with
  | some key => (n.callMessaging i (.addContactNoRequest key)).2
  | none => n

def eventsOf (n : Network) (i : Nat) : List String :=
  (n.events.filter (·.1 == i)).toList.map (·.2.2)

def eventsFrom (n : Network) (i : Nat) (peer : Option (PublicKey ByteArray .identity)) : Bool :=
  (n.events.filter (·.1 == i)).all fun (_, k, _) => some k == peer

/-- Build a network with bootstrap node 0, full nodes at indices
`1..fullOpts.length`, and `extraBoots` more bootstrap nodes, all bootstrapped
from node 0. -/
def mkNetworkWith (extraBoots : Nat) (fullOpts : List Node.Options) : Network :=
  let n := ({} : Network).add false
  let n := fullOpts.foldl (fun n opts => n.addFull opts) n
  let n := (List.range extraBoots).foldl (fun n _ => n.add false) n
  let first : Option (NodeInfo ByteArray) := (n.nodeId? 0).map (⟨hostAddr 0, ·⟩)
  (List.range n.nodes.size).foldl (init := n) fun n i =>
    match first with
    | some info => if i == 0 then n else n.stepIo i (.bootstrap info)
    | none => n

def pairContacts (n : Network) (i j : Nat) : Network :=
  befriend (befriend n i j) j i

/-- Advance in 2-second slices until `done` holds or `slices` runs out. -/
def runUntilDone (n : Network) (done : Network → Bool) : Nat → Network
  | 0 => n
  | k + 1 =>
    if done n || n.exhausted then n
    else runUntilDone (n.runFor (.seconds 2)) done k

def bothOnline (i j : Nat) (n : Network) : Bool :=
  n.contactState? i j == some (.online .udp) && n.contactState? j i == some (.online .udp)

def totalCalls (m : Metrics) : Nat :=
  m.calls.toList.foldl (fun sum (_, _, c) => sum + c) 0

def totalWakeups (m : Metrics) : Nat :=
  m.wakeups.foldl (fun sum _ c => sum + c) 0

def peerLayerPackets (n : Node ByteArray Sec) : Nat :=
  match n.layerCounts.find? (·.1 == .session) with
  | some (_, counts) => counts.foldl (fun sum _ c => sum + c.packets) 0
  | none => 0

def addOfflineContacts (n : Network) (i count baseSeed : Nat) : Network :=
  (List.range count).foldl (init := n) fun n k =>
    let (sk, _) := (FakeCrypto.entropyOfNat (baseSeed + k)).secretKey (role := .identity)
    (n.callMessaging i (.addContactNoRequest sk.publicKey)).2

/-- Measure the cross-layer calls on `receiver` for delivering a single `0x1b`
message datagram from `sender`, and confirm the message event arrived. -/
def singleMessageCalls (n : Network) (sender receiver : Nat) (label : String) :
    Option (Nat × Nat × Bool) := do
  let n := n.deliver 500
  let sNode ← n.full? sender
  let rNode ← n.full? receiver
  let (_, _, sOut) :=
    sNode.callMessaging n.clock (FakeCrypto.entropyOfNat 70_001)
      (.sendMessage rNode.identityPublic false label.toUTF8)
  let pkt ← sOut.io.findSome? fun
    | .send to data =>
      if to == hostAddr receiver && data[0]? == some PacketType.cryptoData then some data
      else none
    | _ => none
  let (rAfter, rOut) :=
    rNode.step n.clock (FakeCrypto.entropyOfNat 70_002)
      (.io #[.datagram (hostAddr sender) pkt])
  let gotMsg := rOut.events.any fun
    | .messaging (.contactMessage k false txt) =>
      k == sNode.identityPublic && txt == label.toUTF8
    | _ => false
  let (_, rSent, _) :=
    rNode.callMessaging n.clock (FakeCrypto.entropyOfNat 70_003)
      (.sendMessage sNode.identityPublic false label.toUTF8)
  some (totalCalls rAfter.metrics - totalCalls rNode.metrics,
    totalCalls rSent.metrics - totalCalls rNode.metrics,
    gotMsg)

def wakeDelta (a b : Network) (i : Nat) : Nat × Nat × Nat × Nat :=
  let steps := b.wokeCounts.getD i 0 - a.wokeCounts.getD i 0
  match a.full? i, b.full? i with
  | some na, some nb =>
    ( steps
    , nb.metrics.wakeupCount .session - na.metrics.wakeupCount .session
    , nb.metrics.wakeupCount .messaging - na.metrics.wakeupCount .messaging
    , totalWakeups nb.metrics - totalWakeups na.metrics )
  | _, _ => (999, 999, 999, 999)

/-- Verify `noiseOnly` nodes connect to each other and refuse `classic` peers. -/
def noiseChecks : List Check :=
  let base := (mkNetworkWith 7
    [ { handshakeMode := .noiseOnly }
    , { handshakeMode := .noiseOnly }
    , { handshakeMode := .classic } ]).runFor (.seconds 30)
  let both := runUntilDone (pairContacts base 1 2) (bothOnline 1 2) 30
  let (msgId, bothTalk) := match both.identity? 2 with
    | none => (none, both)
    | some k2 =>
      let (r, n) := both.callMessaging 1 (.sendMessage k2 false "noise-hi".toUTF8)
      (r.bind Except.toOption, n.runFor (.seconds 2))
  let mixed := (pairContacts base 1 3).runFor (.seconds 60)
  let noiseOut := ((both.full? 1).bind fun u =>
    u.metrics.datagramsOut[(0x1c : UInt8)]?.map (·.packets)).getD 0
  let classicHsOut := ((both.full? 1).bind fun u =>
    u.metrics.datagramsOut[PacketType.cryptoHandshake]?.map (·.packets)).getD 0
  let wantMsg := s!"msg:false {"noise-hi".toUTF8.toList}"
  [ equal "noiseOnly pair connects over UDP and talks"
      (both.contactState? 1 2, both.contactState? 2 1,
        (eventsOf bothTalk 2).contains wantMsg,
        msgId.any fun id => bothTalk.receipts.contains (1, id),
        decide (noiseOut > 0), classicHsOut,
        bothTalk.exhausted)
      (some (.online .udp), some (.online .udp), true, true, true, 0, false)
  , equal "noiseOnly and classic do not connect"
      (mixed.contactState? 1 3, mixed.contactState? 3 1,
        eventsOf mixed 1, eventsOf mixed 3, mixed.exhausted)
      (some .offline, some .offline, [], [], false) ]

/-- Verify `deleteContact` emits `contactRemoved` to `Group`, idle wake-up rate,
multi-contact UDP wake-up sharing, and O(1) call-count scaling per packet. -/
def groupAndScalingChecks : IO (List Check) := do
  let settled5 := (mkNetworkWith 7 (List.replicate 5 {})).runFor (.seconds 30)
  -- One online UDP contact (1 <-> 2).
  let one := runUntilDone (pairContacts settled5 1 2) (bothOnline 1 2) 30
  let oneStart := one.runFor (.seconds 5)
  let oneEnd := oneStart.runFor (.seconds 20)
  let (woke1, peerW1, msgW1, totalW1) := wakeDelta oneStart oneEnd 1
  -- End-to-end deleteContact -> Group contactRemoved -> probing resumes for contact 3.
  let (grpRes, withGrp0) := one.callGroup 1 (.create .closed "solo".toUTF8 "alice".toUTF8)
  let withGrp := withGrp0.runFor (.seconds 1)
  let (delOk, afterDel) := match withGrp.identity? 2 with
    | some k2 => withGrp.callMessaging 1 (.deleteContact k2)
    | none => (none, withGrp)
  let immediateWake := (afterDel.full? 1).bind (·.latest) == some afterDel.now
  let mgBefore := ((afterDel.full? 1).map (·.metrics.eventCount .messaging .group)).getD 0
  let maBefore := ((afterDel.full? 1).map (·.metrics.eventCount .messaging .api)).getD 0
  let (afterNotify, notifyEvs) := afterDel.stepWokeEvs 1
  let mgAfter := ((afterNotify.full? 1).map (·.metrics.eventCount .messaging .group)).getD 0
  let maAfter := ((afterNotify.full? 1).map (·.metrics.eventCount .messaging .api)).getD 0
  let quietStart := afterNotify.deliver 500
  let quietEnd := quietStart.runFor (.seconds 30)
  let grpWakesQuiet := match quietStart.full? 1, quietEnd.full? 1 with
    | some a, some b => b.metrics.wakeupCount .group - a.metrics.wakeupCount .group
    | _, _ => 999
  let grpCallsQuiet := match quietStart.full? 1, quietEnd.full? 1 with
    | some a, some b => b.metrics.callCount .group .messaging - a.metrics.callCount .group .messaging
    | _, _ => 999
  let resumed0 := runUntilDone (pairContacts quietEnd 1 3) (bothOnline 1 3) 30
  let resumed := resumed0.runFor (.seconds 2)
  let grpWakesResumed := match quietEnd.full? 1, resumed.full? 1 with
    | some a, some b => b.metrics.wakeupCount .group - a.metrics.wakeupCount .group
    | _, _ => 0
  let grpCallsResumed := match quietEnd.full? 1, resumed.full? 1 with
    | some a, some b => b.metrics.callCount .group .messaging - a.metrics.callCount .group .messaging
    | _, _ => 0
  let peer3GrpEvs := match quietEnd.full? 3, resumed.full? 3 with
    | some a, some b => b.metrics.eventCount .messaging .group - a.metrics.eventCount .messaging .group
    | _, _ => 0
  -- Connect four UDP contacts to node 1 and stagger them within the 500 ms slack.
  let four0 := [2, 3, 4, 5].foldl (fun n j => pairContacts n 1 j) settled5
  let four := runUntilDone four0 (fun n => [2, 3, 4, 5].all fun j => bothOnline 1 j n) 30
  let allFourOnline := [2, 3, 4, 5].all fun j => four.contactState? 1 j == some (.online .udp)
  let staggered := [2, 3, 4, 5].foldl (init := four) fun n j =>
    match n.identity? j with
    | some k => (n.callMessaging 1 (.sendMessage k false "sync".toUTF8)).2.runFor (.millis 100)
    | none => n
  let fourStart := staggered.runFor (.seconds 5)
  let fourEnd := fourStart.runFor (.seconds 20)
  let (woke4, peerW4, msgW4, totalW4) := wakeDelta fourStart fourEnd 1
  -- Call-count scaling for one contact message across 1, 4, and 24 contacts.
  let many := addOfflineContacts fourEnd 1 20 80_000
  let calls1 := singleMessageCalls oneEnd 2 1 "scale"
  let calls4 := singleMessageCalls fourEnd 2 1 "scale"
  let calls24 := singleMessageCalls many 2 1 "scale"
  let anyExh :=
    oneEnd.exhausted || quietEnd.exhausted || resumed.exhausted || fourEnd.exhausted
  let over := oneEnd.overLimitSizes ++ resumed.overLimitSizes ++ fourEnd.overLimitSizes
    ++ many.overLimitSizes
  IO.println s!"metrics: idle1=(steps={woke1}, peer={peerW1}, msg={msgW1}, total={totalW1}) idle4=(steps={woke4}, peer={peerW4}, msg={msgW4}, total={totalW4}) calls=(1:{repr calls1}, 4:{repr calls4}, 24:{repr calls24}) probe=(wakes={grpWakesResumed}, calls={grpCallsResumed}, peer3Evs={peer3GrpEvs})"
  pure
    [ equal "deleteContact delivers contactRemoved to Group only"
        (grpRes.any Except.isOk, delOk, immediateWake,
          mgAfter - mgBefore, maAfter - maBefore, notifyEvs.isEmpty)
        (true, some true, true, 1, 0, true)
    , equal "Group stops probing after last online contact is deleted"
        (grpWakesQuiet, grpCallsQuiet) (0, 0)
    , holds s!"Group resumes probing when next contact comes online (wakes={grpWakesResumed}, calls={grpCallsResumed}, peer3Evs={peer3GrpEvs})"
        (resumed.contactState? 1 3 == some (.online .udp)
          && grpWakesResumed ≥ 1 && grpCallsResumed ≥ 2 && peer3GrpEvs ≥ 2)
    , holds s!"idle full node with 1 UDP contact wakes at low rate over 20 s (steps={woke1}, peer={peerW1}, msg={msgW1}, total={totalW1})"
        (one.contactState? 1 2 == some (.online .udp)
          && peerW1 ≥ 8 && peerW1 ≤ 25 && msgW1 == 0 && woke1 ≤ 60)
    , holds s!"4 UDP contacts share wake-ups over 20 s (peer1={peerW1}, peer4={peerW4}, steps1={woke1}, steps4={woke4}, total4={totalW4})"
        (allFourOnline && msgW4 == 0 && peerW4 < 3 * peerW1 && woke4 < 3 * woke1)
    , equal "single-message call count is independent of contact count"
        (calls1.map (·.2.2), calls1 == calls4, calls4 == calls24)
        (some true, true, true)
    , equal "scaling scenarios stay within fuel and size limits"
        (anyExh, over) (false, []) ]

def main : IO UInt32 := do
  let initial := mkNetwork
  let fullCount := (initial.nodes.filter (·.2.isFull)).size
  let bootCount := initial.nodes.size - fullCount
  let settled := initial.runFor (.seconds 30)
  let contacts := (befriend (befriend settled 1 2) 2 1).runFor (.seconds 60)
  let strangers := (befriend settled 1 2).runFor (.seconds 60)
  let (badKind, ok160, ok69, msgId, afterSend) :=
    match contacts.identity? 2 with
    | none => (none, false, false, none, contacts)
    | some key =>
      let (rBad, n) := contacts.callMessaging 1 (.sendReliable key (ByteArray.mk #[64, 1, 2, 3]))
      let (r160, n) := n.callMessaging 1 (.sendReliable key (ByteArray.mk #[160, 1, 2, 3]))
      let (r69, n) := n.callMessaging 1 (.sendReliable key (ByteArray.mk #[69, 4, 5]))
      let (rMsg, n) := n.callMessaging 1 (.sendMessage key false "hello".toUTF8)
      (rBad.bind errOf, r160.any Except.isOk, r69.any Except.isOk, rMsg.bind Except.toOption, n)
  let talking := afterSend.runFor (.seconds 1)
  let later := talking.runFor (.seconds 90)
  let alone := ({ later with dead := [2] }).runFor (.seconds 60)
  let (stoppedNet, stopSent) := later.stopNode 2
  let afterStop := stoppedNet.deliver 500
  let gotReceipt := msgId.any fun id => later.receipts.contains (1, id)
  let stopSendsKill := stopSent.any fun (to, data) =>
    to == hostAddr 1 && data[0]? == some PacketType.cryptoData
  let helloLabel := s!"msg:false {"hello".toUTF8.toList}"
  -- Zero initial window on node 2: negative window, pending, drainAt, and single-step event order.
  let tightSettled := (mkNetwork 0).runFor (.seconds 30)
  let tightContacts := (befriend (befriend tightSettled 1 2) 2 1).runFor (.seconds 60)
  let tightInit := tightContacts.windowState? 2
  let debt0 := (tightInit.map fun (w, _) => (-w).toNat).getD 0
  let (_, tightCalled) := tightContacts.callMessaging 2 (.setName "bob".toUTF8)
  let (_, tightCalled) := tightCalled.callConference 2 (.create .text)
  let (tightPaid, paidEvs) := tightCalled.stepTook 2 debt0
  let (tightDrained, sawDrainAt, sawDrainWoke) := drainOneByOne tightPaid 2 false false 32
  let tightReady := tightDrained.deliver 500
  let tightZero := consumeWindow tightReady 1 2 10
  let (invitesOk, afterInvites) :=
    match tightZero.identity? 2 with
    | none => (false, tightZero)
    | some key2 =>
      let (rGrp, n) := tightZero.callGroup 1 (.create .closed "room".toUTF8 "alice".toUTF8)
      let (rConf, n) := n.callConference 1 (.create .text)
      match rGrp.bind Except.toOption, rConf.bind Except.toOption with
      | some grpId, some confId =>
        -- Send in reverse source-layer order: Group, then Conference, then Messaging.
        let (iGrp, n) := n.callGroup 1 (.invite grpId key2)
        let (iConf, n) := n.callConference 1 (.invite confId key2)
        let (iMsg, n) := n.callMessaging 1 (.sendMessage key2 false "ordered".toUTF8)
        (iGrp.any Except.isOk && iConf.any Except.isOk && iMsg.any Except.isOk, n)
      | _, _ => (false, n)
  let tightQueued := afterInvites.deliver 500
  let (tightOrdered, batchEvs) := tightQueued.stepTook 2 10
  let (_, tightFinal) := tightOrdered.callMessaging 2 (.setStatusMessage "ok".toUTF8)
  let allOverLimit :=
    settled.overLimitSizes ++ contacts.overLimitSizes ++ talking.overLimitSizes
      ++ later.overLimitSizes ++ alone.overLimitSizes ++ afterStop.overLimitSizes
      ++ strangers.overLimitSizes ++ tightFinal.overLimitSizes
  let anyExhausted :=
    settled.exhausted || contacts.exhausted || talking.exhausted
      || later.exhausted || alone.exhausted || afterStop.exhausted
      || strangers.exhausted || tightFinal.exhausted
  let allRoomErrors :=
    alone.windowErrors ++ afterStop.windowErrors ++ strangers.windowErrors ++ tightFinal.windowErrors
  let allOrderErrors :=
    alone.orderErrors ++ afterStop.orderErrors ++ strangers.orderErrors ++ tightFinal.orderErrors
  let extraChecks ← groupAndScalingChecks
  run <|
    [ equal "network has 18 bootstrap and 2 full nodes" (bootCount, fullCount) (18, 2)
    , equal "full nodes connect over UDP after start"
        (settled.selfConnection? 1, settled.selfConnection? 2)
        (some (some .udp), some (some .udp))
    , equal "bootstrap node has no client or identity"
        (settled.selfConnection? 3, settled.identity? 3) (none, none)
    , holds "announces are stored on the network" (contacts.totalAnnounces ≥ 2)
    , equal "first contact sees second online over UDP" (eventsOf contacts 1) ["online:udp"]
    , equal "second contact sees first online over UDP" (eventsOf contacts 2) ["online:udp"]
    , equal "contact events name the expected peer"
        (eventsFrom contacts 1 (contacts.identity? 2), eventsFrom contacts 2 (contacts.identity? 1))
        (true, true)
    , equal "contactInfo reports online over UDP"
        (contacts.contactState? 1 2, contacts.contactState? 2 1)
        (some (.online .udp), some (.online .udp))
    , equal "contacts exchange direct UDP session packets"
        (contacts.directData.contains (hostAddr 1, hostAddr 2),
          contacts.directData.contains (hostAddr 2, hostAddr 1))
        (true, true)
    , equal "disallowed reliable kind 64 is rejected" badKind (some .badType)
    , equal "allowed reliable packets and message are accepted"
        (ok160, ok69, msgId.isSome) (true, true, true)
    , equal "reliable packets and message arrive" (eventsOf talking 2)
        ["online:udp", "reliable [160, 1, 2, 3]", "reliable [69, 4, 5]", helloLabel]
    , holds "sender receives read receipt for message" gotReceipt
    , equal "connection stays up"
        (eventsOf later 1, (eventsOf later 2).length) (["online:udp"], 4)
    , equal "disappearing contact goes offline" (eventsOf alone 1) ["online:udp", "offline"]
    , holds "Node.stop emits shutdown packet to contact" stopSendsKill
    , equal "delivered shutdown packet marks contact offline"
        (eventsOf afterStop 1) ["online:udp", "offline"]
    , equal "no connection without mutual friendship"
        (eventsOf strangers 1, eventsOf strangers 2) ([], [])
    , equal "clocks advance together in microseconds and seconds"
        (alone.now, alone.clock.unix)
        (startTime + Duration.seconds 241, UnixTime.ofSeconds (1_700_000_000 + 241))
    , equal "deadline and delivery loops stay within fuel" anyExhausted false
    , equal "all collection sizes stay within limits" allOverLimit []
    , equal "zero-window peer records a negative window and holds packets"
        (tightContacts.contactState? 1 2,
          tightInit.map fun (w, b) => (decide (w < 0), b),
          tightCalled.windowState? 2 == tightInit)
        (some (.online .udp), some (true, true), true)
    , equal "repaying the exact negative window clears it without draining"
        (tightPaid.windowState? 2, paidEvs.isEmpty) (some (0, true), true)
    , equal "internal packet arms drainAt and wakes without drift"
        (sawDrainAt, sawDrainWoke,
          (tightReady.windowState? 2).map fun (w, b) => (decide (w < 0), b),
          tightReady.contactState? 2 1)
        (true, true, some (false, false), some (.online .udp))
    , equal "single-step drain orders Messaging, Conference, then Group"
        (invitesOk, tightQueued.windowState? 2,
          batchEvs.filterMap eventTag, batchEvs.map eventSource,
          tightOrdered.windowState? 2, tightFinal.windowState? 2)
        (true, some (0, true),
          #["messaging:message", "conference:invite", "group:invite"],
          #["messaging", "conference", "group"],
          some (7, false), some (7, false))
    , equal "client's window invariant holds on every step and call" allRoomErrors #[]
    , equal "every step emits events in ascending source-layer order" allOrderErrors #[]
    , holds "node layerCounts records peer session packets"
        (((talking.full? 1).map peerLayerPackets).any (· > 0)) ]
    ++ noiseChecks ++ extraChecks
