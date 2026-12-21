import Test.Check
import Test.FakeCrypto
import Tox.Node.Info
import Tox.Node.Node
import Tox.Node.Trace

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Test
open scoped Test.FakeCrypto

abbrev Sec := Test.FakeCrypto.Secret
abbrev Boot := Node.Bootstrap ByteArray Sec
abbrev FullNode := Node ByteArray Sec

-- Compile-time endpoint-interface isolation: each layer can only call its own endpoint role.
#guard_msgs (drop info) in
#check_failure (inferInstance : HasOp (Group.Below ByteArray) (Overlay.EndpointOp ByteArray .node))
#guard_msgs (drop info) in
#check_failure (inferInstance : HasOp (Session.Below ByteArray) (Overlay.EndpointOp ByteArray .member))
#guard_msgs (drop info) in
#check_failure (inferInstance : HasOp (OnionRouter.Below ByteArray) (Overlay.EndpointOp ByteArray .node))
#guard_msgs (drop info) in
#check_failure (inferInstance : HasOp (OnionRouter.Below ByteArray) (Overlay.EndpointOp ByteArray .member))
#guard_msgs (drop info) in
#check_failure (inferInstance : HasOp (Overlay.netInterface ByteArray) (Overlay.EndpointOp ByteArray .node))
#guard_msgs (drop info) in
#check_failure (inferInstance : HasOp (Overlay.netInterface ByteArray) (Overlay.EndpointOp ByteArray .member))

-- Compile-time client-interface isolation: internal layer ops stay hidden from Api.
#guard_msgs (drop info) in
#check_failure (inferInstance : HasOp (Api.interface ByteArray) (Messaging.InternalOp ByteArray))
#guard_msgs (drop info) in
#check_failure (inferInstance : HasOp (Api.interface ByteArray) (Conference.InternalOp ByteArray))

-- Compile-time messaging isolation: Group and Conference see only InternalOp.
example : HasOp (Group.Below ByteArray) (Messaging.InternalOp ByteArray) := inferInstance
example : HasOp (Conference.Below ByteArray) (Messaging.InternalOp ByteArray) := inferInstance
example : Type _ := HasOp (Group.Below ByteArray) (Messaging.ClientOp ByteArray)
example : Type _ := HasOp (Conference.Below ByteArray) (Messaging.ClientOp ByteArray)
#guard_msgs (drop info) in
#check_failure (inferInstance : HasOp (Group.Below ByteArray) (Messaging.ClientOp ByteArray))
#guard_msgs (drop info) in
#check_failure (inferInstance : HasOp (Conference.Below ByteArray) (Messaging.ClientOp ByteArray))

def addr (n : UInt8) : SocketAddr :=
  ⟨.v4 ((Bytes.ofByteArray? (ByteArray.mk #[1, 2, 3, n])).getD default), 33445⟩

def lanAddr : SocketAddr :=
  ⟨.v4 ((Bytes.ofByteArray? (ByteArray.mk #[192, 168, 1, 7])).getD default), 33445⟩

def client : SocketAddr := addr 100

def start : Time := Time.ofSeconds 10_000
def startUnix : UnixTime := UnixTime.ofSeconds 1_700_000_000

def clockAt (now : Time) : Clock :=
  ⟨now, startUnix + (now.since start).toSeconds⟩

def errOf {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

def overLimit (xs : List Size) : List Size :=
  xs.filter fun s =>
    match s.limit with
    | some lim => s.count > lim
    | none => false

def sizeCount (xs : List Size) (name : String) : Option Nat :=
  (xs.find? (·.name == name)).map (·.count)

def sentDatagrams (outs : Array (Io.Out ByteArray)) : Array (SocketAddr × ByteArray) :=
  outs.filterMap fun
    | .send to data => some (to, data)
    | _ => none

def closedStreams (outs : Array (Io.Out ByteArray)) : Array StreamId :=
  outs.filterMap fun
    | .close stream => some stream
    | _ => none

def startBoot (n : Nat) (opts : Node.Bootstrap.Options := {}) :
    Boot × Array (Io.Out ByteArray) :=
  let (b, out, _) := Node.Bootstrap.start opts (clockAt start) (FakeCrypto.entropyOfNat n)
  (b, out)

def bootNode (n : Nat) : Boot :=
  (startBoot n).1

/-- Deliver one datagram to a bootstrap node and collect outgoing datagrams. -/
def deliverOne (b : Boot) (now : Time) (seed : Nat) (source : SocketAddr)
    (datagram : ByteArray) : Boot × Array (SocketAddr × ByteArray) :=
  let (b', out) := b.step (clockAt now) (FakeCrypto.entropyOfNat seed)
    (.io #[.datagram source datagram])
  (b', sentDatagrams out.io)

/-- Forward a datagram along a list of 1-based node hops. Each hop must emit
one datagram to the expected next address. -/
def route (nodes : Array Boot) (seq : Nat) (datagram : ByteArray) :
    List (Nat × SocketAddr × SocketAddr) → Option (Array Boot × Nat × ByteArray)
  | [] => some (nodes, seq, datagram)
  | (idx, source, next) :: rest => do
    let b ← nodes[idx - 1]?
    let (b', outs) := deliverOne b start seq source datagram
    match outs with
    | #[(to, data)] =>
      if to == next then
        route (nodes.setIfInBounds (idx - 1) b') (seq + 1) data rest
      else none
    | _ => none

def identity : SecretKey Sec .identity :=
  ((FakeCrypto.entropyOfNat 60).secretKey (role := .identity)).1

def dataKey : PublicKey ByteArray .data :=
  ((FakeCrypto.entropyOfNat 61).secretKey (role := .data)).1.publicKey

def hopKey (seed : Nat) (pub : PublicKey ByteArray .node) :
    Option (PublicKey ByteArray .onion × SharedKey Sec) :=
  let (sk, _) := (FakeCrypto.entropyOfNat seed).secretKey (role := .onion)
  (sk.shared pub).map (sk.publicKey, ·)

/-- Send one 3-hop onion announce through nodes 1, 2, and 3 to node 4 and open
the response. -/
def sendAnnounce (nodes : Array Boot) (seq : Nat) (pingId : Tag32 ByteArray)
    (transactionId : UInt64) :
    Option (Array Boot × Nat × UInt64 × AnnounceStatus ByteArray) := do
  let b1 ← nodes[0]?
  let b2 ← nodes[1]?
  let b3 ← nodes[2]?
  let b4 ← nodes[3]?
  let (pk1, k1) ← hopKey (101 + seq) b1.nodePublic
  let (pk2, k2) ← hopKey (202 + seq) b2.nodePublic
  let (pk3, k3) ← hopKey (303 + seq) b3.nodePublic
  let shared ← identity.shared b4.nodePublic
  let query : AnnounceQuery ByteArray := ⟨pingId, identity.publicKey, dataKey, transactionId, .empty⟩
  let (qNonce, qSealed, _) := shared.sealFresh query (FakeCrypto.entropyOfNat (400 + seq))
  let req : AnnounceRequest ByteArray := ⟨qNonce, identity.publicKey, qSealed⟩
  let payload : ByteArray := Wire.encode (OnionQuery.announce .current req)
  let step3 : ByteArray := Wire.encode (Hop.mk (addr 4) payload)
  let wrap2 (c3 : ByteArray) : ByteArray :=
    Wire.encode (Hop.mk (addr 3) (Wire.encode (β := ByteArray) (Inner.mk pk3 ⟨c3⟩)))
  let wrap1 (c2 : ByteArray) : ByteArray :=
    Wire.encode (Hop.mk (addr 2) (Wire.encode (β := ByteArray) (Inner.mk pk2 ⟨c2⟩)))
  let (oNonce, c1, _) :=
    Crypto.sealOnion3 k1 k2 k3 step3 wrap2 wrap1 (FakeCrypto.entropyOfNat (500 + seq))
  let first : OnionRequest ByteArray 0 := ⟨oNonce, pk1, ⟨c1⟩, Fixed.zero (returnSize * 0)⟩
  let wire : ByteArray := Wire.encode (OnionPacket.request0 first)
  let hops :=
    [ (1, client, addr 2), (2, addr 1, addr 3), (3, addr 2, addr 4), (4, addr 3, addr 3)
    , (3, addr 4, addr 2), (2, addr 3, addr 1), (1, addr 2, client) ]
  let (nodes', seq', home) ← route nodes (seq + 10) wire hops
  match (Wire.decode home : Option (OnionDelivery ByteArray)) with
  | some (.announce response) =>
    let answer ← response.payload.open shared response.nonce
    some (nodes', seq', response.transactionId, answer.status)
  | _ => none

def pktCount (counts : PacketCounts) (type : UInt8) : Nat :=
  (counts[type]?.map (·.packets)).getD 0

/-- Encode a raw 33-byte local peer discovery datagram (`0x21` plus 32-byte key). -/
def lanPacket (key : PublicKey ByteArray .node) : ByteArray :=
  ByteArray.mk #[PacketType.localDiscovery] ++ key.bytes.data

/-- Wake `b` at `now` and return the updated node plus LAN broadcasts. -/
def broadcasts (b : Boot) (now : Time) (seed : Nat) :
    Boot × Array (UInt16 × ByteArray) :=
  let (b', out) := b.step (clockAt now) (FakeCrypto.entropyOfNat seed) .wakeUp
  let items := out.io.filterMap fun
    | .broadcast port data => some (port, data)
    | _ => none
  (b', items)

/-- Count I/O outputs emitted when `b` receives a local peer discovery packet from
`source`. -/
def discovered (b : Boot) (source : SocketAddr) : Nat :=
  let hello := lanPacket (bootNode 2).nodePublic
  let (_, out) := b.step (clockAt start) (FakeCrypto.entropyOfNat 202)
    (.io #[.datagram source hello])
  out.io.size

/-- Drain queued datagrams between two bootstrap nodes at `addr 1` and
`addr 2`. -/
def drainPair (b1 b2 : Boot) (now : Time) (seq : Nat)
    (queue : Array (SocketAddr × SocketAddr × ByteArray)) : Nat → Boot × Boot × Nat
  | 0 => (b1, b2, seq)
  | fuel + 1 =>
    if queue.isEmpty then (b1, b2, seq)
    else
      let (b1, b2, seq, next) := queue.foldl (init := (b1, b2, seq, #[]))
        fun (b1, b2, seq, acc) (to, src, data) =>
          if to == addr 1 then
            let (b1', outs) := deliverOne b1 now seq src data
            (b1', b2, seq + 1, acc ++ outs.map fun (d, p) => (d, addr 1, p))
          else if to == addr 2 then
            let (b2', outs) := deliverOne b2 now seq src data
            (b1, b2', seq + 1, acc ++ outs.map fun (d, p) => (d, addr 2, p))
          else (b1, b2, seq, acc)
      drainPair b1 b2 now seq next fuel

/-- Drive two bootstrap nodes by `latest` deadlines until `stopAt`. -/
def runPair (b1 b2 : Boot) (now stopAt : Time) (seq : Nat) : Nat → Boot × Boot
  | 0 => (b1, b2)
  | fuel + 1 =>
    match Time.earliest b1.latest b2.latest with
    | none => (b1, b2)
    | some t =>
      if t > stopAt then (b1, b2)
      else
        let now := Time.max now t
        let (b1, q1, seq) :=
          if b1.latest.any (· ≤ now) then
            let (b1', out) := b1.step (clockAt now) (FakeCrypto.entropyOfNat seq) .wakeUp
            (b1', (sentDatagrams out.io).map fun (d, p) => (d, addr 1, p), seq + 1)
          else (b1, #[], seq)
        let (b2, q2, seq) :=
          if b2.latest.any (· ≤ now) then
            let (b2', out) := b2.step (clockAt now) (FakeCrypto.entropyOfNat seq) .wakeUp
            (b2', (sentDatagrams out.io).map fun (d, p) => (d, addr 2, p), seq + 1)
          else (b2, #[], seq)
        let (b1, b2, seq) := drainPair b1 b2 now seq (q1 ++ q2) 50
        runPair b1 b2 now stopAt seq fuel

def bootstrapPair : Boot × Boot :=
  let b1 := bootNode 11
  let b2 := bootNode 12
  let (b1, out) := b1.step (clockAt start) (FakeCrypto.entropyOfNat 600)
    (.io #[.bootstrap ⟨addr 2, b2.nodePublic⟩])
  let q := (sentDatagrams out.io).map fun (d, p) => (d, addr 1, p)
  let (b1, b2, seq) := drainPair b1 b2 start 601 q 50
  runPair b1 b2 start (start + Duration.seconds 10) seq 100

def nodeIdentity (n : FullNode) :
    PublicKey ByteArray .identity × Messaging.Address ByteArray × PublicKey ByteArray .node :=
  let (a, _, _) := n.callMessaging (clockAt start) (FakeCrypto.entropyOfNat 999) .address
  (n.identityPublic, a, n.nodePublic)

def broadcastPorts (outs : Array (Io.Out ByteArray)) : Array UInt16 :=
  outs.filterMap fun
    | .broadcast port _ => some port
    | _ => none

def warnOrError (logs : Array Log) : Array Log :=
  logs.filter fun l => l.level == .warn || l.level == .error

def firstNodesNonce? (outs : Array (SocketAddr × ByteArray)) : Option (Nonce ByteArray) := do
  let (_, data) ← outs[0]?
  match (Wire.decode data : Option (Overlay.DhtPacket ByteArray)) with
  | some (.nodesRequest e) => some e.nonce
  | _ => none

def runBootRepeated (initSeed : Nat) (peer : NodeInfo ByteArray) :
    Array (SocketAddr × ByteArray) × Array (SocketAddr × ByteArray) :=
  let same := FakeCrypto.entropyOfNat 7
  let (b0, _) := startBoot initSeed
  let (b1, o1) := b0.step (clockAt start) same (.io #[.bootstrap peer])
  let (_, o2) := b1.step (clockAt start) same (.io #[.bootstrap peer])
  (sentDatagrams o1.io, sentDatagrams o2.io)

def runNodeRepeated (initSeed : Nat) (peer : NodeInfo ByteArray) :
    Array (SocketAddr × ByteArray) × Array (SocketAddr × ByteArray) ×
      Array (SocketAddr × ByteArray) × Option Conference.Id × Option Conference.Id ×
      Array (SocketAddr × ByteArray) × Array (SocketAddr × ByteArray) ×
      Array (SocketAddr × ByteArray) :=
  let same := FakeCrypto.entropyOfNat 7
  let (n0, o0, _) := Node.start {} (clockAt start) (FakeCrypto.entropyOfNat initSeed)
  let (n1, o1) := n0.step (clockAt start) same (.io #[.bootstrap peer])
  let (n2, o2) := n1.step (clockAt start) same (.io #[.bootstrap peer])
  let (c1, n3, co1) := n2.callConference (clockAt start) same (.create .text)
  let (c2, n4, co2) := n3.callConference (clockAt start) same (.create .text)
  let (_, o3) := n4.step (clockAt start) same (.io #[.bootstrap peer])
  (sentDatagrams o0, sentDatagrams o1.io, sentDatagrams o2.io,
    c1.toOption, c2.toOption, sentDatagrams co1.io, sentDatagrams co2.io,
    sentDatagrams o3.io)

def emptyLower :
    {γ : Type} → Empty → Node.IoState ByteArray → StepCtx ByteArray Sec →
      γ × Node.IoState ByteArray × StepCtx ByteArray Sec :=
  fun op _ _ => Empty.elim op

/-- Stub layer that sets `earliest` to `nextEarly` on `handleTimer`. -/
def stubDeadlineLayer (nextEarly : Option Time) :
    Layer ByteArray Sec Interface.empty Interface.empty (Option Time) Unit where
  call op := Empty.elim op
  handleEvent ev := Empty.elim ev
  handleTimer := set nextEarly
  latest s := s.map (· + Duration.seconds 5)
  earliest s := s
  save _ _ := ()
  sizes _ := []

abbrev natInterface : Interface := ⟨fun _ => Empty, Nat⟩

/-- Stub layer that accepts only even numbers and records delivery order. -/
def evenFilterLayer : Layer ByteArray Sec natInterface natInterface (Array Nat) Unit where
  call op := Empty.elim op
  filter n := n % 2 == 0
  handleEvent n := do
    modify (·.push n)
    Handler.tell (n * 10)
  handleTimer := pure ()
  latest _ := none
  save _ _ := ()
  sizes _ := []

/-- Drive one standalone full node by its `latest` deadlines until `stopAt`. -/
def runIdleNode (n : FullNode) (now stopAt : Time) (seq wakes : Nat) :
    Nat → FullNode × Nat × Bool
  | 0 => (n, wakes, true)
  | fuel + 1 =>
    match n.latest with
    | none => (n, wakes, false)
    | some t =>
      if t > stopAt then (n, wakes, false)
      else
        let now := Time.max now t
        let (n', _) := n.step (clockAt now) (FakeCrypto.entropyOfNat seq) .wakeUp
        runIdleNode n' now stopAt (seq + 1) (wakes + 1) fuel

def totalPackets (counts : PacketCounts) : Nat :=
  counts.foldl (fun sum _ c => sum + c.packets) 0

def layerPackets? (xs : List (LayerId × PacketCounts)) (id : LayerId) : Option Nat :=
  (xs.find? (·.1 == id)).map fun (_, c) => totalPackets c

def clampChecks : List Check :=
  let past := start - Duration.seconds 500
  let t10 := start + Duration.seconds 10
  let t20 := start + Duration.seconds 20
  let (b0, _) := startBoot 91 { lan := true }
  -- Waking before `start` clamps to `start`, so the initial LAN broadcast fires.
  let (b1, bo1) := b0.step (clockAt past) (FakeCrypto.entropyOfNat 910) .wakeUp
  -- Advance `lastNow` via an I/O step, then wake with an earlier timestamp.
  let (b2, _) := b1.step (clockAt t10) (FakeCrypto.entropyOfNat 911)
    (.io #[.datagram client .empty])
  let (b3, bo3) := b2.step (clockAt (start + Duration.seconds 2)) (FakeCrypto.entropyOfNat 912) .wakeUp
  let (bStopBack, _) := b3.stop (clockAt past) (FakeCrypto.entropyOfNat 913)
  let (bStopFwd, _) := b3.stop (clockAt t20) (FakeCrypto.entropyOfNat 914)
  -- Same clamping on full Node across start, step, call, and stop.
  let (n0, _, _) := Node.start { lan := true } (clockAt start) (FakeCrypto.entropyOfNat 92)
  let (n1, no1) := n0.step (clockAt past) (FakeCrypto.entropyOfNat 920) .wakeUp
  let (_, n2, _) := n1.callMessaging (clockAt t10) (FakeCrypto.entropyOfNat 921)
    (.setName "alice".toUTF8)
  let (_, n3, _) := n2.callMessaging (clockAt past) (FakeCrypto.entropyOfNat 922) .name
  let (n4, no4) := n3.step (clockAt (start + Duration.seconds 1)) (FakeCrypto.entropyOfNat 923) .wakeUp
  let (nStopBack, _) := n4.stop (clockAt past) (FakeCrypto.entropyOfNat 924)
  let (nStopFwd, _) := n4.stop (clockAt t20) (FakeCrypto.entropyOfNat 925)
  [ equal "bootstrap clamps backwards time in start, step, and stop"
      (b0.lastNow, b1.lastNow, (broadcastPorts bo1.io).size, b1.latest.any (· > start),
        b2.lastNow, b3.lastNow, (broadcastPorts bo3.io).size, b3.latest.any (· > t10),
        bStopBack.lastNow, bStopFwd.lastNow)
      (start, start, 11, true, t10, t10, 11, true, t10, t20)
  , equal "node clamps backwards time in start, call, step, and stop"
      (n0.lastNow, n1.lastNow, (broadcastPorts no1.io).size, n1.latest.any (· > start),
        n2.lastNow, n3.lastNow, n4.lastNow, (broadcastPorts no4.io).size,
        n4.latest.any (· > t10), nStopBack.lastNow, nStopFwd.lastNow)
      (start, start, 11, true, t10, t10, t10, 11, true, t10, t20) ]

def traceChecks (peerInfo : NodeInfo ByteArray) : List Check :=
  let savedRelay : Node.Saved ByteArray :=
    { overlay := { relays := BoundedArray.truncate #[peerInfo] } }
  let init : Node.Trace.Start ByteArray Sec :=
    { options := { lan := true, relayServer := true }
      clock := clockAt start
      entropy := FakeCrypto.entropyOfNat 950
      identityKey := some identity
      saved := savedRelay }
  let (r0, sOut) := Node.Trace.start init
  let (r1, o1) := r0.step (clockAt start) (FakeCrypto.entropyOfNat 951)
    (.io #[.bootstrap peerInfo])
  let (r2, o2) := r1.step (clockAt start) (FakeCrypto.entropyOfNat 952) .wakeUp
  let (r3, _) := r2.step (clockAt (start + Duration.seconds 2)) (FakeCrypto.entropyOfNat 953)
    (.io #[.accepted ⟨true, 9⟩])
  let (r4, _) := r3.step (clockAt (start + Duration.seconds 10)) (FakeCrypto.entropyOfNat 954) .wakeUp
  let (r5, _) := r4.step (clockAt (start + Duration.seconds 10)) (FakeCrypto.entropyOfNat 955)
    (.clientTook 5)
  let unstopped := r5.trace
  let (r6, stopOut) := r5.stop (clockAt (start + Duration.seconds 12))
    (FakeCrypto.entropyOfNat 956)
  let tr := r6.trace
  let (repNode, repOuts) := tr.replay
  let badStart : Node.Trace ByteArray Sec := { tr with startOut := {} }
  let badStepOut : Node.Trace ByteArray Sec :=
    { tr with steps := tr.steps.modify 1 fun e => { e with output := {} } }
  let badStepSeed : Node.Trace ByteArray Sec :=
    { tr with steps := tr.steps.modify 0 fun e => { e with entropy := FakeCrypto.entropyOfNat 999 } }
  let badStop : Node.Trace ByteArray Sec :=
    { tr with stopped := tr.stopped.map fun s => { s with output := {} } }
  [ equal "trace records non-empty start, step, and stop outputs"
      (!sOut.io.isEmpty, !o1.io.isEmpty, !o2.io.isEmpty,
        (closedStreams stopOut.io).contains ⟨true, 9⟩, tr.steps.size)
      (true, true, true, true, 5)
  , equal "trace replay matches recorded outputs and node state"
      (repOuts == tr.expectedOutputs,
        repNode.identityPublic == r6.node.identityPublic,
        repNode.nodePublic == r6.node.nodePublic,
        repNode.latest == r6.node.latest,
        repNode.lastNow == r6.node.lastNow,
        tr.verify.isOk, unstopped.verify.isOk)
      (true, true, true, true, true, true, true)
  , equal "trace verify reports first mismatch"
      (errOf badStart.verify, errOf badStepOut.verify,
        errOf badStepSeed.verify, errOf badStop.verify)
      (some .start, some (.step 1), some (.step 0), some .stop) ]

def main : IO UInt32 :=
  let (b1Init, b1StartOut) := startBoot 1
  let (lanNode, lanStartOut) := startBoot 5 { lan := true }
  let (told, firstRaw) := broadcasts lanNode start 201
  let (_, soonRaw) := broadcasts told (start + Duration.seconds 5) 202
  let (_, secondRaw) := broadcasts told (start + Duration.seconds 10) 203
  let first := firstRaw.map (·.1)
  let soon := soonRaw.map (·.1)
  let second := secondRaw.map (·.1)
  let lanHello := lanPacket (bootNode 2).nodePublic
  let expectedLan := lanPacket lanNode.nodePublic
  -- Three-hop onion announce: first fetch a cookie, then echo it to store.
  let ring : Array Boot := #[bootNode 1, bootNode 2, bootNode 3, bootNode 4]
  let trip1 := sendAnnounce ring 1000 Tag32.zero 99
  let trip1Summary := trip1.map fun (_, _, sb, st) => (sb, st matches .absent _)
  let trip1Metrics := do
    let (ns, _, _, _) ← trip1
    let r1 ← ns[0]?
    let r4 ← ns[3]?
    let m1 := r1.metrics
    let m4 := r4.metrics
    return (
      pktCount m1.datagramsIn PacketType.onionSend0,
      pktCount m1.datagramsIn PacketType.onionRecv1,
      pktCount m1.datagramsOut PacketType.onionSend1,
      pktCount m1.datagramsOut PacketType.announceResponse,
      m1.eventCount .io .overlay,
      m1.eventCount .overlay .onionRouter,
      m1.callCount .onionRouter .overlay,
      m1.callCount .overlay .io,
      pktCount m4.datagramsIn PacketType.announceRequest,
      pktCount m4.datagramsOut PacketType.onionRecv3,
      m4.eventCount .overlay .onionRouter,
      m4.callCount .onionRouter .overlay,
      r4.announceCount)
  let trip2 := do
    let (ns, seq, _, st) ← trip1
    let pid ← match st with | .absent p => some p | _ => none
    let (ns', _, sb, st') ← sendAnnounce ns seq pid 100
    let r4 ← ns'[3]?
    return (sb, st' matches .announced _, r4.announceCount,
      sizeCount r4.sizes "onion_router.entries", overLimit r4.sizes)
  -- Bootstrap counts, relay-server stop, and DHT routingTableSize.
  let (pair1, pair2) := bootstrapPair
  let (noOnion, _) := startBoot 15 { onionRouter := false }
  let (_, plainStopOut) := b1Init.stop (clockAt start) (FakeCrypto.entropyOfNat 700)
  let (rs0, _) := startBoot 16 { relayServer := true }
  let stream : StreamId := ⟨true, 7⟩
  let (rs1, _) := rs0.step (clockAt start) (FakeCrypto.entropyOfNat 701) (.io #[.accepted stream])
  let (rs2, rsStopOut) := rs1.stop (clockAt start) (FakeCrypto.entropyOfNat 702)
  -- DHT ping packet wire kind and round trip.
  let (pingKey, _) := (FakeCrypto.entropyOfNat 70).sharedKey
  let (pingSender, _) := (FakeCrypto.entropyOfNat 71).secretKey (role := .node)
  let (pingNonce, pingSealed, _) :=
    pingKey.sealFresh (Overlay.PingRequest.mk ⟨1⟩) (FakeCrypto.entropyOfNat 9)
  let ping : Overlay.DhtPacket ByteArray :=
    .pingRequest ⟨pingSender.publicKey, pingNonce, pingSealed⟩
  let pingWire : ByteArray := Wire.encode ping
  -- Seeded determinism across clocks and optional layers.
  let seed42 := FakeCrypto.entropyOfNat 42
  let (nA, _, _) := Node.start
    { relayServer := false, onionRouter := true, conferences := true, groups := true }
    ⟨Time.ofSeconds 10, UnixTime.ofSeconds 1_700_000_000⟩ seed42
  let savedDisabled : Node.Saved ByteArray :=
    { conference := { unread := some "conf".toUTF8 }
      group := { unread := #["grp".toUTF8] } }
  let (nB, _, _) := Node.start
    { relayServer := true, onionRouter := false, conferences := false, groups := false }
    ⟨Time.ofSeconds 999_999, UnixTime.ofSeconds 1_800_000_000⟩ seed42
    (saved := savedDisabled)
  let (nC, _, _) := Node.start
    { relayServer := true, onionRouter := true, conferences := true, groups := false }
    ⟨Time.ofSeconds 500, UnixTime.ofSeconds 1_750_000_000⟩ seed42
  let (nD, _, _) := Node.start
    { relayServer := false, onionRouter := true, conferences := false, groups := true }
    ⟨Time.ofSeconds 1234, UnixTime.ofSeconds 1_710_000_000⟩ seed42
  let (nOther, _, _) := Node.start {} (clockAt start) (FakeCrypto.entropyOfNat 43)
  let idA := nodeIdentity nA
  let (selfKeysA, _, _) := nA.callMessaging (clockAt start) (FakeCrypto.entropyOfNat 998) .selfKeys
  -- Disabled conference and group stub returns.
  let callC {α : Type} (op : Conference.ClientOp ByteArray α) : α :=
    (nB.callConference (clockAt start) (FakeCrypto.entropyOfNat 800) op).1
  let callG {α : Type} (op : Group.Op ByteArray α) : α :=
    (nB.callGroup (clockAt start) (FakeCrypto.entropyOfNat 801) op).1
  let confId : Conference.Id := ⟨.text, Bytes.zero 32⟩
  let contactKey : PublicKey ByteArray .identity := identity.publicKey
  let groupId : Group.GroupId ByteArray := ⟨Fixed.zero 32⟩
  let memberKey : PublicKey ByteArray .member := PublicKey.zero .member
  let confErrors : List (Option Conference.ConferenceError) :=
    [ errOf (callC (.create .text))
    , errOf (callC (.invite confId contactKey))
    , errOf (callC (.join contactKey .empty))
    , errOf (callC (.leave confId true))
    , errOf (callC (.sendMessage confId false "hi".toUTF8))
    , errOf (callC (.sendUnreliable confId (ByteArray.mk #[200])))
    , errOf (callC (.setTitle confId "t".toUTF8)) ]
  let groupErrors : List (Option Group.GroupError) :=
    [ errOf (callG (.create .open_ "g".toUTF8 "n".toUTF8))
    , errOf (callG (.join groupId "n".toUTF8 .empty))
    , errOf (callG (.rejoin groupId "n".toUTF8 .empty))
    , errOf (callG (.accept contactKey ⟨groupId, memberKey⟩ "n".toUTF8 .empty))
    , errOf (callG (.invite groupId contactKey))
    , errOf (callG (.disconnect groupId))
    , errOf (callG (.leave groupId .empty))
    , errOf (callG (.sendMessage groupId false "hi".toUTF8))
    , errOf (callG (.sendPrivate groupId memberKey false "hi".toUTF8))
    , errOf (callG (.sendCustom groupId true (ByteArray.mk #[160])))
    , errOf (callG (.sendCustomPrivate groupId memberKey false (ByteArray.mk #[200])))
    , errOf (callG (.setNick groupId "n".toUTF8))
    , errOf (callG (.setStatus groupId .away))
    , errOf (callG (.setIgnored groupId memberKey true))
    , errOf (callG (.setTopic groupId "t".toUTF8))
    , errOf (callG (.setRole groupId memberKey .user))
    , errOf (callG (.kick groupId memberKey))
    , errOf (callG (.setPeerLimit groupId 10))
    , errOf (callG (.setPrivacy groupId .closed))
    , errOf (callG (.setPassword groupId .empty))
    , errOf (callG (.setVoice groupId .all))
    , errOf (callG (.setTopicLock groupId true)) ]
  let (setNameRes, nBNamed, _) :=
    nB.callMessaging (clockAt start) (FakeCrypto.entropyOfNat 802) (.setName "alice".toUTF8)
  let (gotName, nBAfter, _) :=
    nBNamed.callMessaging (clockAt start) (FakeCrypto.entropyOfNat 803) .name
  let (_, nBStubbed, _) :=
    nBAfter.callGroup (clockAt start) (FakeCrypto.entropyOfNat 804) .list
  -- Enabled conference receives setName fan-out only when Messaging accepts it.
  let (createdA, nAConf, _) :=
    nA.callConference (clockAt start) (FakeCrypto.entropyOfNat 805) (.create .text)
  let confCalls0 := nAConf.metrics.callCount .api .conference
  let (okNameA, nANamed, _) :=
    nAConf.callMessaging (clockAt start) (FakeCrypto.entropyOfNat 806) (.setName "alice".toUTF8)
  let confCalls1 := nANamed.metrics.callCount .api .conference
  let (badNameA, nARej, _) :=
    nANamed.callMessaging (clockAt start) (FakeCrypto.entropyOfNat 807)
      (.setName (ByteArray.mk (Array.replicate 129 65)))
  let confCalls2 := nARej.metrics.callCount .api .conference
  let selfConfName := createdA.toOption.bind fun cid =>
    let (peers, _, _) :=
      nARej.callConference (clockAt start) (FakeCrypto.entropyOfNat 808) (.peers cid)
    (peers.find? (·.isSelf)).map (·.name)
  let savedBack := nB.save startUnix
  let disabledSizePrefixes := nB.sizes.filter fun s =>
    s.name.startsWith "conference." || s.name.startsWith "group." || s.name.startsWith "onion_router."
  -- Repeated entropy seed produces distinct nonces and stays replayable.
  let peerInfo : NodeInfo ByteArray := ⟨addr 2, (bootNode 2).nodePublic⟩
  let bootRepA := runBootRepeated 77 peerInfo
  let bootRepB := runBootRepeated 77 peerInfo
  let nodeRepA := runNodeRepeated 78 peerInfo
  let nodeRepB := runNodeRepeated 78 peerInfo
  let (_, nr1, nr2, nc1, nc2, _, _, nr3) := nodeRepA
  -- Runtime deadline check in `Node.wakeAndDrain`.
  let stubCtx : StepCtx ByteArray Sec :=
    { clock := clockAt start, entropy := FakeCrypto.entropyOfNat 1, keys := .empty }
  let w0 : Node.IoState ByteArray := {}
  let (_, wStuck, ctxStuck, _) :=
    Node.wakeAndDrain .overlay (stubDeadlineLayer (some start)) emptyLower true false
      (some start) w0 stubCtx #[]
  let (_, _, ctxPast, _) :=
    Node.wakeAndDrain .overlay (stubDeadlineLayer (some (start - Duration.seconds 1)))
      emptyLower true false (some start) w0 stubCtx #[]
  let (_, wOk, ctxOk, _) :=
    Node.wakeAndDrain .overlay (stubDeadlineLayer (some (start + Duration.micros 1)))
      emptyLower true false (some start) w0 stubCtx #[]
  let (_, wClear, ctxClear, _) :=
    Node.wakeAndDrain .overlay (stubDeadlineLayer none) emptyLower true false
      (some start) w0 stubCtx #[]
  -- Event filtering, order, and counting in `Node.feedFrom`.
  let (fedSeen, wFed, _, fedEvs) :=
    Node.feedFrom .overlay .onionRouter evenFilterLayer emptyLower id
      #[1, 4, 3, 2, 5, 8] #[] w0 stubCtx #[99]
  let (skipSeen, wSkip, _, skipEvs) :=
    Node.feedFrom .overlay .session evenFilterLayer emptyLower id
      #[1, 3, 5] #[] w0 stubCtx #[]
  let (bPeerSkip, _) :=
    deliverOne b1Init start 850 client (ByteArray.mk #[PacketType.cookieRequest, 1, 2])
  -- One-hour clock jump emits one LAN interval and leaves no stuck deadlines.
  let jumpAt := start + Duration.hours 1
  let (bootJumped, bootJumpOut) :=
    told.step (clockAt jumpAt) (FakeCrypto.entropyOfNat 900) .wakeUp
  let bootJumpPorts := broadcastPorts bootJumpOut.io
  let (nLan0, _, _) := Node.start { lan := true } (clockAt start) (FakeCrypto.entropyOfNat 901)
  let (nLan1, _) :=
    nLan0.step (clockAt start) (FakeCrypto.entropyOfNat 902) (.io #[.bootstrap peerInfo])
  let (nLan2, _) := nLan1.step (clockAt start) (FakeCrypto.entropyOfNat 903) .wakeUp
  let (nodeJumped, nodeJumpOut) :=
    nLan2.step (clockAt jumpAt) (FakeCrypto.entropyOfNat 904) .wakeUp
  let nodeJumpPorts := broadcastPorts nodeJumpOut.io
  -- Standalone full node at rest wakes only for its own scheduled deadlines.
  let (idle0, _, _) := Node.start {} (clockAt start) (FakeCrypto.entropyOfNat 960)
  let (idleEnd, idleWakes, idleExhausted) :=
    runIdleNode idle0 start (start + Duration.seconds 60) 961 0 200
  let trip1OnionCounts := do
    let (ns, _, _, _) ← trip1
    let r1 ← ns[0]?
    let r4 ← ns[3]?
    return (layerPackets? r1.layerCounts .onionRouter, layerPackets? r4.layerCounts .onionRouter)
  run <|
    [ equal "bootstrap start emits no outputs" (b1StartOut.size, lanStartOut.size) (0, 0)
    , equal "LAN node schedules immediate wake" lanNode.latest (some start)
    , equal "LAN broadcast hits default port and ten more" first
        (#[33445] ++ (Array.range 10).map fun i => (33446 + i).toUInt16)
    , holds "LAN broadcast payloads match 0x21 plus key"
        (firstRaw.all fun (_, data) => data == expectedLan && data.size == 33)
    , equal "no LAN broadcast before ten seconds" soon #[]
    , equal "next LAN broadcast advances ports" (second.size, second.extract 0 2)
        (11, #[33445, 33456])
    , equal "disabled node broadcasts nothing" (broadcasts b1Init start 204).2.size 0
    , equal "LAN peer is asked for nodes" (discovered lanNode lanAddr) 1
    , equal "non-LAN peer is ignored" (discovered lanNode client) 0
    , equal "disabled node ignores LAN peer" (discovered b1Init lanAddr) 0
    , equal "Local peer discovery wire size and codec"
        (lanHello.size,
          (Overlay.localDiscoveryCodec (β := ByteArray)).encode (bootNode 2).nodePublic == lanHello,
          (Overlay.localDiscoveryCodec (β := ByteArray)).decode lanHello == some (bootNode 2).nodePublic)
        (33, true, true)
    , equal "announce over three nodes and back" trip1Summary (some (99, true))
    , equal "bootstrap metrics after onion round trip" trip1Metrics
        (some (1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2, 0))
    , equal "echoed cookie stores announce on node 4" trip2
        (some (100, true, 1, some 1, []))
    , equal "fresh bootstrap counts"
        (b1Init.routingTableSize, b1Init.announceCount, b1Init.clientCount, noOnion.announceCount)
        (0, 0, 0, 0)
    , equal "bootstrapped pair populates routing table"
        (pair1.routingTableSize, pair2.routingTableSize) (1, 1)
    , equal "bootstrap stop closes accepted relay streams"
        (plainStopOut.io.size, rs0.clientCount, rs1.clientCount,
          sizeCount rs1.sizes "relay_server.handshaking",
          rs1.metrics.eventCount .io .relayServer,
          closedStreams rsStopOut.io,
          sizeCount rs2.sizes "relay_server.handshaking",
          rs2.clientCount)
        (0, 0, 0, some 1, 1, #[stream], some 0, 0)
    , equal "bootstrap sizes stay within limits"
        (overLimit b1Init.sizes ++ overLimit pair1.sizes ++ overLimit pair2.sizes
          ++ overLimit rs1.sizes ++ overLimit rs2.sizes)
        []
    , equal "info returns version and message"
        (Node.Info.answer 0x01020304 "hello".toUTF8
          (ByteArray.mk (#[0xf0] ++ Array.replicate 77 0)))
        (some (ByteArray.mk #[0xf0, 1, 2, 3, 4] ++ "hello".toUTF8))
    , equal "info rejects wrong size"
        (Node.Info.answer 1 .empty (ByteArray.mk (#[0xf0] ++ Array.replicate 76 0))) none
    , equal "info rejects wrong kind"
        (Node.Info.answer 1 .empty (ByteArray.mk (Array.replicate 78 0))) none
    , equal "info caps message at 256 bytes"
        ((Node.Info.answer 1 (ByteArray.mk (Array.replicate 300 65))
          (ByteArray.mk (#[0xf0] ++ Array.replicate 77 0))).map (·.size))
        (some 261)
    , equal "garbage datagram ignored"
        (deliverOne b1Init start 200 client (ByteArray.mk #[0x55, 1, 2, 3])).2.size 0
    , equal "empty datagram ignored"
        (deliverOne b1Init start 200 client .empty).2.size 0
    , equal "DHT packet type" pingWire[0]? (some PacketType.pingRequest)
    , equal "DHT packet round trip"
        (Wire.decode pingWire : Option (Overlay.DhtPacket ByteArray)) (some ping)
    , equal "seeded keys match across options and clocks"
        (nodeIdentity nB == idA, nodeIdentity nC == idA, nodeIdentity nD == idA)
        (true, true, true)
    , equal "selfKeys matches public fields" selfKeysA (nA.identityPublic, nA.nodePublic)
    , holds "different seed gives different keys"
        (nOther.identityPublic != nA.identityPublic && nOther.nodePublic != nA.nodePublic)
    , equal "disabled conference ops return unknown" confErrors
        (List.replicate confErrors.length (some .unknown))
    , equal "disabled conference queries are empty"
        ((callC (.peers confId)).isEmpty,
          callC (.title confId),
          callC .list,
          (callC (.saveOne confId)).isNone)
        (true, none, #[], true)
    , equal "setName succeeds with conferences disabled"
        (setNameRes.isOk, gotName) (true, "alice".toUTF8)
    , equal "setName fans out to enabled conference on success only"
        (okNameA.isOk, errOf badNameA, confCalls1 - confCalls0, confCalls2 - confCalls1,
          selfConfName)
        (true, some .tooLong, 1, 0, some "alice".toUTF8)
    , equal "disabled group ops return unknownGroup" groupErrors
        (List.replicate groupErrors.length (some .unknownGroup))
    , equal "disabled group queries are empty"
        (callG .list,
          (callG (.info groupId)).isNone,
          (callG (.members groupId)).isEmpty,
          (callG (.saveOne groupId)).isNone)
        (#[], true, true, true)
    , equal "disabled stubs skip layer call counts"
        (nBStubbed.metrics.callCount .client .api,
          nBStubbed.metrics.callCount .api .conference,
          nBStubbed.metrics.callCount .api .group)
        (3, 0, 0)
    , equal "disabled layer saves are preserved"
        (savedBack.conference.unread, savedBack.group.unread)
        (some "conf".toUTF8, #["grp".toUTF8])
    , equal "node sizes stay within limits and omit disabled layers"
        (overLimit nA.sizes ++ overLimit nB.sizes, disabledSizePrefixes) ([], [])
    , equal "bootstrap repeated seed yields distinct datagrams and nonces"
        (!bootRepA.1.isEmpty, !bootRepA.2.isEmpty, bootRepA.1 != bootRepA.2,
          (firstNodesNonce? bootRepA.1).isSome,
          firstNodesNonce? bootRepA.1 != firstNodesNonce? bootRepA.2,
          bootRepA == bootRepB)
        (true, true, true, true, true, true)
    , equal "node repeated seed yields distinct outputs and replays identically"
        (!nr1.isEmpty, !nr2.isEmpty, !nr3.isEmpty,
          nr1 != nr2 && nr2 != nr3 && nr1 != nr3,
          (firstNodesNonce? nr1).isSome && firstNodesNonce? nr1 != firstNodesNonce? nr2,
          nc1.isSome && nc2.isSome && nc1 != nc2,
          nodeRepA == nodeRepB)
        (true, true, true, true, true, true, true)
    , equal "wakeAndDrain warns when early stays due"
        (ctxStuck.logs.map fun l => (l.level, l.layer),
          ctxPast.logs.map fun l => (l.level, l.layer),
          wStuck.metrics.wakeupCount .overlay)
        (#[(LogLevel.warn, some LayerId.overlay)],
          #[(LogLevel.warn, some LayerId.overlay)], 1)
    , equal "wakeAndDrain stays silent when early advances or clears"
        (ctxOk.logs, ctxClear.logs,
          wOk.metrics.wakeupCount .overlay, wClear.metrics.wakeupCount .overlay)
        (#[], #[], 1, 1)
    , equal "feedFrom applies the layer filter, preserves order, and counts accepted"
        (fedSeen, fedEvs, wFed.metrics.eventCount .overlay .onionRouter,
          skipSeen, skipEvs, wSkip.metrics.eventCount .overlay .session,
          wSkip.metrics.events.toList.isEmpty)
        (#[4, 2, 8], #[99, 40, 20, 80], 3, #[], #[], 0, true)
    , equal "bootstrap skips non-onionRouter datagram in metrics"
        (bPeerSkip.metrics.eventCount .io .overlay,
          bPeerSkip.metrics.eventCount .overlay .onionRouter)
        (1, 0)
    , equal "bootstrap clock jump runs one LAN interval without warnings"
        (bootJumpPorts.size, bootJumpPorts.extract 0 2,
          bootJumped.latest.any (· > jumpAt), warnOrError bootJumpOut.logs)
        (11, #[33445, 33456], true, #[])
    , equal "node clock jump runs one LAN interval without warnings"
        (nodeJumpPorts.size, nodeJumpPorts.extract 0 2,
          nodeJumped.latest.any (· > jumpAt), warnOrError nodeJumpOut.logs)
        (11, #[33445, 33456], true, #[])
    , equal "bootstrap and node layerCounts list active layers"
        (b1Init.layerCounts.map (·.1),
          noOnion.layerCounts.map (·.1),
          rs0.layerCounts.map (·.1),
          nA.layerCounts.map (·.1),
          nB.layerCounts.map (·.1))
        ([.overlay, .onionRouter],
          [.overlay],
          [.overlay, .relayServer, .onionRouter],
          [.overlay, .onionRouter, .rendezvous, .session],
          [.overlay, .relayServer, .rendezvous, .session])
    , equal "bootstrap onionRouter layerCounts record forwarded packets"
        (trip1OnionCounts.map fun (c1, c4) => (c1.any (· > 0), c4.any (· > 0)))
        (some (true, true))
    , holds s!"standalone idle full node wakes rarely over 60 s (got {idleWakes})"
        (!idleExhausted && idleWakes ≤ 10 && (overLimit idleEnd.sizes).isEmpty) ]
    ++ clampChecks ++ traceChecks peerInfo
