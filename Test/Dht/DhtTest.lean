import Test.Check
import Test.FakeCrypto
import Tox.Overlay.Layer

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Tox.Overlay Test
open scoped Test.FakeCrypto

abbrev Sec := FakeCrypto.Secret

def collectIo {γ : Type} (op : Io.Op ByteArray γ) (outs : Array (Io.Out ByteArray))
    (ctx : StepCtx ByteArray Sec) : γ × Array (Io.Out ByteArray) × StepCtx ByteArray Sec :=
  match op with
  | .send to data => ((), outs.push (.send to data), ctx)
  | .broadcast port data => ((), outs.push (.broadcast port data), ctx)
  | .connect stream addr => ((), outs.push (.connect stream addr), ctx)
  | .write stream data => ((), outs.push (.write stream data), ctx)
  | .close stream => ((), outs.push (.close stream), ctx)

def mkCtx (now : Time) (seed : Nat) (keys : KeyRing ByteArray Sec) : StepCtx ByteArray Sec :=
  { clock := ⟨now, .ofSeconds 1700000000⟩, entropy := FakeCrypto.entropyOfNat seed, keys }

def mkKey (first last : UInt8) : SecretKey Sec .node :=
  let arr := Array.ofFn (n := 32) fun i =>
    if i.val == 0 then first else if i.val == 31 then last else 0
  ⟨⟨⟨⟨arr⟩, by simp [WireBytes.size, ByteArray.size, arr]⟩⟩⟩

def addr (a b c d : UInt8) (port : UInt16 := 33445) : SocketAddr :=
  ⟨.v4 ((Bytes.ofByteArray? (.mk #[a, b, c, d])).getD default), port⟩

def addr6 (last : UInt8) (port : UInt16 := 33445) : SocketAddr :=
  let arr := Array.ofFn (n := 16) fun i =>
    if i.val == 0 then 0x20 else if i.val == 1 then 0x01 else if i.val == 15 then last else 0
  ⟨.v6 ⟨⟨arr⟩, by simp [ByteArray.size, arr]⟩, port⟩

/-- A private IPv6 address. -/
def private6 (last : UInt8) : SocketAddr :=
  ⟨.v6 ((Bytes.ofByteArray? (.mk (#[0xfd] ++ Array.replicate 14 0 ++ #[last]))).getD default), 33445⟩

def mapped4 (a b c d : UInt8) (port : UInt16 := 33445) : SocketAddr :=
  let arr : Array UInt8 := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, a, b, c, d]
  ⟨.v6 ((Bytes.ofByteArray? (.mk arr)).getD default), port⟩

def host (i : Nat) : SocketAddr :=
  addr 5 6 (i / 256).toUInt8 (i % 256).toUInt8

def natIp (i : Nat) : Ip :=
  (addr 9 9 (i / 256).toUInt8 (i % 256).toUInt8).ip

def mkDht (sec : SecretKey Sec .node) (cfg : Dht.Config := {}) (now : Time := .ofSeconds 1)
    (seed : Nat := 1) (udp : Bool := true) (ipv6 : Bool := true) :
    Dht ByteArray × KeyRing ByteArray Sec :=
  let (h, pub, kr) := (KeyRing.empty (β := ByteArray) (σ := Sec)).insertBox .node sec
  let (d, _, _, ctx, _) := Handler.run collectIo (Dht.init cfg h pub udp ipv6) () #[] (mkCtx now seed kr)
  (d, ctx.keys)

/-- Fire all timers of the overlay layer. -/
def wake : Handler ByteArray Sec (Io.interface ByteArray) (Overlay.Event ByteArray)
    (Overlay.State ByteArray Sec) Unit :=
  (Overlay.layer ByteArray Sec).handleTimer

def runDht (d : Dht ByteArray) (kr : KeyRing ByteArray Sec) (now : Time) (seed : Nat)
    (act : Dht.M ByteArray Sec α) :
    α × Dht ByteArray × Array (Dht.Event ByteArray) × Array (Io.Out ByteArray) × KeyRing ByteArray Sec :=
  let (a, rs, outs, ctx, _) := Handler.run collectIo act { dht := d } #[] (mkCtx now seed kr)
  (a, rs.dht, rs.events, outs, ctx.keys)

def sentPackets (outs : Array (Io.Out ByteArray)) : Array (SocketAddr × DhtPacket ByteArray) :=
  outs.filterMap fun
    | .send to raw => (Wire.decode (α := DhtPacket ByteArray) raw).map (to, ·)
    | _ => none

/-- NAT filtering mode for incoming packets. -/
inductive NatKind where
  | cone
  | symmetric
  deriving DecidableEq

structure Mapping where
  node : Nat
  port : UInt16
  dests : Array SocketAddr

structure NetNode where
  addr : SocketAddr
  secret : SecretKey Sec .node
  keys : KeyRing ByteArray Sec
  dht : Dht ByteArray

/-- In-memory event-driven network of DHT nodes. -/
structure Network where
  nodes : Array NetNode := #[]
  nats : Array (Nat × NatKind) := #[]
  mappings : Array Mapping := #[]
  queue : Array (SocketAddr × SocketAddr × DhtPacket ByteArray) := #[]
  now : Time := .ofSeconds 1000
  dead : List Nat := []
  steps : Nat := 1
  sent : Nat := 0
  requests : Array (Nat × UInt8) := #[]
  /-- Cut off these nodes from all others. -/
  island : List Nat := []
  violations : Array String := #[]
  /-- The first port of each NAT. -/
  firstPort : Nat := 10000

namespace Network

def leave (n : Network) (i : Nat) (to : SocketAddr) : Network × SocketAddr :=
  match n.nats.find? (·.1 == i) with
  | none => (n, (n.nodes[i]?.map (·.addr)).getD (host i))
  | some (_, kind) =>
    let mine := n.mappings.filter (·.node == i)
    let found := if kind == .cone then mine[0]? else mine.find? (·.dests == #[to])
    match found with
    | some m =>
      let mappings := n.mappings.map fun x =>
        if x.node == i && x.port == m.port && !x.dests.contains to then
          { x with dests := x.dests.push to }
        else x
      ({ n with mappings }, ⟨natIp i, m.port⟩)
    | none =>
      let port := (n.firstPort + mine.size).toUInt16
      ({ n with mappings := n.mappings.push ⟨i, port, #[to]⟩ }, ⟨natIp i, port⟩)

/-- Move node `i` to another network. It gets new ports on its NAT. -/
def move (n : Network) (i : Nat) : Network :=
  { n with mappings := n.mappings.filter (·.node != i), firstPort := n.firstPort + 1000 }

def arrive (n : Network) (to source : SocketAddr) : Option Nat :=
  match n.nats.find? fun (i, _) => natIp i == to.ip with
  | some (i, _) =>
    if n.mappings.any fun m => m.node == i && m.port == to.port && m.dests.contains source then
      some i
    else none
  | none =>
    let onIsland (addr : SocketAddr) := (n.nodes.findIdx? (·.addr == addr)).any n.island.contains
    if onIsland to != onIsland source then none else n.nodes.findIdx? (·.addr == to)

def step (n : Network) (i : Nat) (act : Dht.M ByteArray Sec (Array String)) : Network :=
  match if n.dead.contains i then none else n.nodes[i]? with
  | none => n
  | some nn =>
    let (bad, dht, evs, outs, kr) := runDht nn.dht nn.keys n.now n.steps act
    let pkts := sentPackets outs
    let n := pkts.foldl (init := n) fun n (to, pkt) =>
      let (n, seen) := n.leave i to
      { n with queue := n.queue.push (to, seen, pkt) }
    let reqs := evs.filterMap fun
      | .request _ _ body => some (i, body.id)
      | _ => none
    { n with
      nodes := n.nodes.setIfInBounds i { nn with dht, keys := kr }
      steps := n.steps + 1
      sent := n.sent + pkts.size
      requests := n.requests ++ reqs
      violations := n.violations ++ bad }

def step_ (n : Network) (i : Nat) (act : Dht.M ByteArray Sec Unit) : Network :=
  n.step i (act *> pure #[])

def wakeNode (n : Network) (i : Nat) : Network :=
  n.step i do
    Dht.handleTimer
    let now ← Handler.now
    return if (← get).dht.earliest.any (· ≤ now) then #[s!"early<=now@{i}"] else #[]

def add (n : Network) (config : Dht.Config := {}) (nat : Option NatKind := none) : Network :=
  let (sec, _) := (FakeCrypto.entropyOfNat (10000 + n.steps)).secretKey (role := .node)
  let (dht, kr) := mkDht sec config n.now n.steps
  let idx := n.nodes.size
  { n with
    nodes := n.nodes.push ⟨host idx, sec, kr, dht⟩
    nats := match nat with | some k => n.nats.push (idx, k) | none => n.nats
    steps := n.steps + 1 }

def deliver (n : Network) : Nat → Network
  | 0 => n
  | fuel + 1 =>
    if n.queue.isEmpty then n
    else
      let queue := n.queue
      let n := queue.foldl (init := { n with queue := #[] }) fun n (to, source, pkt) =>
        match n.arrive to source with
        | some i => n.step_ i (Dht.handlePacket source pkt)
        | none => n
      n.deliver fuel

def nextWake (n : Network) : Option Time :=
  (List.range n.nodes.size).foldl (init := none) fun acc i =>
    if n.dead.contains i then acc
    else Time.earliest acc ((n.nodes[i]?).bind (·.dht.latest))

/-- Advance event-driven to `n.now + ms`, waking only nodes with eligible deadlines. -/
def run (n : Network) (ms : Nat) : Network :=
  let target := n.now + Duration.millis ms
  go 20000 target (n.deliver 100)
where
  go : Nat → Time → Network → Network
    | 0, target, n => { n with now := target, violations := n.violations.push "fuel" }
    | fuel + 1, target, n =>
      match n.nextWake with
      | none => { n with now := target }
      | some t =>
        if target < t then { n with now := target }
        else
          let now := Time.max n.now t
          let n := { n with now }
          let n := (List.range n.nodes.size).foldl (init := n) fun n i =>
            if !n.dead.contains i && (n.nodes[i]?).any (fun nn => nn.dht.earliest.any (· ≤ now)) then
              n.wakeNode i
            else n
          go fuel target (n.deliver 100)

def dht? (n : Network) (i : Nat) : Option (Dht ByteArray) :=
  n.nodes[i]?.map (·.dht)

def key (n : Network) (i : Nat) : PublicKey ByteArray .node :=
  (n.dht? i).map (·.key) |>.getD (PublicKey.zero .node)

def info (n : Network) (i : Nat) : NodeInfo ByteArray :=
  ⟨host i, n.key i⟩

def known (n : Network) (i : Nat) : Nat :=
  (n.dht? i).map (·.routingTable.size) |>.getD 0

def knows (n : Network) (i j : Nat) : Bool :=
  (n.dht? i).any (·.routingTable.find? (n.key j) |>.isSome)

def remove (n : Network) (i : Nat) : Network :=
  { n with dead := i :: n.dead }

def silence (n : Network) (i j : Nat) : Option Nat := do
  let node ← (← n.dht? i).routingTable.find? (n.key j)
  (node.addressEntries.map fun a => (n.now.since a.heard).toSeconds).min?

def reaches (n : Network) (i j : Nat) : Bool :=
  ((n.dht? i).bind (·.find? n.now (n.key j))).isSome

def indicesValid (n : Network) : Bool :=
  n.nodes.all fun nn => nn.dht.tableTimers.indexValid && nn.dht.searches.indexValid

end Network

def network (size : Nat) : Network :=
  (List.range size).foldl (fun n _ => n.add) {}

def bootstrapped (size : Nat) : Network :=
  let n := network size
  (List.range size).foldl (init := n) fun n i =>
    if i == 0 then n else n.step_ i (Dht.bootstrap (n.info 0))

/-- A network with private IPv6 addresses, such as a VPN. -/
def privateNetwork (size : Nat) : Network :=
  let n := network size
  let n := { n with nodes := n.nodes.mapIdx fun i node => { node with addr := private6 i.toUInt8 } }
  (List.range size).foldl (init := n) fun n i =>
    if i == 0 then n else n.step_ i (Dht.bootstrap ⟨private6 0, n.key 0⟩)

/-- Two contacts behind home routers in a network with 12 other nodes. -/
def behindNats (config : Dht.Config) (first : NatKind := .symmetric) (second : NatKind := .cone) :
    Network :=
  let n := ((network 12).add config (some first)).add config (some second)
  let n := (List.range 14).foldl (init := n) fun n i =>
    if i == 0 then n else n.step_ i (Dht.bootstrap (n.info 0))
  let n := n.run 30000
  let n := n.step_ 12 (modify fun rs => { rs with dht := rs.dht.addSearch n.now (n.key 13) })
  let n := n.step_ 13 (modify fun rs => { rs with dht := rs.dht.addSearch n.now (n.key 12) })
  n.run 60000

def bugFixChecks : List Check :=
  let t0 := Time.ofSeconds 100
  let selfSec := mkKey 0x80 0x00
  let selfPub : PublicKey ByteArray .node := selfSec.publicKey
  let (d0, kr0) := mkDht selfSec {} t0 42
  -- 1. closeNodes is nearest-first.
  let kFar : PublicKey ByteArray .node := (mkKey 0x00 1).publicKey
  let kMid : PublicKey ByteArray .node := (mkKey 0xc0 1).publicKey
  let kNear : PublicKey ByteArray .node := (mkKey 0x80 1).publicKey
  let dClose := ((d0.addToLists t0 (addr 1 1 1 1) kFar).addToLists t0 (addr 1 1 1 2) kMid).addToLists
    t0 (addr 1 1 1 3) kNear
  let gotClose := (dClose.closeNodes t0 2).map (·.key)
  -- 2. pickCloserIndex biases towards the closer half (index < 4 of 8).
  let (nearHits, farHits) := (List.range 8).foldl (init := (0, 0)) fun acc f =>
    (List.range 8).foldl (init := acc) fun (nh, fh) s =>
      if Dht.pickCloserIndex 8 f s < 4 then (nh + 1, fh) else (nh, fh + 1)
  -- 3. bootstrapTimes spacing (50 ms, then 20 s after 5th).
  let (_, dB1, _, _, krB1) := runDht dClose kr0 t0 1 Dht.handleTimer
  let tB2 := t0 + Duration.millis 50
  let (_, dB2, _, _, krB2) := runDht dB1 krB1 tB2 2 Dht.handleTimer
  let (_, dB3, _, _, krB3) := runDht dB2 krB2 (t0 + Duration.millis 100) 3 Dht.handleTimer
  let (_, dB4, _, _, krB4) := runDht dB3 krB3 (t0 + Duration.millis 150) 4 Dht.handleTimer
  let (_, dB5, _, _, _) := runDht dB4 krB4 (t0 + Duration.millis 200) 5 Dht.handleTimer
  -- 4. A large clock jump makes all nodes bad. Asking them keeps earliest > now.
  let tJump := t0 + Duration.seconds 500
  let (_, dRev, _, outsRev, _) := runDht dB1 krB1 tJump 6 Dht.handleTimer
  -- 5. tickLoaded stops when udp = false, and backs off 1s -> 2s -> 4s.
  let loadedArr := (Array.range 16).map fun i =>
    (⟨addr 2 2 2 (i + 1).toUInt8, (mkKey 0x10 (i + 1).toUInt8).publicKey⟩ : NodeInfo ByteArray)
  let loadedCap := BoundedArray.truncate (cap := maxSavedNodes) loadedArr
  let (dNoUdp, _) := mkDht selfSec {} t0 7 (udp := false)
  let dNoUdp := dNoUdp.addLoaded t0 loadedCap
  let dLoad0 := d0.addLoaded t0 loadedCap
  let (_, dLoad1, _, outsL1, krL1) := runDht dLoad0 kr0 t0 8 Dht.handleTimer
  let (_, dLoad2, _, outsL2, krL2) := runDht dLoad1 krL1 (t0 + Duration.seconds 1) 9 Dht.handleTimer
  let (_, dLoad3, _, _, krL3) := runDht dLoad2 krL2 (t0 + Duration.seconds 3) 10 Dht.handleTimer
  let (_, dLoad4, _, _, _) := runDht dLoad3 krL3 (t0 + Duration.seconds 5) 11 Dht.handleTimer
  let dLoadDone := dLoad1.addToLists (t0 + Duration.millis 100) (addr 3 3 3 3) kNear
  -- Nobody answers. Get the time before each round and the nodes in it.
  let askFrom (d : Dht ByteArray) (count : Nat) : Dht ByteArray × List (Nat × List Nat) :=
    let (d, _, _, asked) := (List.range count).foldl (init := (d, kr0, t0, [])) fun (d, kr, t, asked) k =>
      let due := d.loadedAt.getD t
      let (_, d, _, outs, kr) := runDht d kr due (700 + k) Dht.handleTimer
      let targets := (sentPackets outs).toList.map fun (to, _) =>
        (loadedArr.findIdx? (·.addr == to)).getD 99
      (d, kr, due, asked ++ [((due.since t).toSeconds, targets)])
    (d, asked)
  let waits (d : Dht ByteArray) (count : Nat) : List Nat := (askFrom d count).2.map (·.1)
  let named := d0.addLoaded t0 (.truncate (loadedArr.extract 0 8))
  let onRelay := (askFrom (named.setRelayed t0 true) 8).1
  let lastAsked := t0 + Duration.seconds (0 + 2 + 4 + 8 + 16 + 32 + 60 + 60)
  -- 6. 0x20 forward without DH (all-zero sender key, cacheSize unchanged) and size bounds.
  let zeroKey := PublicKey.zero (β := ByteArray) .node
  let dummyNonce : Nonce ByteArray := ⟨Fixed.zero 24⟩
  let mkFwd (total : Nat) (sender : PublicKey ByteArray .node) : DhtPacket ByteArray :=
    .request ⟨kNear, sender, dummyNonce, ⟨⟨Array.replicate (total - requestHeaderSize) 7⟩⟩⟩
  let (_, _, _, outsFwdZero, krAfterFwd) :=
    runDht dClose kr0 t0 12 (Dht.handlePacket (addr 8 8 8 8) (mkFwd 1040 zeroKey))
  let (_, _, _, outsFwd105, _) :=
    runDht dClose kr0 t0 13 (Dht.handlePacket (addr 8 8 8 8) (mkFwd 105 zeroKey))
  let (_, _, _, outsFwd106, _) :=
    runDht dClose kr0 t0 14 (Dht.handlePacket (addr 8 8 8 8) (mkFwd 106 zeroKey))
  let (_, _, _, outsFwd1041, _) :=
    runDht dClose kr0 t0 15 (Dht.handlePacket (addr 8 8 8 8) (mkFwd 1041 zeroKey))
  let peerSec := mkKey 0x80 0x05
  let peerPub : PublicKey ByteArray .node := peerSec.publicKey
  let localReqChecks := match peerSec.shared selfPub with
    | none => [holds "shared key for local req" false]
    | some sh =>
      let ent := FakeCrypto.entropyOfNat 99
      let (nOk, bOk, ent) := sh.sealFresh (⟨156, ⟨Array.replicate 918 1⟩⟩ : RequestBody ByteArray) ent
      let (nBig, bBig, ent) := sh.sealFresh (⟨156, ⟨Array.replicate 919 1⟩⟩ : RequestBody ByteArray) ent
      let (nEmp, bEmp, _) := sh.sealFresh (⟨156, .empty⟩ : RequestBody ByteArray) ent
      let (_, _, evOk, _, _) := runDht d0 kr0 t0 16
        (Dht.handlePacket (addr 4 4 4 4) (.request ⟨selfPub, peerPub, nOk, bOk⟩))
      let (_, _, evBig, _, _) := runDht d0 kr0 t0 17
        (Dht.handlePacket (addr 4 4 4 4) (.request ⟨selfPub, peerPub, nBig, bBig⟩))
      let (_, _, evEmp, _, _) := runDht d0 kr0 t0 18
        (Dht.handlePacket (addr 4 4 4 4) (.request ⟨selfPub, peerPub, nEmp, bEmp⟩))
      -- 7. 0x01 wrong-source rejection does not consume Pending.
      let addrA := addr 4 4 4 1
      let addrB := addr 4 4 4 2
      let (pid, pings) := d0.pings.add t0 12345 ⟨addrA, peerPub⟩
      let dPing := { d0 with pings }
      let (nPong, bPong, _) := sh.sealFresh (PingResponse.mk pid) (FakeCrypto.entropyOfNat 100)
      let pong := DhtPacket.pingResponse ⟨peerPub, nPong, bPong⟩
      let (_, dWrong, _, _, krW) := runDht dPing kr0 t0 19 (Dht.handlePacket addrB pong)
      let (_, dRight, _, _, _) := runDht dWrong krW t0 20 (Dht.handlePacket addrA pong)
      -- 8. offer skips selfPub while returned still records selfAddr.
      let (nid, nodeRequests) := d0.nodeRequests.add t0 54321 ⟨addrA, peerPub⟩
      let dNr := { d0 with nodeRequests }
      let selfInfo : NodeInfo ByteArray := ⟨addr6 9, selfPub⟩
      let (nResp, bResp, _) := sh.sealFresh
        (NodesResponse.mk (BoundedArray.truncate #[selfInfo]) nid) (FakeCrypto.entropyOfNat 101)
      let (_, dAfterNr, _, _, _) := runDht dNr kr0 t0 21
        (Dht.handlePacket addrA (.nodesResponse ⟨peerPub, nResp, bResp⟩))
      let selfQueued := dAfterNr.tableBootstrap.any (·.key == selfPub)
        || dAfterNr.searches.foldl (fun acc _ s => acc || s.toBootstrap.any (·.key == selfPub)) false
      -- 9. addStranger with full close bucket checks searches too.
      let (dSmall, krSmall) := mkDht selfSec { bucketSize := 1 } t0 22
      let kSameBucket1 : PublicKey ByteArray .node := (mkKey 0x40 1).publicKey
      let sSameBucket2 := mkKey 0x40 2
      let sSameBucket3 := mkKey 0x40 3
      let dSmall := dSmall.addToLists t0 (addr 6 6 6 1) kSameBucket1
      let dSmall := dSmall.addSearch t0 sSameBucket2.publicKey
      let mkPingFrom (sec : SecretKey Sec .node) :=
        match sec.shared selfPub with
        | none => none
        | some s =>
          let (nn, bb, _) := s.sealFresh (PingRequest.mk ⟨77⟩) (FakeCrypto.entropyOfNat 102)
          some (DhtPacket.pingRequest ⟨sec.publicKey, nn, bb⟩)
      let pingedSearched := match mkPingFrom sSameBucket2 with
        | none => false
        | some pkt =>
          let (_, _, _, outs, _) := runDht dSmall krSmall t0 23 (Dht.handlePacket (addr 6 6 6 2) pkt)
          (sentPackets outs).any fun (to, p) => to == addr 6 6 6 2 && p matches .pingRequest _
      let queuedStranger := match mkPingFrom sSameBucket3 with
        | none => false
        | some pkt =>
          let (_, dS, _, _, krS) := runDht dSmall krSmall t0 24 (Dht.handlePacket (addr 6 6 6 3) pkt)
          let queued := dS.strangers.any (·.key == sSameBucket3.publicKey)
          let (_, _, _, outs, _) := runDht dS krS t0 25 Dht.handleTimer
          queued && (sentPackets outs).any fun (to, p) => to == addr 6 6 6 3 && p matches .pingRequest _
      [ equal "0x20 local 1024 delivered" evOk.size 1
      , equal "0x20 local 1025 dropped" evBig.size 0
      , equal "0x20 local empty data dropped" evEmp.size 0
      , holds "0x01 wrong source rejected" (!(dWrong.routingTable.find? peerPub).isSome)
      , holds "0x01 wrong source keeps pending slot" (dWrong.pings.peek? t0 pid |>.isSome)
      , holds "0x01 right source accepted afterwards" ((dRight.routingTable.find? peerPub).isSome)
      , holds "offer skips self key" (!selfQueued)
      , equal "cross-family selfAddr recorded" (dAfterNr.selfAddr t0) (some (addr6 9))
      , equal "selfAddr ignores stale report on live reporter"
          ((dAfterNr.addToLists (t0 + Duration.seconds 100) addrA peerPub).selfAddr
            (t0 + Duration.seconds 122)) none
      , equal "selfAddr respects ipv6=false" ({ dAfterNr with ipv6 := false }.selfAddr t0) none
      , holds "addStranger pings searched peer when bucket full" pingedSearched
      , holds "addStranger queues search candidate when bucket full" queuedStranger ]
  -- 10. isConnectedBeyondLan checks both v4 and v6 even when LAN v4 is newer.
  let dDual := (d0.addToLists t0 (addr 192 168 1 5) kNear).addToLists t0 (addr6 5) kNear
  let dDual := dDual.addToLists (t0 + Duration.seconds 1) (addr 192 168 1 5) kNear
  let bestIsLan := (dDual.routingTable.find? kNear).bind (·.best? dDual.config.timing (t0 + Duration.seconds 1))
    |>.any (·.addr.ip.isLan)
  let wanClosest := (dDual.closest (t0 + Duration.seconds 1) kNear.bytes false).items.map (·.addr)
  -- 11. Key change at known address removes old entry and moves to new bucket.
  let dSwap := (d0.addToLists t0 (addr 7 7 7 7) kFar).addToLists (t0 + Duration.seconds 1) (addr 7 7 7 7) kNear
  -- 12. removeSearch preserves random search keys.
  let randKey? := d0.randomSearches.get? 0
  let randKept := match randKey? with
    | none => false
    | some rk => ((d0.addSearch t0 rk).removeSearch t0 rk).searches.contains rk
  [ equal "closeNodes nearest first" gotClose #[kNear, kMid]
  , holds "pickCloserIndex biases closer" (nearHits > farHits)
  , equal "bootstrap 1 spaced by 50ms" dB1.tableRandomAt (some (Interval.at tB2))
  , equal "bootstrap 5 switches to 20s window" dB5.tableRandomAt
      (some (Interval.within
        (t0 + Duration.millis 200 + Duration.seconds 18)
        (t0 + Duration.millis 200 + Duration.seconds 20)))
  , holds "18 dht earliest strictly before latest"
      (match dB5.earliest, dB5.latest with | some e, some w => e < w | _, _ => false)
  , equal "18 dht close ping has 5s slack"
      ((dB1.tableTimers.get? kNear).bind (·.pingAt))
      (some (Interval.within (t0 + Duration.seconds 55) (t0 + Duration.seconds 60)))
  , equal "we ask all nodes at once after a clock jump" (sentPackets outsRev).size 3
  , holds "a clock jump leaves early strictly after now" (dRev.earliest.all (tJump < ·))
  , equal "loaded stops when udp disabled" dNoUdp.latest none
  , equal "loaded preserved in save when udp disabled" dNoUdp.nodesToSave.size 16
  , equal "loaded batch 1 size" (sentPackets outsL1).size 8
  , equal "loaded first pass 1s interval" dLoad1.loadedAt (some (t0 + Duration.seconds 1))
  , equal "loaded batch 2 size" (sentPackets outsL2).size 8
  , equal "loaded pass 2 backs off to 2s" dLoad2.loadedAt (some (t0 + Duration.seconds 3))
  , equal "loaded pass 3 backs off to 4s" dLoad4.loadedAt (some (t0 + Duration.seconds 9))
  , equal "we keep a few loaded nodes when beyondLan" dLoadDone.loaded.size maxAnchors
  , equal "half of each round goes to the first nodes" ((askFrom dLoad0 3).2.map (·.2))
      [ [0, 1, 2, 3, 8, 9, 10, 11], [4, 5, 6, 7, 12, 13, 14, 15], [0, 1, 2, 3, 8, 9, 10, 11] ]
  , equal "rounds are at most 8 s apart while we are offline" (waits named 7) [0, 2, 4, 8, 8, 8, 8]
  , equal "but a minute while a relay works" (waits (named.setRelayed t0 true) 9)
      [0, 2, 4, 8, 16, 32, 60, 60, 60]
  , equal "we don't wait for the rest of the minute when the relay is gone"
      ((onRelay.setRelayed lastAsked false).loadedAt.map (·.since lastAsked)) (some offlineDelay)
  , equal "0x20 forwarded with zero sender key (no DH)" (sentPackets outsFwdZero).size 1
  , equal "0x20 forward does not populate key cache" krAfterFwd.cacheSize kr0.cacheSize
  , equal "0x20 forward 105 dropped" (sentPackets outsFwd105).size 0
  , equal "0x20 forward 106 forwarded" (sentPackets outsFwd106).size 1
  , equal "0x20 forward 1041 dropped" (sentPackets outsFwd1041).size 0
  , holds "dual-stack best is LAN v4" bestIsLan
  , holds "isConnectedBeyondLan checks both families"
      (dDual.isConnectedBeyondLan (t0 + Duration.seconds 1))
  , equal "closest hides LAN v4 and returns WAN v6" wanClosest #[addr6 5]
  , holds "key change removes old key" (!(dSwap.routingTable.find? kFar).isSome && (dSwap.routingTable.find? kNear).isSome)
  , holds "key change updates tableTimers"
      (!dSwap.tableTimers.contains kFar && dSwap.tableTimers.indexValid)
  , holds "removeSearch keeps random search" randKept ]
  ++ localReqChecks

def overlayLayerChecks : List Check :=
  let L := Overlay.layer ByteArray Sec
  let t0 := Time.ofSeconds 10
  let selfSec := mkKey 0x80 0x00
  let peerSec := mkKey 0x80 0x02
  let peer2Sec := mkKey 0x80 0x03
  let peerInfo : NodeInfo ByteArray := ⟨addr 5 5 5 5, peerSec.publicKey⟩
  let (h, pub, kr) := (KeyRing.empty (β := ByteArray) (σ := Sec)).insertBox .node selfSec
  -- Bootstrap emitted even when udp = false, with no UDP packets sent.
  let (sOff, _, _, ctxOff, _) :=
    Handler.run collectIo (Overlay.init { udp := false, lan := true } h pub) () #[] (mkCtx t0 1 kr)
  let (_, sOff2, outsOff, _, (evsOff : Array (Overlay.Event ByteArray))) :=
    Handler.run collectIo (L.handleEvent (.bootstrap peerInfo)) sOff #[] (mkCtx t0 2 ctxOff.keys)
  -- Accepted streams ignored.
  let (_, _, outsAcc, _, evsAcc) :=
    Handler.run collectIo (do
      L.handleEvent (.accepted ⟨true, 0⟩)
      L.handleEvent (.streamData ⟨true, 0⟩ "abc".toUTF8)
      L.handleEvent (.streamClosed ⟨true, 0⟩)
      L.handleEvent (.streamWritable ⟨true, 0⟩ true)) sOff2 #[] (mkCtx t0 3 ctxOff.keys)
  -- Local peer discovery broadcasts 33445 + 10 ports/interval and wraps after 33545.
  let (sLan, _, _, ctxLan, _) :=
    Handler.run collectIo (Overlay.init { udp := true, lan := true } h pub) () #[] (mkCtx t0 4 kr)
  let (_, sLan1, outsLan1, ctxLan1, _) :=
    Handler.run collectIo wake sLan #[] (mkCtx t0 5 ctxLan.keys)
  let ports1 := outsLan1.filterMap fun | .broadcast p _ => some p | _ => none
  let (_, _, outsLan5, _, _) :=
    Handler.run collectIo wake sLan1 #[] (mkCtx (t0 + Duration.seconds 5) 6 ctxLan1.keys)
  let (_, sLan8, outsLan8, ctxLan8, _) :=
    Handler.run collectIo wake sLan1 #[] (mkCtx (t0 + Duration.seconds 8) 7 ctxLan1.keys)
  let ports8 := outsLan8.filterMap fun | .broadcast p _ => some p | _ => none
  let (sLan10, ports10) := (List.range 9).foldl (init := (sLan1, #[])) fun (st, _) i =>
    let t := t0 + Duration.seconds ((i + 1) * 10)
    let (_, st', outs, _, _) := Handler.run collectIo wake st #[] (mkCtx t (10 + i) ctxLan1.keys)
    (st', outs.filterMap fun | .broadcast p _ => some p | _ => none)
  let (_, _, outsLan11, _, _) :=
    Handler.run collectIo wake sLan10 #[] (mkCtx (t0 + Duration.seconds 100) 30 ctxLan1.keys)
  let ports11 := outsLan11.filterMap fun | .broadcast p _ => some p | _ => none
  let lanPkt := (localDiscoveryCodec (β := ByteArray)).encode peerSec.publicKey
  let (_, _, outsLanWan, _, _) :=
    Handler.run collectIo (L.handleEvent (.datagram (addr 8 8 8 8) lanPkt)) sLan1 #[] (mkCtx t0 31 ctxLan1.keys)
  let (_, _, outsLanLocal, _, _) :=
    Handler.run collectIo (L.handleEvent (.datagram (addr 192 168 1 9) lanPkt)) sLan1 #[] (mkCtx t0 32 ctxLan1.keys)
  -- dhtReach and randomNodes transitions (including 1 -> 2 and 122s expiry without polling).
  let (sOn, _, _, ctxOn, _) :=
    Handler.run collectIo (Overlay.init {} h pub) () #[] (mkCtx t0 40 kr)
  let (_, sOn, outsBoot, ctxOn, _) :=
    Handler.run collectIo (L.handleEvent (.bootstrap peerInfo)) sOn #[] (mkCtx t0 41 ctxOn.keys)
  let replyNodes (sec : SecretKey Sec .node) (outs : Array (Io.Out ByteArray))
      (seed : Nat) : Option ByteArray := do
    let (_, .nodesRequest e) ← (sentPackets outs)[0]? | none
    let sh ← sec.shared pub
    let req ← e.open sh
    let (nn, bb, _) := sh.sealFresh
      (NodesResponse.mk (BoundedArray.truncate #[⟨addr 5 5 5 1, pub⟩]) req.id)
      (FakeCrypto.entropyOfNat seed)
    some (Wire.encode (DhtPacket.nodesResponse ⟨sec.publicKey, nn, bb⟩))
  let reachChecks := match replyNodes peerSec outsBoot 42 with
    | none => [holds "bootstrap sent nodesRequest" false]
    | some raw1 =>
      let (_, s1, _, ctx1, (evs1 : Array (Overlay.Event ByteArray))) :=
        Handler.run collectIo (L.handleEvent (.datagram peerInfo.addr raw1)) sOn #[] (mkCtx t0 43 ctxOn.keys)
      let gotUp := evs1.contains (.dhtReach { connected := true, beyondLan := true })
      let gotRand1 := evs1.any fun | .randomNodes c => c > 0 | _ => false
      let gotSelf := evs1.contains (.selfAddr (some (addr 5 5 5 1)))
      -- Second peer triggers another randomNodes event (not only 0 -> 1).
      let peer2Info : NodeInfo ByteArray := ⟨addr 5 5 5 6, peer2Sec.publicKey⟩
      let (_, s1b, outsB2, ctx1b, _) :=
        Handler.run collectIo (L.handleEvent (.bootstrap peer2Info)) s1 #[] (mkCtx t0 44 ctx1.keys)
      let gotRand2 := match replyNodes peer2Sec outsB2 45 with
        | none => false
        | some raw2 =>
          let (_, _, _, _, (evs2 : Array (Overlay.Event ByteArray))) :=
            Handler.run collectIo (L.handleEvent (.datagram peer2Info.addr raw2)) s1b #[] (mkCtx t0 46 ctx1b.keys)
          evs2.any fun | .randomNodes c => c ≥ 2 | _ => false
      -- Run s1 strictly via `L.latest` until t0 + 122s and confirm dhtReach drops to false.
      let tEnd := t0 + Duration.seconds 122
      let (_, _, gotDown, badWake) := (List.range 200).foldl
        (init := (s1, t0, false, #[])) fun (st, cur, down, bad) i =>
          match L.latest st with
          | none => (st, cur, down, bad)
          | some w =>
            if tEnd < w then (st, cur, down, bad)
            else
              let (_, st', _, ctx, evs) :=
                Handler.run collectIo wake st #[] (mkCtx w (100 + i) ctx1.keys)
              let dropped := evs.contains (.dhtReach { connected := false, beyondLan := false })
              (st', w, down || dropped, bad ++ errors ctx)
      -- Item 22a: reading dhtReach/randomNodes in `call` at expiry must not silence `handleTimer`.
      let (_, sPeek, _, ctxPeek, _) :=
        Handler.run collectIo (do
          discard <| L.call (HasOp.lift (NetOp.dhtReach (β := ByteArray)))
          discard <| L.call (HasOp.lift (NetOp.randomNodes (β := ByteArray))))
          s1 #[] (mkCtx tEnd 48 ctx1.keys)
      let (_, _, _, ctxPeek2, evsPeek) :=
        Handler.run collectIo wake sPeek #[] (mkCtx tEnd 49 ctxPeek.keys)
      let peekReachCount := (evsPeek.filter (· == .dhtReach { connected := false, beyondLan := false })).size
      let peekRandCount := (evsPeek.filter (· == .randomNodes 0)).size
      -- Item 3a: DHT `found` from a new address must not kill an active direct route.
      let activeAddr := addr 5 5 5 99
      let (_, sAct, _, ctxAct, _) :=
        Handler.run collectIo (do
          discard <| L.call (HasOp.lift (EndpointOp.addPeer nodeEndpointId peerInfo.key (some activeAddr)))
          discard <| L.call (HasOp.lift (EndpointOp.authenticated nodeEndpointId peerInfo.key (.direct activeAddr))))
          sOn #[] (mkCtx t0 51 ctxOn.keys)
      let (_, sAct2, _, ctxAct2, (evsAct : Array (Overlay.Event ByteArray))) :=
        Handler.run collectIo (L.handleEvent (.datagram peerInfo.addr raw1)) sAct #[] (mkCtx t0 52 ctxAct.keys)
      let (actAddrAfter, _, _, _, _) :=
        Handler.run collectIo (L.call (HasOp.lift (EndpointOp.peerAddr nodeEndpointId peerInfo.key)))
          sAct2 #[] (mkCtx t0 53 ctxAct2.keys)
      let actDropped := evsAct.any fun
        | .nodePeerRoute p rt _ => p == peerSec.publicKey && rt != some .udp
        | _ => false
      -- Closest does not exclude the asker.
      let (cl, _, _, _, _) :=
        Handler.run collectIo (L.call (HasOp.lift (NetOp.closest (β := ByteArray) peerInfo.key.bytes false)))
          s1 #[] (mkCtx t0 50 ctx1.keys)
      [ holds "dhtReach emitted on connect" gotUp
      , holds "randomNodes emitted on first node" gotRand1
      , holds "randomNodes emitted on second node" gotRand2
      , holds "selfAddr emitted" gotSelf
      , holds "dhtReach drops at 122s without polling" gotDown
      , equal "overlay dht timers respect the fire law" badWake #[]
      , equal "22a dhtReach call does not silence event" peekReachCount 1
      , equal "22a randomNodes call does not silence event" peekRandCount 1
      , equal "22a dht peek timers respect the fire law" (errors ctxPeek2) #[]
      , equal "3a DHT found keeps active direct addr" actAddrAfter (some activeAddr)
      , holds "3a DHT found does not drop active direct route" (!actDropped)
      , holds "closest includes asker" (cl.items.any (·.key == peerSec.publicKey)) ]
  -- Datagram dispatch, status prefix, and sizes within limits.
  let (_, sPeer, _, ctxPeer, _) :=
    Handler.run collectIo
      (L.call (HasOp.lift (EndpointOp.addPeer nodeEndpointId peerInfo.key (some (addr 5 5 5 5)))))
      sOn #[] (mkCtx t0 60 ctxOn.keys)
  let (_, _, _, _, (evsDg : Array (Overlay.Event ByteArray))) :=
    Handler.run collectIo (do
      L.handleEvent (.datagram (addr 5 5 5 5) (.mk #[PacketType.cryptoData, 1]))
      L.handleEvent (.datagram (addr 5 5 5 5) (.mk #[PacketType.groupUnreliable, 2]))
      L.handleEvent (.datagram (addr 5 5 5 5) (.mk #[0xff, 3])))
      sPeer #[] (mkCtx t0 61 ctxPeer.keys)
  let sizesOk := (L.sizes sPeer).all fun sz => sz.limit.all (sz.count ≤ ·)
  [ holds "bootstrap forwarded when udp off" (evsOff == #[.bootstrap peerInfo])
  , equal "no UDP sent when udp off" outsOff.size 0
  , equal "no wake when udp off and lan on" (L.latest sOff) none
  , equal "accepted stream ignored" (outsAcc.size, evsAcc.size) (0, 0)
  , holds "15 filter rejects accepted streams"
      (!L.filter (.accepted ⟨true, 0⟩)
        && !L.filter (.streamData ⟨true, 0⟩ .empty)
        && !L.filter (.streamClosed ⟨true, 0⟩)
        && !L.filter (.streamWritable ⟨true, 0⟩ true))
  , holds "15 filter accepts outgoing and other events"
      (L.filter (.streamData ⟨false, 0⟩ .empty)
        && L.filter (.streamClosed ⟨false, 0⟩)
        && L.filter (.streamWritable ⟨false, 0⟩ true)
        && L.filter (.datagram (addr 1 1 1 1) .empty)
        && L.filter (.bootstrap peerInfo)
        && L.filter (.addRelay peerInfo))
  , equal "18 LAN initial window is exact" (L.earliest sLan, L.latest sLan) (some t0, some t0)
  , equal "18 LAN periodic window has 2s slack"
      (L.earliest sLan1, L.latest sLan1) (some (t0 + Duration.seconds 8), some (t0 + Duration.seconds 10))
  , equal "18 LAN silent at 5s" outsLan5.size 0
  , equal "18 LAN shares wake at 8s" (ports8.size, (errors ctxLan8)) (11, #[])
  , holds "18 LAN early advances past 8s" ((L.earliest sLan8).all (t0 + Duration.seconds 8 < ·))
  , equal "LAN first batch" ports1
      (#[33445] ++ (Array.range 10).map fun i => (33446 + i).toUInt16)
  , equal "LAN tenth batch includes 33545" ports10
      (#[33445] ++ (Array.range 10).map fun i => (33536 + i).toUInt16)
  , equal "LAN wraps to 33446" ports11 ports1
  , equal "Local peer discovery ignores WAN source" outsLanWan.size 0
  , equal "Local peer discovery bootstraps LAN source" outsLanLocal.size 1
  , holds "datagram dispatch and guess" (evsDg ==
      #[ .datagram .session PacketType.cryptoData (addr 5 5 5 5) (some peerSec.publicKey) (.mk #[PacketType.cryptoData, 1])
       , .datagram .group PacketType.groupUnreliable (addr 5 5 5 5) none (.mk #[PacketType.groupUnreliable, 2]) ])
  , holds "status starts with table" ((L.status sPeer t0).startsWith "table ")
  , holds "sizes within limits" sizesOk ]
  ++ reachChecks

def wave2DhtChecks : List Check :=
  let L := Overlay.layer ByteArray Sec
  let t0 := Time.ofSeconds 100
  let selfSec := mkKey 0x80 0x00
  let selfPub : PublicKey ByteArray .node := selfSec.publicKey
  let peerSec := mkKey 0x80 0x05
  let peerPub : PublicKey ByteArray .node := peerSec.publicKey
  let repSec := mkKey 0x80 0x06
  let repPub : PublicKey ByteArray .node := repSec.publicKey
  let rep2Pub : PublicKey ByteArray .node := (mkKey 0x80 0x07).publicKey
  let kFar : PublicKey ByteArray .node := (mkKey 0x00 1).publicKey
  let kMid : PublicKey ByteArray .node := (mkKey 0xc0 1).publicKey
  let kNear : PublicKey ByteArray .node := (mkKey 0x80 1).publicKey
  let (d0, kr0) := mkDht selfSec {} t0 200
  -- Deduplicate randomNodes across both random searches.
  let dThree := ((d0.addToLists t0 (addr 1 1 1 1) kFar).addToLists t0 (addr 1 1 1 2) kMid).addToLists
    t0 (addr 1 1 1 3) kNear
  let randCount := (dThree.randomNodes t0).size
  -- Somebody runs many nodes close to our own key.
  let closeKeys := (List.range 40).map fun i => (mkKey 0x80 (0x10 + i).toUInt8).publicKey
  let farKeys := (List.range 100).map fun i => (mkKey (i * 2).toUInt8 0x70).publicKey
  let dCrowd : Dht ByteArray := (closeKeys ++ farKeys).zipIdx.foldl (init := d0)
    fun (d : Dht ByteArray) (key, i) => d.addToLists t0 (addr 5 5 5 (i + 1).toUInt8) key
  let scattered := (dCrowd.randomNodes t0).map (·.key)
  -- Filter bad and expired nodes and deduplicate in nodesToSave. Keep LAN nodes.
  let tLate := t0 + Duration.seconds 130
  let dSave := d0.addToLists t0 (addr 1 1 1 3) kNear
  let dSave := dSave.addToLists tLate (addr 192 168 1 20) kMid
  let dSave := dSave.addToLists tLate (addr 1 1 1 1) kFar
  let dSave := dSave.addToLists tLate (addr6 11) kFar
  let saved := dSave.nodesToSave.items
  let savedNear := (saved.filter (·.key == kNear)).size
  let savedMid := (saved.filter (·.key == kMid)).size
  let savedFar := (saved.filter (·.key == kFar)).size
  -- 0x20 forwarding guards and rate limit.
  let dFwd := (d0.addToLists t0 (addr 1 1 1 3) kNear).addToLists t0 (addr 192 168 1 50) kMid
  let dummyNonce : Nonce ByteArray := ⟨Fixed.zero 24⟩
  let mkRequest (to sender : PublicKey ByteArray .node) : DhtPacket ByteArray :=
    .request ⟨to, sender, dummyNonce, ⟨⟨Array.replicate 32 7⟩⟩⟩
  let fwdCount (d : Dht ByteArray) (now : Time) (src : SocketAddr)
      (to sender : PublicKey ByteArray .node) : Nat :=
    (sentPackets (runDht d kr0 now 201 (Dht.handlePacket src (mkRequest to sender))).2.2.2.1).size
  let fwdSelf := fwdCount dFwd t0 (addr 8 8 8 8) kNear kNear
  let fwdEcho := fwdCount dFwd t0 (addr 1 1 1 3) kNear kFar
  let fwdWanToLan := fwdCount dFwd t0 (addr 8 8 8 8) kMid kFar
  let fwdLanToLan := fwdCount dFwd t0 (addr 192 168 1 51) kMid kFar
  let fwdLanToWan := fwdCount dFwd t0 (addr 192 168 1 51) kNear kFar
  let fwdBad := fwdCount dFwd (t0 + Duration.seconds 130) (addr 8 8 8 8) kNear kFar
  let fwdKilled := fwdCount dFwd (t0 + Duration.seconds 200) (addr 8 8 8 8) kNear kFar
  let (dFlood, floodSent) := (List.range 70).foldl (init := (dFwd, 0)) fun (d, cnt) i =>
    let (_, d', _, outs, _) := runDht d kr0 t0 (300 + i)
      (Dht.handlePacket (addr 8 8 8 8) (mkRequest kNear kFar))
    (d', cnt + (sentPackets outs).size)
  let tRefill := t0 + Duration.millis 10
  let (_, dFlood1, _, outsRef1, _) := runDht dFlood kr0 tRefill 400
    (Dht.handlePacket (addr 8 8 8 8) (mkRequest kNear kFar))
  let (_, _, _, outsRef2, _) := runDht dFlood1 kr0 tRefill 401
    (Dht.handlePacket (addr 8 8 8 8) (mkRequest kNear kFar))
  -- Punch skips port 0 and does not duplicate delta 0.
  let mkPunchDht (ports : List (PublicKey ByteArray .node × UInt16))
      (punchPorts : Nat) (punching : Dht.Punching) : Array UInt16 :=
    let (dp, krp) := mkDht selfSec { searchSize := 2, punchPorts } t0 410
    let dp := dp.addSearch t0 peerPub
    let targetIp := (addr 9 9 9 9).ip
    let dp := { dp with searches := dp.searches.modify peerPub fun s =>
      let list := ports.foldl (init := s.list) fun l (rk, pt) =>
        let nd := (Node.new t0 (addr 4 4 4 1)).reported t0 ⟨targetIp, pt⟩
        l.insert rk nd
      { s with list, punching, timers := { punchProbeAt := some t0 } } }
    let (_, _, _, outs, _) := runDht dp krp t0 411 Dht.handleTimer
    (sentPackets outs).filterMap fun (to, pkt) =>
      if to.ip == targetIp && (pkt matches .pingRequest _) then some to.port else none
  let punchBase := mkPunchDht [(repPub, 1), (rep2Pub, 65535)] 8
    { pinged := some t0, ready := true }
  let punchZero := mkPunchDht [(repPub, 0)] 4 { pinged := some t0, ready := true }
  let punchScan := mkPunchDht [(repPub, 5000)] 3
    { pinged := some t0, ready := true, punched := some (t0 - Duration.seconds 3)
      tries := 6, index2 := 65536 - 1024 - 1 }
  -- routeOne skips bad associations and holePunching = false disables NAT pings.
  let natChecks := match peerSec.shared selfPub, repSec.shared selfPub with
    | some shPeer, some shRep =>
      let (nn, bb, _) := shPeer.sealFresh (natPingBody (β := ByteArray) 0 42)
        (FakeCrypto.entropyOfNat 420)
      let natReq := DhtPacket.request ⟨selfPub, peerPub, nn, bb⟩
      let dBadRep := d0.addSearch t0 peerPub
      let dBadRep := { dBadRep with searches := dBadRep.searches.modify peerPub fun s =>
        let nd := (Node.new t0 (addr 4 4 4 1)).reported tLate (addr 9 9 9 9)
        { s with list := s.list.insert repPub nd } }
      let (_, _, _, outsBadRep, _) := runDht dBadRep kr0 tLate 421
        (Dht.handlePacket (addr 4 4 4 9) natReq)
      let dMixRep := { dBadRep with searches := dBadRep.searches.modify peerPub fun s =>
        { s with list := s.list.modify repPub (fun nd => nd.heardFrom tLate (addr6 4)) } }
      let (_, _, _, outsMixRep, _) := runDht dMixRep kr0 tLate 422
        (Dht.handlePacket (addr 4 4 4 9) natReq)
      let mixDests := (sentPackets outsMixRep).map (·.1)
      let (dNoHp, krNoHp) := mkDht selfSec { searchSize := 2, holePunching := false } t0 423
      let dNoHp := dNoHp.addSearch t0 peerPub
      let repAddr := addr 4 4 4 1
      let (nid, nodeRequests) := dNoHp.nodeRequests.add t0 777 ⟨repAddr, repPub⟩
      let dNoHp := { dNoHp with nodeRequests }
      let (rn, rb, _) := shRep.sealFresh
        (NodesResponse.mk (BoundedArray.truncate #[⟨addr 9 9 9 9, peerPub⟩]) nid)
        (FakeCrypto.entropyOfNat 424)
      let (_, dNoHp, _, _, krNoHp) := runDht dNoHp krNoHp t0 425
        (Dht.handlePacket repAddr (.nodesResponse ⟨repPub, rn, rb⟩))
      let hpTimers := (dNoHp.searches.get? peerPub).map fun s =>
        (s.timers.punchPingAt, s.timers.punchProbeAt)
      let (_, dNoHp, _, outsNoHpWake, krNoHp) := runDht dNoHp krNoHp t0 426 Dht.handleTimer
      let sentNat := (sentPackets outsNoHpWake).any fun (_, p) => p matches .request _
      let (_, dNoHp, _, outsNoHpReply, _) := runDht dNoHp krNoHp t0 427
        (Dht.handlePacket repAddr natReq)
      let hpPinged := (dNoHp.searches.get? peerPub).bind (·.punching.pinged)
      [ equal "routeOne skips bad reporter" (sentPackets outsBadRep).size 0
      , equal "routeOne uses good addressEntry only" mixDests #[addr6 4]
      , equal "holePunching=false clears punch timers" hpTimers (some (none, none))
      , holds "holePunching=false sends no NAT ping" (!sentNat)
      , equal "holePunching=false sends no NAT reply" (sentPackets outsNoHpReply).size 0
      , equal "holePunching=false ignores NAT ping state" hpPinged none ]
    | _, _ => [holds "nat shared keys" false]
  -- Layer checks: 0x21 rate limit, unmap, !ipv6 drop, 0x1c routing, selfAddr, addPeer seed.
  let (h, pub, kr) := (KeyRing.empty (β := ByteArray) (σ := Sec)).insertBox .node selfSec
  let (sLan, _, _, ctxLan, _) :=
    Handler.run collectIo (Overlay.init { udp := true, lan := true } h pub) () #[] (mkCtx t0 430 kr)
  let selfLan := (localDiscoveryCodec (β := ByteArray)).encode pub
  let peerLan := (localDiscoveryCodec (β := ByteArray)).encode peerPub
  let (_, sLan, outsSelfLan, ctxLan, _) :=
    Handler.run collectIo (L.handleEvent (.datagram (addr 192 168 1 9) selfLan)) sLan #[] (mkCtx t0 431 ctxLan.keys)
  let (sLan, lanSent) := (List.range 40).foldl (init := (sLan, 0)) fun (st, cnt) i =>
    let (_, st', outs, _, _) := Handler.run collectIo
      (L.handleEvent (.datagram (addr 192 168 1 9) peerLan)) st #[] (mkCtx t0 (440 + i) ctxLan.keys)
    (st', cnt + outs.size)
  let tLanRef := t0 + Duration.millis 100
  let (_, sLan1, outsLanR1, _, _) := Handler.run collectIo
    (L.handleEvent (.datagram (addr 192 168 1 9) peerLan)) sLan #[] (mkCtx tLanRef 490 ctxLan.keys)
  let (_, _, outsLanR2, _, _) := Handler.run collectIo
    (L.handleEvent (.datagram (addr 192 168 1 9) peerLan)) sLan1 #[] (mkCtx tLanRef 491 ctxLan.keys)
  -- Unmap and !ipv6 filtering on inbound datagrams and 0x1c routing.
  let (sV4, _, _, ctxV4, _) :=
    Handler.run collectIo (Overlay.init { ipv6 := false } h pub) () #[] (mkCtx t0 500 kr)
  let (_, sV4, _, ctxV4, _) := Handler.run collectIo
    (L.call (HasOp.lift (EndpointOp.addPeer nodeEndpointId peerPub (some (mapped4 5 5 5 5)))))
    sV4 #[] (mkCtx t0 501 ctxV4.keys)
  let (storedV4, _, _, _, _) := Handler.run collectIo
    (L.call (HasOp.lift (EndpointOp.peerAddr nodeEndpointId peerPub))) sV4 #[] (mkCtx t0 502 ctxV4.keys)
  let (_, _, _, _, (evsV4 : Array (Overlay.Event ByteArray))) := Handler.run collectIo (do
    L.handleEvent (.datagram (addr6 5) (.mk #[PacketType.cryptoData, 1]))
    L.handleEvent (.datagram (mapped4 5 5 5 5) (.mk #[PacketType.cryptoData, 2]))
    L.handleEvent (.datagram (addr 5 5 5 5) (.mk #[0x1c, 3])))
    sV4 #[] (mkCtx t0 503 ctxV4.keys)
  -- Check addrAllowed and unmapping in returned. Also drop expired reporters in selfAddr.
  let mkReply (outs : Array (Io.Out ByteArray)) (reported : SocketAddr) (seed : Nat) :
      Option ByteArray := do
    let (_, .nodesRequest e) ← (sentPackets outs)[0]? | none
    let sh ← repSec.shared pub
    let req ← e.open sh
    let (nn, bb, _) := sh.sealFresh
      (NodesResponse.mk (BoundedArray.truncate #[⟨reported, pub⟩]) req.id)
      (FakeCrypto.entropyOfNat seed)
    some (Wire.encode (DhtPacket.nodesResponse ⟨repPub, nn, bb⟩))
  let repInfo : NodeInfo ByteArray := ⟨addr 5 5 5 8, repPub⟩
  let (_, sV4b, outsV4b, ctxV4b, _) := Handler.run collectIo
    (L.handleEvent (.bootstrap ⟨mapped4 5 5 5 8, repPub⟩)) sV4 #[] (mkCtx t0 504 ctxV4.keys)
  let selfAddrChecks := match mkReply outsV4b (addr6 9) 505, mkReply outsV4b (mapped4 5 5 5 1) 506 with
    | some rawV6, some rawMap =>
      let (_, sGotV6, _, _, _) := Handler.run collectIo
        (L.handleEvent (.datagram repInfo.addr rawV6)) sV4b #[] (mkCtx t0 507 ctxV4b.keys)
      let (saV6, _, _, _, _) := Handler.run collectIo
        (L.call (HasOp.lift (NetOp.selfAddr (β := ByteArray)))) sGotV6 #[] (mkCtx t0 508 ctxV4b.keys)
      let (_, sGotMap, _, ctxMap, _) := Handler.run collectIo
        (L.handleEvent (.datagram (mapped4 5 5 5 8) rawMap)) sV4b #[] (mkCtx t0 509 ctxV4b.keys)
      let (saMap, _, _, _, _) := Handler.run collectIo
        (L.call (HasOp.lift (NetOp.selfAddr (β := ByteArray)))) sGotMap #[] (mkCtx t0 510 ctxMap.keys)
      let tExp := t0 + Duration.seconds 122
      let (saExp, _, _, _, _) := Handler.run collectIo
        (L.call (HasOp.lift (NetOp.selfAddr (β := ByteArray)))) sGotMap #[] (mkCtx tExp 511 ctxMap.keys)
      let (_, sExp, _, _, evsExp) := Handler.run collectIo
        wake sGotMap #[] (mkCtx tExp 512 ctxMap.keys)
      let savedAfterExp := (L.save sExp (.ofSeconds 1700000000)).nodes.size
      -- addPeer with none emits a deferred route event when DHT seeds the address.
      let (_, sSeed, _, ctxSeed, _) := Handler.run collectIo
        (L.call (HasOp.lift (EndpointOp.addPeer nodeEndpointId repPub none))) sGotMap #[] (mkCtx t0 513 ctxMap.keys)
      let seedWake := L.latest sSeed
      let (_, _, _, ctxSeed2, evsSeed) := Handler.run collectIo
        wake sSeed #[] (mkCtx t0 514 ctxSeed.keys)
      let gotSeedEv := evsSeed.contains (.nodePeerRoute repPub none (some repInfo.addr))
      [ equal "returned rejects IPv6 when ipv6=false" saV6 none
      , equal "returned unmaps mapped IPv4" saMap (some (addr 5 5 5 1))
      , equal "selfAddr ignores expired reporter" saExp none
      , holds "selfAddr expiry emits none" (evsExp.contains (.selfAddr none))
      , equal "save after the last node expired keeps it" savedAfterExp 1
      , equal "addPeer DHT seed arms notify wake" seedWake (some t0)
      , holds "addPeer DHT seed emits nodePeerRoute" gotSeedEv
      , equal "addPeer DHT seed fire law clean" (errors ctxSeed2) #[] ]
    | _, _ => [holds "mapped bootstrap sent nodesRequest" false]
  [ equal "randomNodes deduplicates by key" randCount 3
  , holds "randomNodes come from everywhere, not from the nodes close to us"
      (scattered.size ≥ 16 && scattered.all (!closeKeys.contains ·))
  , equal "nodesToSave drops bad node" savedNear 0
  , equal "nodesToSave keeps LAN node once" savedMid 1
  , equal "nodesToSave keeps dual-stack once each" savedFar 2
  , equal "0x20 drops to == sender" fwdSelf 0
  , equal "0x20 drops echo to source" fwdEcho 0
  , equal "0x20 drops WAN to LAN" fwdWanToLan 0
  , equal "0x20 allows LAN to LAN" fwdLanToLan 1
  , equal "0x20 allows LAN to WAN" fwdLanToWan 1
  , equal "0x20 drops bad target" fwdBad 0
  , equal "0x20 drops killed target" fwdKilled 0
  , equal "0x20 forward burst bounded at 64" floodSent 64
  , equal "0x20 forward refills 1 per 10ms"
      ((sentPackets outsRef1).size, (sentPackets outsRef2).size) (1, 0)
  , holds "punch skips port 0 and delta 0 dup"
      (!punchBase.contains 0 && punchBase.size == 4
        && punchBase.contains 1 && punchBase.contains 65535
        && punchBase.contains 2 && punchBase.contains 65534)
  , equal "punch skips single port 0" punchZero #[]
  , holds "punch scan skips wrapped port 0" (!punchScan.contains 0 && punchScan.contains 65535)
  , equal "0x21 ignores own key" outsSelfLan.size 0
  , equal "0x21 burst bounded at 32" lanSent 32
  , equal "0x21 refills 1 per 100ms" (outsLanR1.size, outsLanR2.size) (1, 0)
  , equal "addPeer unmaps mapped IPv4" storedV4 (some (addr 5 5 5 5))
  , holds "inbound ipv6 dropped, mapped unmapped, 0x1c to peer" (evsV4 ==
      #[ .datagram .session PacketType.cryptoData (addr 5 5 5 5) (some peerPub) (.mk #[PacketType.cryptoData, 2])
       , .datagram .session PacketType.noiseHandshake (addr 5 5 5 5) (some peerPub) (.mk #[0x1c, 3]) ]) ]
  ++ natChecks
  ++ selfAddrChecks

def securityChecks : List Check :=
  let t0 := Time.ofSeconds 100
  let selfSec := mkKey 0x10 1
  let repSec := mkKey 0x10 2
  let peerSec := mkKey 0x10 3
  let targetSec := mkKey 0x10 4
  let selfPub := selfSec.publicKey
  let repPub := repSec.publicKey
  let peerPub := peerSec.publicKey
  let targetPub := targetSec.publicKey
  let repAddr := addr 5 5 5 8
  -- 1. Public NodesResponse must not queue non-public/non-routable nodes into tableBootstrap,
  -- searches.toBootstrap, or reported addresses (selfAddr / NAT punch).
  let (d0, kr0) := mkDht selfSec {} t0 700
  let d0 := d0.addSearch t0 peerPub
  let (_, d1, _, outs1, kr1) := runDht d0 kr0 t0 701 (Dht.bootstrap ⟨repAddr, repPub⟩)
  let req1? : Option (SocketAddr × DhtPacket ByteArray) := (sentPackets outs1)[0]?
  let ssrfNodesCheck := match req1?, repSec.shared selfPub with
    | some (_, .nodesRequest e), some sh =>
      match e.open sh with
      | some req =>
        let badNodes : Array (NodeInfo ByteArray) :=
          #[ ⟨addr 127 0 0 1, targetPub⟩
           , ⟨addr 169 254 169 254, (mkKey 0x10 5).publicKey⟩
           , ⟨addr 0 0 0 0, (mkKey 0x10 6).publicKey⟩
           , ⟨addr 255 255 255 255, (mkKey 0x10 7).publicKey⟩
           , ⟨addr 1 2 3 4 0, (mkKey 0x10 8).publicKey⟩ ]
        let (n1, b1, _) := sh.sealFresh (NodesResponse.mk (BoundedArray.truncate badNodes) req.id)
          (FakeCrypto.entropyOfNat 702)
        let (_, d2, _, _, kr2) := runDht d1 kr1 t0 703
          (Dht.handlePacket repAddr (.nodesResponse ⟨repPub, n1, b1⟩))
        let (_, d3, _, outs3, kr3) := runDht d2 kr2 t0 704 (Dht.bootstrap ⟨repAddr, repPub⟩)
        let req3? : Option (SocketAddr × DhtPacket ByteArray) := (sentPackets outs3)[0]?
        let repSelfBad := match req3? with
          | some (_, .nodesRequest e2) =>
            match e2.open sh with
            | some req2 =>
              let (n2, b2, _) := sh.sealFresh
                (NodesResponse.mk (BoundedArray.truncate #[⟨addr 127 0 0 1, selfPub⟩, ⟨addr 127 0 0 1, peerPub⟩]) req2.id)
                (FakeCrypto.entropyOfNat 705)
              let (_, d4, _, _, _) := runDht d3 kr3 t0 706
                (Dht.handlePacket repAddr (.nodesResponse ⟨repPub, n2, b2⟩))
              d4.selfAddr t0 == none
                && !((d4.searches.get? peerPub).bind fun s => s.list.find? repPub |>.bind (·.returned4)).isSome
            | none => false
          | _ => false
        let bootEmpty := d2.tableBootstrap.isEmpty
        let searchBootEmpty := (d2.searches.get? peerPub).any (·.toBootstrap.isEmpty)
        bootEmpty && searchBootEmpty && repSelfBad
      | none => false
    | _, _ => false
  -- 2. Public 0x20 request must not forward to broadcast or port 0.
  let fwdNonRoutableCheck :=
    let (df, krf) := mkDht selfSec {} t0 710
    let df := df.addToLists t0 (addr 255 255 255 255) targetPub
    let df := df.addToLists t0 (addr 5 5 5 9 0) (mkKey 0x10 9).publicKey
    let mkReq (dst : PublicKey ByteArray .node) : DhtPacket ByteArray :=
      let (nn, _) := (FakeCrypto.entropyOfNat 711).nonce
      .request ⟨dst, repPub, nn, ⟨ByteArray.mk (Array.replicate 24 1)⟩⟩
    let (_, _, _, oBcast, _) := runDht df krf t0 712 (Dht.handlePacket repAddr (mkReq targetPub))
    let (_, _, _, oZero, _) := runDht df krf t0 713 (Dht.handlePacket repAddr (mkReq (mkKey 0x10 9).publicKey))
    (sentPackets oBcast).isEmpty && (sentPackets oZero).isEmpty
  -- 3. Ping a searched stranger right away on the first packet, then wait for
  -- strangerPingInterval before pinging again.
  let ampCheck := match peerSec.shared selfPub with
    | none => false
    | some sh =>
      let (da, kra) := mkDht selfSec {} t0 720
      let da := da.addSearch t0 peerPub
      let (pn1, pb1, _) := sh.sealFresh (PingRequest.mk ⟨1⟩) (FakeCrypto.entropyOfNat 721)
      let (pn2, pb2, _) := sh.sealFresh (PingRequest.mk ⟨2⟩) (FakeCrypto.entropyOfNat 722)
      let (pn3, pb3, _) := sh.sealFresh (PingRequest.mk ⟨3⟩) (FakeCrypto.entropyOfNat 723)
      let (_, da1, _, o1, kra1) := runDht da kra t0 724
        (Dht.handlePacket (addr 5 5 5 20) (.pingRequest ⟨peerPub, pn1, pb1⟩))
      let (_, da2, _, o2, kra2) := runDht da1 kra1 t0 725
        (Dht.handlePacket (addr 5 5 5 21) (.pingRequest ⟨peerPub, pn2, pb2⟩))
      let tLater := t0 + da2.config.timing.strangerPingInterval
      let (_, _, _, o3, _) := runDht da2 kra2 tLater 726
        (Dht.handlePacket (addr 5 5 5 22) (.pingRequest ⟨peerPub, pn3, pb3⟩))
      let pingsIn (outs : Array (Io.Out ByteArray)) : Nat :=
        ((sentPackets outs).filter fun (_, p) => p matches .pingRequest _).size
      pingsIn o1 == 1 && pingsIn o2 == 0 && pingsIn o3 == 1
  [ holds "SSRF: public NodesResponse ignores non-public and port-0 nodes and reports" ssrfNodesCheck
  , holds "SSRF: 0x20 forward rejects broadcast and port-0 targets" fwdNonRoutableCheck
  , holds "rate-limit: userWanted stranger ping is immediate then throttled per interval" ampCheck ]

/-- Compare `closest` with a slow version, for a node with 200 online contacts. -/
def closestChecks : List Check :=
  let keyOf (i : Nat) : PublicKey ByteArray .node :=
    ((FakeCrypto.entropyOfNat i).secretKey (role := .node)).1.publicKey
  let now (i : Nat) : Time := Time.ofSeconds (10 + i / 10)
  let (d, _) := mkDht (mkKey 1 1)
  let d := (List.range 200).foldl (init := d) fun d i => d.addSearch (now 0) (keyOf (5000 + i))
  -- One node in ten is in our LAN. The first ones that answered are bad at the end.
  let addrOf (i : Nat) : SocketAddr :=
    if i % 10 == 0 then addr 192 168 (i / 256).toUInt8 (i % 256).toUInt8 else host i
  let d := (List.range 1500).foldl (init := d) fun d i => d.addToLists (now i) (addrOf i) (keyOf i)
  let last := now 1500
  let all := d.searches.foldl (fun acc _ s => acc ++ s.list.entries) d.routingTable.entries
  let slow (target : PublicKey ByteArray .node) (toLan : Bool) : Array (NodeInfo ByteArray) :=
    let good := all.filterMap fun (key, node) =>
      (node.bestFor? d.config.timing last toLan).map fun a => (⟨a.addr, key⟩ : NodeInfo ByteArray)
    let good := good.foldl (fun acc n => if acc.any (·.key == n.key) then acc else acc.push n) #[]
    (good.qsort fun a b => target.compareDistance a.key b.key == .lt).extract 0 maxSentNodes
  -- Random targets, our contacts, and the nodes themselves.
  let targets := (List.range 20).flatMap fun i => [keyOf (9000 + i), keyOf (5000 + i), keyOf (70 * i)]
  let matching (toLan : Bool) : List Bool := targets.map fun target =>
    (d.closest last target.bytes toLan).items == slow target toLan
  let bad := (all.filter (·.2.isBad d.config.timing last)).size
  [ holds s!"{bad} of {all.size} nodes are bad" (bad > 0 && all.size > 1000 && bad < all.size)
  , holds "the closest nodes are right" ((matching false).all id)
  , holds "the closest nodes with our LAN are right" ((matching true).all id) ]

/-- Check that two nodes find the others again after they only had each other for ten minutes. -/
def islandChecks : List Check :=
  let apart := { (bootstrapped 8).run 60_000 with island := [1, 2] }.run 600_000
  let joined := { apart with island := [] }.run 70_000
  let good (n : Network) (i : Nat) : Nat := ((n.dht? i).map fun d => (d.closeNodes n.now 9).size).getD 0
  -- Cut off node 1.
  let alone := { (bootstrapped 8).run 60_000 with island := [1] }
  let checking := alone.step_ 1 (modify fun rs => { rs with dht := rs.dht.checkSoon alone.now })
  let isConnected (n : Network) : Bool := (n.dht? 1).any fun d => (d.reach n.now).connected
  [ equal "two nodes only have each other after ten minutes" (good apart 1, good apart 2) (1, 1)
  , equal "a minute later they have all others again" (good joined 1, good joined 2) (7, 7)
  , equal "we notice that UDP is gone, and sooner if a route broke"
      (isConnected (alone.run 8_000), isConnected (alone.run 34_000), isConnected (checking.run 8_000))
      (true, false, false)
  , equal "island fire law clean" joined.violations #[] ]

/-- Node 1 starts while node 0, its bootstrap node, can't be reached. Node 0 can have several
addresses, but only one of them works. -/
def nameChecks : List Check :=
  let lanHost := addr 192 168 1 1
  let start (address : SocketAddr) (act : PublicKey ByteArray .node → Dht.M ByteArray Sec Unit) :
      Network :=
    let n := network 2
    let n := { n with nodes := n.nodes.modify 0 ({ · with addr := address }), island := [1] }
    (n.step_ 1 (act (n.key 0))).run 30_000
  let joined (n : Network) : Bool :=
    let n := { n with island := [] }.run 70_000
    (n.dht? 1).any (·.isConnected n.now)
  let name (addrs : List SocketAddr) (key : PublicKey ByteArray .node) : Dht.M ByteArray Sec Unit :=
    for a in addrs do Dht.bootstrap ⟨a, key⟩
  let saved := start (host 0) fun key => do
    let now ← Handler.now
    modify fun rs => { rs with dht := rs.dht.addLoaded now (.truncate #[⟨host 0, key⟩]) }
    name [addr6 77] key
  let onLan := { start lanHost (name [lanHost]) with island := [] }.run 70_000
  let asked := (onLan.run 600_000).sent - onLan.sent
  let asksAgain := (onLan.dht? 1).any (·.loadedAt.isSome)
  let lost := ({ onLan with island := [1] }.run 300_000)
  [ holds "we keep asking the IPv4 address of a node that also has an IPv6 address"
      (joined (start (host 0) (name [host 0, addr6 77])))
  , holds "in any order" (joined (start (host 0) (name [addr6 77, host 0])))
  , holds "also if the IPv4 address was saved" (joined saved)
  , equal "and we save both" ((saved.dht? 1).map fun d => d.nodesToSave.items.map (·.addr.ip.isV4))
      (some #[false, true])
  , holds "we keep asking a bootstrap node in our LAN" (joined (start lanHost (name [lanHost])))
  , holds s!"but not once we have it (sent {asked})" (!asksAgain)
  , holds "until we lose it" (joined lost)
  , equal "named nodes fire law clean" (onLan.violations ++ lost.violations) #[] ]

def main : IO UInt32 :=
  let punched := behindNats {}
  let notPunched := behindNats { holePunching := false }
  let cones := behindNats {} .cone
  -- Move one of two contacts that are behind home routers.
  let moved := (cones.move 13).run 8000
  let addressFailed (n : Network) (i j : Nat) : Network :=
    n.step_ i (modify fun rs => { rs with dht := rs.dht.addressFailed n.now (n.key j) (.seconds 8) })
  let addressOf13 (n : Network) : Option SocketAddr := (n.dht? 12).bind (·.find? n.now (n.key 13))
  let waited := moved.run 40000
  let looked := (addressFailed (addressFailed moved 12 13) 13 12).run 40000
  -- Nobody moved, but the session can't use the address.
  let failedOnce := addressFailed (cones.run 8000) 12 13
  let failedAgain := addressFailed (failedOnce.run 20000) 12 13
  -- They can't get through at all, so they shouldn't try all the time.
  let stuck := (behindNats {} .symmetric .symmetric).run 40_000
  let tries := ((stuck.dht? 12).bind (·.searches.get? (stuck.key 13))).elim 0 (·.punching.tries)
  let two := (bootstrapped 2).run 5000
  let private' := (privateNetwork 5).run 30_000
  let twenty := (bootstrapped 20).run 30000
  let wellConnected := (List.range 20).all fun i => twenty.known i ≥ 8
  let searching := (twenty.step_ 3
    (modify fun rs => { rs with dht := rs.dht.addSearch twenty.now (twenty.key 17) })).run 5000
  let found := (searching.dht? 3).bind (·.find? searching.now (searching.key 17))
  let eight := (bootstrapped 8).run 10000
  let gone := (eight.remove 5).run 130000
  let handedOut := (gone.dht? 0).map fun d =>
    (d.closest gone.now (eight.key 5).bytes false).items.any (·.key == eight.key 5)
  let quietBefore := gone.sent
  let later := gone.run 60000
  let alone := (two.remove 0).run 400000
  let aloneSent := alone.sent
  let aloneLater := alone.run 60000
  let stranger := (bootstrapped 2).deliver 1
  let lanKey := twenty.key 1
  let lan := (twenty.dht? 0).map fun d =>
    { d with routingTable := d.routingTable.update lanKey (·.insert lanKey (.new twenty.now (addr 192 168 1 2))) }
  let relayed : Option (Array (Nat × UInt8)) := do
    let nn ← twenty.nodes[2]?
    let shared ← nn.secret.shared (twenty.key 9)
    let (nonce, box, _) := shared.sealFresh (⟨156, .mk #[1, 2]⟩ : RequestBody ByteArray)
      (FakeCrypto.entropyOfNat 99999)
    let packet := DhtPacket.request ⟨twenty.key 9, nn.dht.key, nonce, box⟩
    let via := if twenty.knows 4 9 then 4 else 0
    some (({ twenty with queue := #[(host via, host 2, packet)] }.deliver 3).requests)
  let seenAs := (twenty.dht? 7).map (·.selfAddr twenty.now == some (host 7))
  let directRoute := (searching.nodes[3]?).map fun nn =>
    let (count, _, _, outs, _) := runDht nn.dht nn.keys searching.now 777
      (Dht.routeTo (searching.key 17) ⟨156, .mk #[1]⟩)
    (count, (sentPackets outs).map (·.1))
  run <|
    [ equal "DHT request passed on to its node" relayed (some #[(9, 156)])
    , equal "nodes report local address" seenAs (some true)
    , equal "a node that we reach directly gets the request" directRoute (some (1, #[host 17]))
    , equal "connected" ((twenty.dht? 7).map (·.isConnected twenty.now)) (some true)
    , equal "not connected alone" ((network 1).dht? 0 |>.map (·.isConnected twenty.now)) (some false)
    , equal "close nodes count" ((twenty.dht? 7).map (·.closeNodes twenty.now 4 |>.size)) (some 4)
    , holds "nodes around the random keys"
        ((twenty.dht? 7).any fun d => (d.randomNodes twenty.now).size ≥ 8)
    , holds "two nodes find each other" (two.knows 0 1 && two.knows 1 0)
    , equal "nodes with private IPv6 addresses find each other"
        ((List.range 5).map private'.known) (List.replicate 5 4)
    , equal "and don't tell these addresses to others"
        ((private'.dht? 0).map fun d => (d.closest private'.now d.key.bytes false).size) (some 0)
    , holds "twenty nodes each know eight or more" wellConnected
    , equal "silence of the dead node" (gone.silence 0 5 |>.map fun s => decide (s ≥ 130)) (some true)
    , equal "searched node found" found (some (host 17))
    , equal "unknown key not found"
        ((searching.dht? 3).bind (·.find? searching.now (searching.key 3))) none
    , equal "dead node not handed out" handedOut (some false)
    , holds "dead node still in the list" (gone.knows 0 5)
    , holds "the network stays up without it" (later.sent > quietBefore)
    , holds "a node alone keeps asking its dead nodes" (aloneLater.sent > aloneSent)
    , holds "a request alone adds nobody" (!stranger.knows 0 1)
    , equal "pending strangers" ((stranger.dht? 0).map (·.strangers.size)) (some 1)
    , equal "LAN node hidden from outside"
        (lan.map fun d => (d.closest twenty.now lanKey.bytes false).items.any (·.addr == addr 192 168 1 2))
        (some false)
    , equal "LAN node shown to the LAN"
        (lan.map fun d => (d.closest twenty.now lanKey.bytes true).items.any (·.addr == addr 192 168 1 2))
        (some true)
    , equal "at most four nodes"
        ((twenty.dht? 0).map (·.closest twenty.now lanKey.bytes false |>.items.size)) (some 4)
    , holds "nodes behind NATs are in the network" (punched.known 12 ≥ 8 && punched.known 13 ≥ 8)
    , holds "two nodes behind NATs get through to each other"
        (punched.reaches 12 13 && punched.reaches 13 12)
    , holds s!"we try less often if it doesn't work (got {tries} tries)" (5 < tries && tries < 15)
    , holds "not without trying the ports" (!notPunched.reaches 12 13 && !notPunched.reaches 13 12)
    , equal "a contact that moved is found at its new address" (addressOf13 looked) (some ⟨natIp 13, 11000⟩)
    , holds "both ways" (looked.reaches 13 12)
    , equal "without news from the session, we keep the old address" (addressOf13 waited) (some ⟨natIp 13, 10000⟩)
    , equal "moved fire law clean" looked.violations #[]
    , equal "an address that works isn't searched again and again"
        ([failedOnce, failedAgain].map addressOf13) [none, some ⟨natIp 13, 10000⟩]
    , equal "twenty fire law clean" twenty.violations #[]
    , equal "alone fire law clean" aloneLater.violations #[]
    , equal "punched fire law clean" punched.violations #[]
    , equal "notPunched fire law clean" notPunched.violations #[]
    , holds "schedule indices valid" (twenty.indicesValid && aloneLater.indicesValid && punched.indicesValid) ]
    ++ bugFixChecks
    ++ overlayLayerChecks
    ++ wave2DhtChecks
    ++ securityChecks ++ closestChecks ++ islandChecks ++ nameChecks
