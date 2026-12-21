import Test.Check
import Test.FakeCrypto
import Tox.Framework.Delivery
import Tox.Session.Layer

/-!
Discrete-event pacing simulator for `Session` across LAN, WAN, and mobile link
profiles under random, burst, and positional packet loss.
-/

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Tox.Session Test
open scoped Test.FakeCrypto

namespace PacingSimTest

abbrev Sec := Test.FakeCrypto.Secret
abbrev PState := Session.State ByteArray Sec
abbrev PEvent := Session.Event ByteArray

private def peerLayer :
    Layer ByteArray Sec (Session.interface ByteArray) (Session.Below ByteArray) PState Unit :=
  Session.layer ByteArray Sec

private def t0 : Time := Time.ofSeconds 1_000_000
private def u0 : UnixTime := UnixTime.ofSeconds 1_700_000_000
private def dataType : UInt8 := 82
private def payloadSize : Nat := 1200

private def mkAddr (n : UInt8) : SocketAddr :=
  ⟨.v4 ((Bytes.ofByteArray? (.mk #[198, 18, 0, n])).getD default), 33445⟩

private def mkPayload (idx : Nat) : ByteArray :=
  let head : Array UInt8 :=
    #[ (idx / 16777216).toUInt8, (idx / 65536).toUInt8
     , (idx / 256).toUInt8, (idx % 256).toUInt8 ]
  ⟨head ++ Array.replicate (payloadSize - 4) (idx % 251).toUInt8⟩

private def payloadIdx? (b : ByteArray) : Option Nat := do
  let b0 ← b[0]?
  let b1 ← b[1]?
  let b2 ← b[2]?
  let b3 ← b[3]?
  some (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat)

private def nextRand (state : UInt64) : UInt64 × UInt64 :=
  let s := state + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

/-- Parameters for one simulated link direction. -/
structure Profile where
  name : String
  delayUs : Nat
  jitterUs : Nat
  bytesPerSec : Nat
  deriving Repr

/-- Packet-loss pattern applied to post-handshake packets from sender to receiver. -/
inductive LossModel where
  | none
  | random (percent : Nat) (maxDrops : Nat)
  | burst (start len : Nat)
  | positional (indices : List Nat)
  deriving Repr

private def LossModel.label : LossModel → String
  | .none => "clean"
  | .random pct _ => s!"rand{pct}"
  | .burst _ len => s!"burst{len}"
  | .positional _ => "pos"

private structure Lower where
  peerNode : PublicKey ByteArray .node
  peerAddr : SocketAddr
  out : Array ByteArray := #[]

private def runLower :
    {γ : Type} → (Session.Below ByteArray).Op γ → Lower → StepCtx ByteArray Sec →
      γ × Lower × StepCtx ByteArray Sec
  | _, .inl (.inl op), lo, ctx =>
    match op with
    | .addSharedRelay _ => ((), lo, ctx)
    | .sharedRelays => (#[], lo, ctx)
    | .dhtReach => ({}, lo, ctx)
    | .selfAddr => (none, lo, ctx)
    | .nodeId => (PublicKey.zero .node, lo, ctx)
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
    | .addPeer _ _ _ => (some .udp, lo, ctx)
    | .removePeer _ _ => ((), lo, ctx)
    | .setPeerAddr _ _ _ _ => (some .udp, lo, ctx)
    | .peerAddr _ _ => (some lo.peerAddr, lo, ctx)
    | .addPeerRelay _ _ _ => (true, lo, ctx)
    | .send _ _ _ data => ({ direct := true }, { lo with out := lo.out.push data }, ctx)
    | .sendOn _ _ data => (true, { lo with out := lo.out.push data }, ctx)
    | .authenticated _ _ _ => (some .udp, lo, ctx)
    | .endpointRelays _ => (#[], lo, ctx)
    | .peerSilent .. => (true, lo, ctx)
    | .routes .. => (#[.direct lo.peerAddr], lo, ctx)
    | .useRelay .. => (some .tcp, lo, ctx)
    | .checkRelays .. => ((), lo, ctx)
  | _, .inr op, lo, ctx =>
    match op with
    | .watch _ => (false, lo, ctx)
    | .unwatch _ => ((), lo, ctx)
    | .setNodeId _ _ => ((), lo, ctx)
    | .clearNodeId _ => ((), lo, ctx)
    | .setOnline _ _ => ((), lo, ctx)
    | .sendData _ _ => (1, lo, ctx)
    | .isAnnounced => (false, lo, ctx)
    | .searchGroup _ _ => ((), lo, ctx)
    | .stopGroup _ => ((), lo, ctx)

private structure Endpoint where
  idPub : PublicKey ByteArray .identity
  nodePub : PublicKey ByteArray .node
  addr : SocketAddr
  keys : KeyRing ByteArray Sec
  state : PState
  lower : Lower

private def mkEndpoint (seedNum : Nat) (addr : SocketAddr) (cfg : Config) : Endpoint :=
  let e := Test.FakeCrypto.entropyOfNat seedNum
  let (idSec, e) := e.secretKey (role := .identity)
  let (nodeSec, e) := e.secretKey (role := .node)
  let kr : KeyRing ByteArray Sec := .empty
  let (idH, idPub, kr) := kr.insertBox .identity idSec
  let (nodeH, nodePub, kr) := kr.insertBox .node nodeSec
  let lo : Lower := { peerNode := PublicKey.zero .node, peerAddr := addr }
  let ctx : StepCtx ByteArray Sec := { clock := ⟨t0, u0⟩, entropy := e, keys := kr }
  let (st, _, lo, ctx, _) :=
    Handler.run runLower (Session.init cfg ⟨0⟩ nodeH nodePub idH idPub) () lo ctx
  { idPub, nodePub, addr, keys := ctx.keys, state := st, lower := lo }

private structure FlightKey where
  atUs : Nat
  seq : Nat
  deriving DecidableEq

private instance : Ord FlightKey where
  compare a b := (compare a.atUs b.atUs).then (compare a.seq b.seq)

private structure InFlight where
  toReceiver : Bool
  data : ByteArray

private structure Sim where
  profile : Profile
  loss : LossModel
  sender : Endpoint
  receiver : Endpoint
  now : Time := t0
  rng : UInt64
  steps : Nat := 0
  nextSeq : Nat := 0
  flight : Std.TreeMap FlightKey InFlight := {}
  txFreeFwd : Nat := t0.us
  txFreeRev : Nat := t0.us
  senderUp : Bool := false
  receiverUp : Bool := false
  startAt : Option Time := none
  doneAt : Option Time := none
  total : Nat
  sent : Array ByteArray := #[]
  sentAt : Array Time := #[]
  received : Array ByteArray := #[]
  delaySumUs : Nat := 0
  maxDelayUs : Nat := 0
  fwdDataIdx : Nat := 0
  droppedData : Nat := 0
  deliversOk : Bool := true
  fireViolations : Nat := 0
  sizesBad : Bool := false

private def shouldDrop (sim : Sim) (toReceiver : Bool) (data : ByteArray) : Bool × Sim :=
  -- Count only bulk-sized sender data frames once the transfer has started.
  if !toReceiver || sim.startAt.isNone || data.size < payloadSize then
    (false, sim)
  else
    let idx := sim.fwdDataIdx
    let sim := { sim with fwdDataIdx := idx + 1 }
    let (drop, sim) :=
      match sim.loss with
      | .none => (false, sim)
      | .random pct maxDrops =>
        if sim.droppedData ≥ maxDrops then (false, sim)
        else
          let (r, rng) := nextRand sim.rng
          (r.toNat % 100 < pct, { sim with rng })
      | .burst start len => (idx ≥ start && idx < start + len, sim)
      | .positional indices => (indices.contains idx, sim)
    if drop then (true, { sim with droppedData := sim.droppedData + 1 })
    else (false, sim)

private def scheduleOut (sim : Sim) (toReceiver : Bool) (msgs : Array ByteArray) : Sim :=
  msgs.foldl (init := sim) fun sim data =>
    let free := if toReceiver then sim.txFreeFwd else sim.txFreeRev
    let serUs := (data.size * 1_000_000) / max 1 sim.profile.bytesPerSec
    let departUs := max sim.now.us free + serUs
    let sim :=
      if toReceiver then { sim with txFreeFwd := departUs }
      else { sim with txFreeRev := departUs }
    let (drop, sim) := shouldDrop sim toReceiver data
    if drop then sim
    else
      let (jitter, rng) :=
        if sim.profile.jitterUs == 0 then (0, sim.rng)
        else
          let (r, rng) := nextRand sim.rng
          (r.toNat % (sim.profile.jitterUs + 1), rng)
      let key : FlightKey := ⟨departUs + sim.profile.delayUs + jitter, sim.nextSeq⟩
      { sim with
        rng
        nextSeq := sim.nextSeq + 1
        flight := sim.flight.insert key ⟨toReceiver, data⟩ }

private def applyEvents (sim : Sim) (onSender : Bool) (evs : Array PEvent) : Sim :=
  evs.foldl (init := sim) fun sim ev =>
    match ev with
    | .up _ _ =>
      let sim := if onSender then { sim with senderUp := true } else { sim with receiverUp := true }
      if sim.senderUp && sim.receiverUp && sim.startAt.isNone then
        { sim with startAt := some sim.now }
      else sim
    | .reliable _ _ kind payload =>
      if !onSender && kind == dataType then
        let received := sim.received.push payload
        let ok := sim.deliversOk && Framework.deliversBool sim.sent.toList received.toList
        let dUs :=
          match payloadIdx? payload >>= (sim.sentAt[·]?) with
          | some ts => (sim.now.since ts).us
          | none => 0
        let doneAt :=
          if received.size == sim.total && sim.doneAt.isNone then some sim.now else sim.doneAt
        { sim with
          received
          deliversOk := ok
          delaySumUs := sim.delaySumUs + dUs
          maxDelayUs := max sim.maxDelayUs dUs
          doneAt }
      else sim
    | _ => sim

private def runEp (sim : Sim) (onSender : Bool)
    (h : Handler ByteArray Sec (Session.Below ByteArray) PEvent PState α) : Sim × α :=
  let ep := if onSender then sim.sender else sim.receiver
  let ctx : StepCtx ByteArray Sec :=
    { clock := ⟨sim.now, u0⟩
      entropy := Test.FakeCrypto.entropyOfNat (50_000 + sim.steps)
      keys := ep.keys }
  let (a, st, lo, ctx, evs) := Handler.run runLower h ep.state { ep.lower with out := #[] } ctx
  let out := lo.out
  let ep' := { ep with state := st, keys := ctx.keys, lower := { lo with out := #[] } }
  let szBad := sim.sizesBad || !(peerLayer.sizes st).all fun sz => sz.limit.all (sz.count ≤ ·)
  let sim := { sim with fireViolations := sim.fireViolations + (errors ctx).size }
  let sim :=
    if onSender then { sim with sender := ep', steps := sim.steps + 1, sizesBad := szBad }
    else { sim with receiver := ep', steps := sim.steps + 1, sizesBad := szBad }
  let sim := scheduleOut sim onSender out
  (applyEvents sim onSender evs, a)

private def pumpSender (sim : Sim) : Sim :=
  if sim.startAt.isNone || sim.sent.size ≥ sim.total then sim
  else go (sim.total - sim.sent.size) sim
where
  go : Nat → Sim → Sim
    | 0, sim => sim
    | fuel + 1, sim =>
      let idx := sim.sent.size
      if idx ≥ sim.total then sim
      else
        let payload := mkPayload idx
        let (sim', res) := runEp sim true
          (Handler.quiet (peerLayer.call (.send sim.receiver.idPub .paced dataType payload)))
        match res with
        | .ok _ =>
          go fuel { sim' with sent := sim'.sent.push payload, sentAt := sim'.sentAt.push sim'.now }
        | .error _ => sim'

private def wakeEp (sim : Sim) (onSender : Bool) : Sim :=
  (runEp sim onSender peerLayer.handleTimer).1

private def deliverDue : Nat → Sim → Sim
  | 0, sim => sim
  | fuel + 1, sim =>
    match sim.flight.minEntry? with
    | none => sim
    | some (k, pkt) =>
      if k.atUs > sim.now.us then sim
      else
        let sim := { sim with flight := sim.flight.erase k }
        let src := if pkt.toReceiver then sim.sender else sim.receiver
        let kind := pkt.data[0]?.getD 0
        let ev : (Session.Below ByteArray).Event :=
          .inl (.datagram .session kind src.addr (some src.nodePub) pkt.data)
        let (sim, _) := runEp sim (!pkt.toReceiver) (peerLayer.handleEvent ev)
        deliverDue fuel sim

private def stepLoop (limit : Time) : Nat → Sim → Sim
  | 0, sim => sim
  | fuel + 1, sim =>
    if sim.doneAt.isSome then sim
    else
      let nextPkt := sim.flight.minEntry?.map fun (k, _) => Time.ofMicros k.atUs
      let nextWake := Time.earliest
        (peerLayer.latest sim.sender.state) (peerLayer.latest sim.receiver.state)
      match Time.earliest nextPkt nextWake with
      | none => sim
      | some t =>
        if t > limit then sim
        else
          let now := Time.max sim.now t
          let sim := deliverDue 512 { sim with now }
          let sim :=
            if (peerLayer.latest sim.sender.state).any (· ≤ now) then wakeEp sim true else sim
          let sim :=
            if (peerLayer.latest sim.receiver.state).any (· ≤ now) then wakeEp sim false else sim
          stepLoop limit fuel (pumpSender sim)

structure Report where
  label : String
  delivered : Nat
  total : Nat
  deliversOk : Bool
  elapsedMs : Nat
  throughputBps : Nat
  avgDelayMs : Nat
  maxDelayMs : Nat
  dropped : Nat
  retransmits : Nat
  fireViolations : Nat
  sizesBad : Bool
  deriving Repr

private def runScenario (profile : Profile) (loss : LossModel) (total : Nat)
    (seed : UInt64) (mode : HandshakeMode := .classic) : Report :=
  let cfg : Config := { handshakeMode := mode }
  let s0 := mkEndpoint 11 (mkAddr 1) cfg
  let r0 := mkEndpoint 22 (mkAddr 2) cfg
  let s0 := { s0 with lower := { s0.lower with peerNode := r0.nodePub, peerAddr := r0.addr } }
  let r0 := { r0 with lower := { r0.lower with peerNode := s0.nodePub, peerAddr := s0.addr } }
  let sim : Sim := { profile, loss, sender := s0, receiver := r0, rng := seed, total }
  let (sim, _) := runEp sim false (Handler.quiet (peerLayer.call (.use .messaging s0.idPub none)))
  let (sim, _) := runEp sim true
    (Handler.quiet (peerLayer.call (.use .messaging r0.idPub (some r0.nodePub))))
  let sim := stepLoop (t0 + Duration.seconds 60) 100000 sim
  let elapsedUs :=
    match sim.startAt, sim.doneAt with
    | some a, some b => max 1 (b.since a).us
    | some a, none => max 1 (sim.now.since a).us
    | _, _ => 1
  let txCount := ((peerLayer.counts sim.sender.state)[dataType]?.map (·.packets)).getD 0
  let modeTag := if mode == .noiseOnly then "/noise" else ""
  { label := s!"{profile.name}/{loss.label}{modeTag}"
    delivered := sim.received.size
    total
    deliversOk := sim.deliversOk
    elapsedMs := elapsedUs / 1000
    throughputBps := (sim.received.size * payloadSize * 1_000_000) / elapsedUs
    avgDelayMs := if sim.received.isEmpty then 0 else (sim.delaySumUs / sim.received.size) / 1000
    maxDelayMs := sim.maxDelayUs / 1000
    dropped := sim.droppedData
    retransmits := txCount - sim.sent.size
    fireViolations := sim.fireViolations
    sizesBad := sim.sizesBad }

private def lan : Profile :=
  { name := "lan", delayUs := 1_000, jitterUs := 500, bytesPerSec := 10_000_000 }

private def wan : Profile :=
  { name := "wan", delayUs := 50_000, jitterUs := 10_000, bytesPerSec := 500_000 }

private def mobile : Profile :=
  { name := "mobile", delayUs := 120_000, jitterUs := 40_000, bytesPerSec := 100_000 }

private def scenarioChecks (profile : Profile) (expectLoss : Bool) (r : Report) : List Check :=
  let minDelayMs := profile.delayUs / 1000
  [ equal s!"{r.label}: full delivery" r.delivered r.total
  , equal s!"{r.label}: Delivers holds" r.deliversOk true
  , equal s!"{r.label}: fire law and sizes" (r.fireViolations, r.sizesBad) (0, false)
  , holds s!"{r.label}: throughput sane ({r.throughputBps} B/s)"
      (r.throughputBps > 0 && r.throughputBps ≤ profile.bytesPerSec)
  , holds s!"{r.label}: delay >= link delay (avg {r.avgDelayMs} ms, max {r.maxDelayMs} ms)"
      (r.avgDelayMs ≥ minDelayMs && r.maxDelayMs ≥ r.avgDelayMs && r.maxDelayMs ≤ 30_000)
  , holds s!"{r.label}: retransmits sane (dropped {r.dropped}, retx {r.retransmits})"
      (r.retransmits ≥ r.dropped && r.retransmits ≤ r.total * 2
        && (!expectLoss || r.dropped > 0)) ]

def runAll : IO UInt32 := do
  let specs : List (Profile × LossModel × Nat × UInt64 × HandshakeMode) :=
    [ (lan, .none, 80, 1, .classic)
    , (lan, .random 10 12, 80, 2, .classic)
    , (lan, .burst 10 6, 80, 3, .classic)
    , (lan, .positional [0, 39, 79], 80, 4, .classic)
    , (wan, .none, 80, 5, .classic)
    , (wan, .random 10 12, 80, 6, .classic)
    , (wan, .burst 12 6, 80, 7, .classic)
    , (wan, .positional [0, 40, 79], 80, 8, .classic)
    , (mobile, .none, 60, 9, .classic)
    , (mobile, .random 10 10, 60, 10, .classic)
    , (mobile, .burst 8 5, 60, 11, .classic)
    , (mobile, .positional [0, 29, 59], 60, 12, .classic)
    , (wan, .random 10 10, 60, 13, .noiseOnly) ]
  let mut checks : List Check := []
  let mut lanClean : Option Report := none
  let mut mobileClean : Option Report := none
  for (prof, loss, total, seed, mode) in specs do
    let r := runScenario prof loss total seed mode
    IO.println s!"{r.label}: {r.delivered}/{r.total} in {r.elapsedMs} ms, {r.throughputBps} B/s, delay avg {r.avgDelayMs} max {r.maxDelayMs} ms, dropped {r.dropped}, retx {r.retransmits}"
    let expectLoss := !(loss matches .none)
    checks := checks ++ scenarioChecks prof expectLoss r
    if r.label == "lan/clean" then lanClean := some r
    if r.label == "mobile/clean" then mobileClean := some r
  let orderingOk :=
    match lanClean, mobileClean with
    | some l, some m => l.avgDelayMs < m.avgDelayMs && l.retransmits == 0
        -- Allow some resends on the mobile network because packets overtake each other.
        && m.retransmits * 10 ≤ m.total
    | _, _ => false
  checks := checks ++ [holds "lan cleaner and lower delay than mobile" orderingOk]
  -- A file has to get through a line that loses packets.
  for (prof, share) in [(lan, 5), (wan, 50)] do
    let r := runScenario prof (.random 5 1000) 1000 21
    IO.println s!"{r.label}: {r.delivered}/{r.total} in {r.elapsedMs} ms, {r.throughputBps} B/s"
    checks := checks ++ scenarioChecks prof true r ++
      [ holds s!"{r.label}: uses {share}% of the line ({r.throughputBps} B/s)"
          (r.throughputBps * 100 ≥ prof.bytesPerSec * share) ]
  run checks

end PacingSimTest

def main : IO UInt32 :=
  PacingSimTest.runAll
