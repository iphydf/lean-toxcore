import Std.Data.TreeMap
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

def start : Time := .ofSeconds 1700000000

def key (n : Nat) : SecretKey Sec .node :=
  ((FakeCrypto.entropyOfNat (1000 + n)).secretKey (role := .node)).1

def addr4 (a b c d : UInt8) (port : UInt16 := 33445) : SocketAddr :=
  ⟨.v4 ((Bytes.ofByteArray? (.mk #[a, b, c, d])).getD default), port⟩

def addr6 (last : UInt8) (port : UInt16 := 33445) : SocketAddr :=
  let arr := Array.ofFn (n := 16) fun i =>
    if i.val == 0 then 0x20 else if i.val == 1 then 0x01 else if i.val == 15 then last else 0
  ⟨.v6 ⟨⟨arr⟩, by simp [ByteArray.size, arr]⟩, port⟩

def addr6Bytes (bs : Array UInt8) (port : UInt16 := 33445) : SocketAddr :=
  ⟨.v6 ((Bytes.ofByteArray? (.mk bs)).getD default), port⟩

def mapped4 (a b c d : UInt8) (port : UInt16 := 33445) : SocketAddr :=
  addr6Bytes #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, a, b, c, d] port

/-- Node info for relay `n`, using the port as the relay index. -/
def relay (n : Nat) : NodeInfo ByteArray :=
  ⟨addr4 198 51 100 1 n.toUInt16, (key (100 + n)).publicKey⟩

/-! ### Minimal self-contained fake TCP relay server -/

structure FakeConnection where
  pub : Option (PublicKey ByteArray .node) := none
  buf : ByteArray := .empty
  ch : Option (RelayChannel ByteArray Sec) := none
  peerConnections : Array (UInt8 × PublicKey ByteArray .node) := #[]
  nextId : UInt8 := firstConnectionId

inductive ServerOut where
  | write (stream : StreamId) (bytes : ByteArray)
  | close (stream : StreamId)
  | onion (nonce : Nonce ByteArray) (hop : ByteArray)

structure FakeServer where
  secret : SecretKey Sec .node
  conns : Std.TreeMap StreamId FakeConnection := {}
  refuseRoutes : Bool := false
  holdPong : Bool := false
  /-- Complete the handshake, but ignore everything after it. -/
  deaf : Bool := false
  pingsSeen : Nat := 0

namespace FakeServer

def accept (s : FakeServer) (sid : StreamId) : FakeServer :=
  { s with conns := s.conns.insert sid {} }

def drop (s : FakeServer) (sid : StreamId) : FakeServer :=
  { s with conns := s.conns.erase sid }

def sendTo (s : FakeServer) (sid : StreamId) (pkt : RelayPacket ByteArray .node) :
    FakeServer × Array ServerOut :=
  match s.conns[sid]? with
  | none => (s, #[])
  | some c =>
    match c.ch with
    | none => (s, #[])
    | some ch =>
      let (ch', frame?) := ch.write pkt true
      let s := { s with conns := s.conns.insert sid { c with ch := some ch' } }
      match frame? with
      | some f => (s, #[.write sid f])
      | none => (s, #[])

private def findByPub (s : FakeServer) (pub : PublicKey ByteArray .node) :
    Option (StreamId × FakeConnection) :=
  s.conns.foldl (init := none) fun acc sid c =>
    if acc.isSome then acc else if c.pub == some pub then some (sid, c) else none

private def handlePkt (s : FakeServer) (sid : StreamId) (pkt : RelayPacket ByteArray .node) :
    FakeServer × Array ServerOut :=
  match s.conns[sid]? with
  | none => (s, #[])
  | some c =>
    match c.pub with
    | none => (s, #[])
    | some myPub =>
    if s.deaf then (s, #[]) else
    match pkt with
    | .ping id =>
      let s := { s with pingsSeen := s.pingsSeen + 1 }
      if s.holdPong then (s, #[]) else s.sendTo sid (.pong id)
    | .pong _ => (s, #[])
    | .connectionRequest peer =>
      if s.refuseRoutes then s.sendTo sid (.connectionResponse 0 peer)
      else
        let id := c.nextId
        let c' := { c with peerConnections := c.peerConnections.push (id, peer), nextId := id + 1 }
        let s := { s with conns := s.conns.insert sid c' }
        let (s, o1) := s.sendTo sid (.connectionResponse id peer)
        match s.findByPub peer with
        | none => (s, o1)
        | some (psid, pc) =>
          match pc.peerConnections.find? (·.2 == myPub) with
          | none => (s, o1)
          | some (pid, _) =>
            let (s, o2) := s.sendTo sid (.connected id)
            let (s, o3) := s.sendTo psid (.connected pid)
            (s, o1 ++ o2 ++ o3)
    | .disconnected id =>
      let peer? := (c.peerConnections.find? (·.1 == id)).map (·.2)
      let c' := { c with peerConnections := c.peerConnections.filter (·.1 != id) }
      let s := { s with conns := s.conns.insert sid c' }
      match peer? >>= s.findByPub with
      | none => (s, #[])
      | some (psid, pc) =>
        match pc.peerConnections.find? (·.2 == myPub) with
        | none => (s, #[])
        | some (pid, _) => s.sendTo psid (.disconnected pid)
    | .oobSend to data =>
      match s.findByPub to with
      | none => (s, #[])
      | some (psid, _) => s.sendTo psid (.oobReceive myPub data)
    | .onionRequest nonce hop => (s, #[.onion nonce hop])
    | .data id data =>
      match (c.peerConnections.find? (·.1 == id)).map (·.2) >>= s.findByPub with
      | none => (s, #[])
      | some (psid, pc) =>
        match pc.peerConnections.find? (·.2 == myPub) with
        | none => (s, #[])
        | some (pid, _) => s.sendTo psid (.data pid data)
    | _ => (s.drop sid, #[.close sid])

private def readReady (s : FakeServer) (sid : StreamId) (bytes : ByteArray) :
    FakeServer × Array ServerOut :=
  if bytes.isEmpty then (s, #[])
  else match s.conns[sid]? with
    | none => (s, #[])
    | some c =>
      match c.ch with
      | none => (s, #[])
      | some ch =>
      let recvd := ch.read (role := .node) bytes
      let s := { s with conns := s.conns.insert sid { c with ch := some recvd.channel } }
      let (s, outs) := recvd.packets.foldl (init := (s, #[])) fun (s, acc) p =>
        let (s', o) := s.handlePkt sid p
        (s', acc ++ o)
      if recvd.broken then (s.drop sid, outs.push (.close sid)) else (s, outs)

def receive (s : FakeServer) (sid : StreamId) (bytes : ByteArray) (seed : Nat) :
    FakeServer × Array ServerOut :=
  match s.conns[sid]? with
  | none => (s, #[])
  | some c =>
    match c.ch with
    | some _ => s.readReady sid bytes
    | none =>
      let buf := c.buf ++ bytes
      if buf.size < relayHandshakeSize then
        ({ s with conns := s.conns.insert sid { c with buf } }, #[])
      else
        let head := buf.extract 0 relayHandshakeSize
        let tail := buf.extract relayHandshakeSize buf.size
        let res : Option (PublicKey ByteArray .node × RelayChannel ByteArray Sec × ByteArray) := do
          let hs : RelayHandshake ByteArray .node ← Wire.decode head
          let shared ← s.secret.shared hs.client
          let hello ← hs.payload.open shared hs.nonce
          let ent := FakeCrypto.entropyOfNat seed
          let (eph, ent) := ent.secretKey (role := .relaySession)
          let (nseed, ent) := ent.nonceSeed
          let linkShared ← eph.shared hello.key
          let (wn, wbox, _) := shared.sealFresh (RelayHandshakeContents.mk eph.publicKey nseed.base) ent
          let handshakeResponse : RelayHandshakeResponse ByteArray := ⟨wn, wbox⟩
          let ch := RelayChannel.start linkShared nseed hello.nonce
          some (hs.client, ch, Wire.encode handshakeResponse)
        match res with
        | none => (s.drop sid, #[.close sid])
        | some (pub, ch, handshakeResponseBytes) =>
          let s := { s with conns := s.conns.insert sid { c with pub := some pub, buf := .empty, ch := some ch } }
          let (s, more) := s.readReady sid tail
          (s, #[.write sid handshakeResponseBytes] ++ more)

end FakeServer

/-! ### Test world over `Relays` -/

abbrev RCap := 64

structure Client where
  relays : Relays ByteArray Sec .node RCap
  keys : KeyRing ByteArray Sec
  nextStream : UInt64 := 0
  counts : PacketCounts := {}

inductive Ev where
  | data (peer : PublicKey ByteArray .node) (data : ByteArray)
  | oob (relay : PublicKey ByteArray .node) (sender : PublicKey ByteArray .node) (tied : Bool) (data : ByteArray)
  | onion (data : ByteArray)
  | writable (peer : PublicKey ByteArray .node)
  deriving BEq, Repr

inductive Work where
  | toServer (server : Nat) (stream : StreamId) (bytes : ByteArray)
  | toClient (client : Nat) (stream : StreamId) (bytes : ByteArray)
  | refuse (client : Nat) (stream : StreamId)

structure World where
  servers : Array (Option FakeServer)
  clients : Array Client
  wires : Array (Nat × StreamId × Nat) := #[]
  events : Array (Nat × Ev) := #[]
  connects : Array (Nat × Nat) := #[]
  onions : Array Nat := #[]
  violations : Array String := #[]
  now : Time := start
  steps : Nat := 1
  /-- Relays that don't answer. Nobody gets an error. -/
  muted : Array Nat := #[]

namespace World

def new (servers clients : Nat) : World where
  servers := (Array.range servers).map fun n => some { secret := key (100 + n) }
  clients := (Array.range clients).map fun n =>
    let (h, pub, kr) := (KeyRing.empty (β := ByteArray) (σ := Sec)).insertBox .node (key n)
    { relays := Relays.new h pub, keys := kr }

def serverStream (c : Nat) (stream : StreamId) : StreamId :=
  ⟨true, (c * 1000).toUInt64 + stream.number⟩

def stepClient (w : World) (c : Nat) (act : Relays.M ByteArray Sec .node RCap α) :
    World × Option α × Array Work :=
  match w.clients[c]? with
  | none => (w, none, #[])
  | some cl =>
    let init : Relays.RunState ByteArray Sec .node RCap :=
      { relays := cl.relays, nextStream := cl.nextStream, counts := cl.counts }
    let (a, out, outs, ctx, _) := Handler.run collectIo act init #[] (mkCtx w.now w.steps cl.keys)
    let cl' := { relays := out.relays, keys := ctx.keys, nextStream := out.nextStream, counts := out.counts }
    let evs := out.events.filterMap fun
      | .data _ peer d => some (c, Ev.data peer d)
      | .oob rel sender tied d => some (c, Ev.oob rel sender tied d)
      | .onion d => some (c, Ev.onion d)
      | .writable peer => some (c, Ev.writable peer)
      | .reach _ => none
    let w := { w with
      clients := w.clients.setIfInBounds c cl'
      events := w.events ++ evs
      steps := w.steps + 1 }
    let (w, work) := outs.foldl (init := (w, #[])) fun (w, work) o =>
      match o with
      | .connect stream addr =>
        let s := addr.port.toNat
        let w := { w with connects := w.connects.push (c, s) }
        if w.muted.contains s then (w, work) else
        match w.servers[s]? with
        | some (some srv) =>
          let srv' := srv.accept (serverStream c stream)
          ({ w with
              servers := w.servers.setIfInBounds s (some srv')
              wires := w.wires.push (c, stream, s) }, work)
        | _ => (w, work.push (.refuse c stream))
      | .write stream bytes =>
        match w.wires.find? fun (c', s', _) => c' == c && s' == stream with
        | some (_, _, s) => (w, work.push (.toServer s (serverStream c stream) bytes))
        | none => (w, work)
      | .close stream =>
        let w := match w.wires.find? fun (c', s', _) => c' == c && s' == stream with
          | some (_, _, s) =>
            match w.servers[s]? with
            | some (some srv) =>
              { w with servers := w.servers.setIfInBounds s (some (srv.drop (serverStream c stream))) }
            | _ => w
          | none => w
        ({ w with wires := w.wires.filter fun (c', s', _) => !(c' == c && s' == stream) }, work)
      | _ => (w, work)
    (w, some a, work)

def applyServerOuts (w : World) (s : Nat) (outs : Array ServerOut) : World × Array Work :=
  outs.foldl (init := (w, #[])) fun (w, work) o =>
    match o with
    | .write sid bytes =>
      let c := sid.number.toNat / 1000
      let cs : StreamId := ⟨false, sid.number % 1000⟩
      (w, work.push (.toClient c cs bytes))
    | .close sid =>
      let c := sid.number.toNat / 1000
      let cs : StreamId := ⟨false, sid.number % 1000⟩
      (w, work.push (.refuse c cs))
    | .onion .. => ({ w with onions := w.onions.push s }, work)

def pump (w : World) (work : Array Work) : World :=
  go 10000 w work.toList
where
  go : Nat → World → List Work → World
    | 0, w, _ => w
    | _, w, [] => w
    | fuel + 1, w, item :: rest =>
      let (w, more) := match item with
        | .toServer s sid bytes =>
          match if w.muted.contains s then none else w.servers[s]? with
          | some (some srv) =>
            let (srv', outs) := srv.receive sid bytes (50000 + w.steps)
            let w := { w with servers := w.servers.setIfInBounds s (some srv'), steps := w.steps + 1 }
            w.applyServerOuts s outs
          | _ => (w, #[])
        | .toClient c sid bytes =>
          let (w, _, more) := w.stepClient c (Relays.receive sid bytes)
          (w, more)
        | .refuse c sid =>
          let (w, _, more) := w.stepClient c (Relays.closed sid)
          (w, more)
      go fuel w (rest ++ more.toList)

def client (w : World) (c : Nat) (act : Relays.M ByteArray Sec .node RCap α) : World :=
  let (w, _, work) := w.stepClient c act
  w.pump work

def after (w : World) (ms : Nat) : World :=
  { w with now := start + Duration.millis ms }

def tick (w : World) : World :=
  (List.range w.clients.size).foldl (init := w) fun w c =>
    let (w, bad?, work) := w.stepClient c do
      Relays.handleTimer
      let now ← Handler.now
      return if (← get).relays.earliest.any (· ≤ now) then #[s!"early<=now@{c}"] else #[]
    let w := { w with violations := w.violations ++ bad?.getD #[] }
    w.pump work

def stop (w : World) (s : Nat) : World :=
  let gone := w.wires.filter (·.2.2 == s)
  let w := { w with
    servers := w.servers.setIfInBounds s none
    wires := w.wires.filter (·.2.2 != s) }
  w.pump (gone.map fun (c, sid, _) => .refuse c sid)

/-- Start relay `s` again after `stop`. -/
def restart (w : World) (s : Nat) : World :=
  { w with servers := w.servers.setIfInBounds s (some { secret := key (100 + s) }) }

def mute (w : World) (s : Nat) : World :=
  { w with muted := w.muted.push s }

/-- Let relay `s` answer again. It has forgotten all connections. -/
def unmute (w : World) (s : Nat) : World :=
  { w.restart s with
    muted := w.muted.filter (· != s)
    wires := w.wires.filter (·.2.2 != s) }

def deafen (w : World) (s : Nat) : World :=
  { w with servers := w.servers.modify s (·.map ({ · with deaf := true })) }

/-- Let time pass and fire all timers on the way. -/
def pass (w : World) (ms : Nat) : World :=
  go 1000 w
where
  limit := w.now + Duration.millis ms
  go : Nat → World → World
    | 0, w => w
    | fuel + 1, w =>
      let next := w.clients.foldl (init := none) fun acc c => Time.earliest acc c.relays.latest
      match next.filter (· ≤ limit) with
      | some t => go fuel { w with now := Time.max w.now t }.tick
      | none => { w with now := limit }

/-- Drop all active client wires to relay `s` while keeping the server running. -/
def disconnect (w : World) (s : Nat) : World :=
  let gone := w.wires.filter (·.2.2 == s)
  let servers := match w.servers[s]? with
    | some (some srv) =>
      let srv' := gone.foldl (fun acc (c, sid, _) => acc.drop (serverStream c sid)) srv
      w.servers.setIfInBounds s (some srv')
    | _ => w.servers
  let w := { w with servers, wires := w.wires.filter (·.2.2 != s) }
  w.pump (gone.map fun (c, sid, _) => .refuse c sid)

def eventsOf (w : World) (c : Nat) : Array Ev :=
  w.events.filterMap fun (c', e) => if c == c' then some e else none

def connectedTo (w : World) (c : Nat) : Array UInt16 :=
  ((w.clients[c]?).map (·.relays.connected.map (·.addr.port))).getD #[]

def send (w : World) (c : Nat) (peer : PublicKey ByteArray .node) (data : ByteArray) : World :=
  w.client c (Relays.send peer data)

def canSend (w : World) (c : Nat) (peer : PublicKey ByteArray .node) : Bool :=
  let (_, res?, _) := w.stepClient c (Relays.send peer "x".toUTF8)
  (res?.map (·.sent)).getD false

def reach (w : World) (c : Nat) (peer : PublicKey ByteArray .node) (relays : List Nat) : World :=
  let w := w.client c (modify fun st => { st with relays := st.relays.addPeer peer })
  relays.foldl (fun w n => w.client c (Relays.addPeerRelay peer (relay n))) w

end World

def alice : PublicKey ByteArray .node := (key 0).publicKey
def bob : PublicKey ByteArray .node := (key 1).publicKey
def hello : ByteArray := "hello".toUTF8
def again : ByteArray := "again".toUTF8

/-! ### `RelayConnection` unit checks -/

def runConnectionPure (l : RelayConnection ByteArray Sec .node) (kr : KeyRing ByteArray Sec)
    (now : Time) (seed : Nat) (act : RelayConnection.M ByteArray Sec .node α) :
    α × RelayConnection ByteArray Sec .node × Array (RelayConnection.Effect ByteArray .node) × KeyRing ByteArray Sec :=
  let ((a, rs), ctx, _) := Program.runPure (act { connection := l }) (mkCtx now seed kr)
  (a, rs.connection, rs.effects, ctx.keys)

def connectionChecks : List Check :=
  let tZero := Time.ofMicros 0
  let srvSec := key 0 -- Same key as client: tests self-relaying too!
  let srvInfo : NodeInfo ByteArray := ⟨addr4 127 0 0 1 33445, srvSec.publicKey⟩
  let (h, pub, kr) := (KeyRing.empty (β := ByteArray) (σ := Sec)).insertBox .node srvSec
  let ((started, _), ctx, _) :=
    Program.runPure (RelayConnection.start h pub srvInfo ()) (mkCtx tZero 1 kr)
  match started with
  | none => [holds "self-relay start succeeds" false]
  | some (l0, hs) =>
    let srv := ({ secret := srvSec, holdPong := true } : FakeServer).accept ⟨true, 0⟩
    let (srv, sOuts) := srv.receive ⟨true, 0⟩ hs 2
    let handshakeResponse := match (sOuts : Array ServerOut)[0]? with | some (ServerOut.write _ b) => b | _ => .empty
    -- Block during the handshake, then receive the handshake response at t = 0.
    let (lBlocked, _) := l0.setBlocked true
    let (_, lReady, effs, kr1) :=
      runConnectionPure lBlocked ctx.keys tZero 3 (RelayConnection.receive handshakeResponse)
    let writes := effs.filterMap fun | .write b => some b | _ => none
    let srvAfter := writes.foldl (fun s b => (s.receive ⟨true, 0⟩ b 4).1) srv
    -- Confirming ping was sent at t = 0 and the connection stayed blocked!
    let (oobBlocked, lReady, _, kr2) := runConnectionPure lReady kr1 tZero 5 (RelayConnection.sendOob bob hello)
    let (lUnblocked0, transitioned) := lReady.setBlocked false
    let (_, transitionedAgain) := lUnblocked0.setBlocked false
    let (oobOk, lUnblocked, _, kr3) := runConnectionPure lUnblocked0 kr2 tZero 6 (RelayConnection.sendOob bob hello)
    -- Unassigned data route is ignored; empty data closes.
    let (srv2, uOuts) := srvAfter.sendTo ⟨true, 0⟩ (.data 42 hello)
    let uBytes := match (uOuts : Array ServerOut)[0]? with | some (ServerOut.write _ b) => b | _ => .empty
    let (_, lAfterUnassigned, uEffs, kr4) := runConnectionPure lUnblocked kr3 tZero 7 (RelayConnection.receive uBytes)
    let (_, eOuts) := srv2.sendTo ⟨true, 0⟩ (.data 42 .empty)
    let eBytes := match (eOuts : Array ServerOut)[0]? with | some (ServerOut.write _ b) => b | _ => .empty
    let (_, lAfterEmpty, _, _) := runConnectionPure lAfterUnassigned kr4 tZero 8 (RelayConnection.receive eBytes)
    -- Inbound OOB accepts 1024 bytes and rejects 1025 bytes.
    let firstWrite (outs : Array ServerOut) : ByteArray :=
      match outs[0]? with | some (ServerOut.write _ b) => b | _ => .empty
    let effWrites (es : Array (RelayConnection.Effect ByteArray .node)) : Array ByteArray :=
      es.filterMap fun | .write b => some b | _ => none
    let oob1024 : ByteArray := .mk (Array.replicate maxOobData 5)
    let oob1025 : ByteArray := .mk (Array.replicate (maxOobData + 1) 6)
    let (srvOob, o1024Outs) := srvAfter.sendTo ⟨true, 0⟩ (.oobReceive bob oob1024)
    let (_, lOobOk, o1024Effs, krOob) :=
      runConnectionPure lUnblocked0 kr2 tZero 10 (RelayConnection.receive (firstWrite o1024Outs))
    let (_, o1025Outs) := srvOob.sendTo ⟨true, 0⟩ (.oobReceive bob oob1025)
    let (_, lOobBig, o1025Effs, _) :=
      runConnectionPure lOobOk krOob tZero 11 (RelayConnection.receive (firstWrite o1025Outs))
    let gotOob1024 := o1024Effs.any fun | .oob _ d => d.size == maxOobData | _ => false
    let gotOob1025 := o1025Effs.any fun | .oob .. => true | _ => false
    -- L3 and late connectionResponse: disconnect before response sends nothing, late response sends
    -- disconnect.
    let carol : PublicKey ByteArray .node := (key 2).publicKey
    let (_, lRt, rtEffs, krRt) := runConnectionPure lUnblocked0 kr2 tZero 12 (RelayConnection.connectPeer bob)
    let (srvRt, rrOuts) := (effWrites rtEffs).foldl (init := (srvAfter, #[])) fun (s, acc) b =>
      let (s', o) := s.receive ⟨true, 0⟩ b 13
      (s', acc ++ o)
    let (_, lUn, unEffs, krUn) := runConnectionPure lRt krRt tZero 14 (RelayConnection.disconnectPeer bob)
    let (_, lUn, unUnknownEffs, krUn) := runConnectionPure lUn krUn tZero 15 (RelayConnection.disconnectPeer carol)
    let (_, lLate, lateEffs, krLate) :=
      runConnectionPure lUn krUn tZero 16 (RelayConnection.receive (firstWrite rrOuts))
    let srvAfterLate := (effWrites lateEffs).foldl (fun s b => (s.receive ⟨true, 0⟩ b 17).1) srvRt
    let srvRoutesAfterLate := ((srvAfterLate.conns.get? ⟨true, 0⟩).map (·.peerConnections.size)).getD 99
    let (_, badIdOuts) := srvAfterLate.sendTo ⟨true, 0⟩ (.connectionResponse 5 carol)
    let (_, _, badIdEffs, _) :=
      runConnectionPure lLate krLate tZero 18 (RelayConnection.receive (firstWrite badIdOuts))
    -- M6: duplicate connectionResponse on a new ID does not leak into byId.
    let (_, lReg, _, krReg) := runConnectionPure lRt krRt tZero 19 (RelayConnection.receive (firstWrite rrOuts))
    let (srvDup, dupOuts) := srvRt.sendTo ⟨true, 0⟩ (.connectionResponse 17 bob)
    let (_, lDup, _, krDup) := runConnectionPure lReg krReg tZero 20 (RelayConnection.receive (firstWrite dupOuts))
    let (srvDup, conn17Outs) := srvDup.sendTo ⟨true, 0⟩ (.connected 17)
    let (_, lDup, _, krDup) := runConnectionPure lDup krDup tZero 21 (RelayConnection.receive (firstWrite conn17Outs))
    let (_, clashOuts) := srvDup.sendTo ⟨true, 0⟩ (.connectionResponse 16 carol)
    let (_, lClash, clashEffs, krClash) :=
      runConnectionPure lDup krDup tZero 22 (RelayConnection.receive (firstWrite clashOuts))
    let (_, lCleared, _, _) := runConnectionPure lClash krClash tZero 23 (RelayConnection.disconnectPeer bob)
    -- Clock jump of 100s while awaiting pong closes instead of sending a new ping.
    let (_, lJumped, jEffs, _) :=
      runConnectionPure lUnblocked kr3 (Time.ofSeconds 100) 9 RelayConnection.tick
    let jumpedWrites := jEffs.filter fun | .write _ => true | _ => false
    -- Echoing client handshake bytes 32..128 back as the server reply closes the connection.
    let reflectedResp := hs.extract 32 hs.size
    let (_, lReflected, _, _) :=
      runConnectionPure l0 ctx.keys tZero 24 (RelayConnection.receive reflectedResp)
    -- Data received on a registered-but-offline route (before .connected and after .disconnected)
    -- must be ignored.
    let (srvOff, offDataOuts) := srvRt.sendTo ⟨true, 0⟩ (.data 16 hello)
    let (_, lRegData, regDataEffs, krRegData) :=
      runConnectionPure lReg krReg tZero 25 (RelayConnection.receive (firstWrite offDataOuts))
    let (srvOff, on16Outs) := srvOff.sendTo ⟨true, 0⟩ (.connected 16)
    let (srvOff, disc16Outs) := srvOff.sendTo ⟨true, 0⟩ (.disconnected 16)
    let (_, postDiscOuts) := srvOff.sendTo ⟨true, 0⟩ (.data 16 hello)
    let (_, lPostDisc, postDiscEffs, _) :=
      runConnectionPure lRegData krRegData tZero 26
        (RelayConnection.receive (firstWrite on16Outs ++ firstWrite disc16Outs ++ firstWrite postDiscOuts))
    let regEmittedData := regDataEffs.any fun | .data .. => true | _ => false
    let postDiscEmittedData := postDiscEffs.any fun | .data .. => true | _ => false
    [ holds "self-relay becomes ready" lReady.isReady
    , holds "reflected client handshake closes connection" lReflected.isClosed
    , holds "data on registered offline route is ignored"
        (!lRegData.isClosed && !regEmittedData)
    , holds "data after route disconnect is ignored"
        (!lPostDisc.isClosed && !postDiscEmittedData)
    , equal "confirming ping sent immediately at t=0" srvAfter.pingsSeen 1
    , equal "due is pingTimeout at t=0" (lReady.interval.map (·.latest)) (some (tZero + relayPingTimeout))
    , holds "blocked preserved from handshaking" (match lReady.stage with | .ready channel _ => channel.blocked | _ => false)
    , equal "data blocked after handshaking" oobBlocked .full
    , holds "unblock reports transition once" (transitioned && !transitionedAgain)
    , equal "data accepted after unblock" oobOk .sent
    , holds "unassigned data ignored"
        (!lAfterUnassigned.isClosed && !uEffs.any fun | .data .. => true | _ => false)
    , holds "empty data closes connection" lAfterEmpty.isClosed
    , holds "inbound OOB 1024 accepted" (!lOobOk.isClosed && gotOob1024)
    , holds "inbound OOB 1025 closes connection" (lOobBig.isClosed && !gotOob1025)
    , equal "L3 unroute pending sends no disconnect" (effWrites unEffs).size 0
    , equal "L3 unroute unknown sends no disconnect" (effWrites unUnknownEffs).size 0
    , holds "late connectionResponse sends disconnect and clears server route"
        ((effWrites lateEffs).size == 1 && lLate.peerConnections.isEmpty && lLate.byId.isEmpty
          && srvRoutesAfterLate == 0)
    , equal "late connectionResponse below firstConnectionId ignored" (effWrites badIdEffs).size 0
    , holds "M6 duplicate connectionResponse does not leak"
        (lDup.peerConnections.size == 1 && lDup.byId.size == 1 && lDup.byId.get? 17 == none
          && lDup.onlinePeers.isEmpty && lCleared.peerConnections.isEmpty && lCleared.byId.isEmpty)
    , holds "connectionResponse on occupied ID sends no disconnect"
        ((effWrites clashEffs).isEmpty && lClash.byId.get? 16 == some bob)
    , holds "clock jump closes awaiting connection" lJumped.isClosed
    , equal "clock jump sends no new ping" jumpedWrites.size 0 ]

/-! ### `Overlay.layer` + `Endpoint` + `Relays` integration checks -/

structure ONode where
  state : Overlay.State ByteArray Sec
  keys : KeyRing ByteArray Sec
  pub : PublicKey ByteArray .node

structure OWorld where
  servers : Array (Option FakeServer)
  /-- Relays that don't answer. Nobody gets an error. -/
  muted : Array Nat := #[]
  nodes : Array ONode
  wires : Array (Nat × StreamId × Nat) := #[]
  events : Array (Nat × Overlay.Event ByteArray) := #[]
  udpSends : Array (Nat × SocketAddr × ByteArray) := #[]
  connects : Array (Nat × StreamId × Nat) := #[]
  closes : Array (Nat × StreamId) := #[]
  now : Time := start
  steps : Nat := 1

namespace OWorld

def L := Overlay.layer ByteArray Sec

def recordOuts (w : OWorld) (i : Nat) (outs : Array (Io.Out ByteArray)) : OWorld × Array Work :=
  outs.foldl (init := (w, #[])) fun (w, work) o =>
    match o with
    | .send to data => ({ w with udpSends := w.udpSends.push (i, to, data) }, work)
    | .broadcast .. => (w, work)
    | .connect stream addr =>
      let s := addr.port.toNat
      let w := { w with connects := w.connects.push (i, stream, s) }
      if w.muted.contains s then (w, work) else
      match w.servers[s]? with
      | some (some srv) =>
        let srv' := srv.accept (World.serverStream i stream)
        ({ w with
            servers := w.servers.setIfInBounds s (some srv')
            wires := w.wires.push (i, stream, s) }, work)
      | _ => (w, work.push (.refuse i stream))
    | .write stream bytes =>
      match w.wires.find? fun (i', s', _) => i' == i && s' == stream with
      | some (_, _, s) => (w, work.push (.toServer s (World.serverStream i stream) bytes))
      | none => (w, work)
    | .close stream =>
      let w := match w.wires.find? fun (i', s', _) => i' == i && s' == stream with
        | some (_, _, s) =>
          match w.servers[s]? with
          | some (some srv) =>
            { w with servers := w.servers.setIfInBounds s (some (srv.drop (World.serverStream i stream))) }
          | _ => w
        | none => w
      ({ w with
          closes := w.closes.push (i, stream)
          wires := w.wires.filter fun (i', s', _) => !(i' == i && s' == stream) }, work)

def pump (w : OWorld) (work : Array Work) : OWorld :=
  go 10000 w work.toList
where
  go : Nat → OWorld → List Work → OWorld
    | 0, w, _ => w
    | _, w, [] => w
    | fuel + 1, w, item :: rest =>
      let (w, more) := match item with
        | .toServer s sid bytes =>
          match if w.muted.contains s then none else w.servers[s]? with
          | some (some srv) =>
            let (srv', outs) := srv.receive sid bytes (80000 + w.steps)
            let w := { w with servers := w.servers.setIfInBounds s (some srv'), steps := w.steps + 1 }
            (outs : Array ServerOut).foldl (init := (w, (#[] : Array Work)))
              fun ((w, acc) : OWorld × Array Work) (o : ServerOut) =>
              match o with
              | .write sid' b => (w, acc.push (.toClient (sid'.number.toNat / 1000) ⟨false, sid'.number % 1000⟩ b))
              | .close sid' => (w, acc.push (.refuse (sid'.number.toNat / 1000) ⟨false, sid'.number % 1000⟩))
              | .onion .. => (w, acc)
          | _ => (w, #[])
        | .toClient i sid bytes =>
          match w.nodes[i]? with
          | none => (w, #[])
          | some nd =>
            let (_, st, outs, ctx, evs) :=
              Handler.run collectIo (L.handleEvent (.streamData sid bytes)) nd.state #[] (mkCtx w.now w.steps nd.keys)
            let w := { w with
              nodes := w.nodes.setIfInBounds i { nd with state := st, keys := ctx.keys }
              events := w.events.append (evs.map (i, ·))
              steps := w.steps + 1 }
            w.recordOuts i outs
        | .refuse i sid =>
          match w.nodes[i]? with
          | none => (w, #[])
          | some nd =>
            let (_, st, outs, ctx, evs) :=
              Handler.run collectIo (L.handleEvent (.streamClosed sid)) nd.state #[] (mkCtx w.now w.steps nd.keys)
            let w := { w with
              nodes := w.nodes.setIfInBounds i { nd with state := st, keys := ctx.keys }
              events := w.events.append (evs.map (i, ·))
              steps := w.steps + 1 }
            w.recordOuts i outs
      go fuel w (rest ++ more.toList)

def new (servers : Nat) (cfgs : List Overlay.Config) : OWorld :=
  let srvs := (Array.range servers).map fun n => some ({ secret := key (100 + n) } : FakeServer)
  let nodes := cfgs.zipIdx.toArray.map fun (cfg, i) =>
    let (h, pub, kr) := (KeyRing.empty (β := ByteArray) (σ := Sec)).insertBox .node (key i)
    let (st, _, _, ctx, _) := Handler.run collectIo (Overlay.init cfg h pub) () #[] (mkCtx start (i + 1) kr)
    ({ state := st, keys := ctx.keys, pub } : ONode)
  { servers := srvs, nodes, steps := 100 }

def call {op : Type → Type} [HasOp (Overlay.interface ByteArray) op]
    (w : OWorld) (i : Nat) (x : op α) : OWorld × Option α :=
  match w.nodes[i]? with
  | none => (w, none)
  | some nd =>
    let (a, st, outs, ctx, _) :=
      Handler.run collectIo (L.call (HasOp.lift x)) nd.state #[] (mkCtx w.now w.steps nd.keys)
    let w := { w with
      nodes := w.nodes.setIfInBounds i { nd with state := st, keys := ctx.keys }
      steps := w.steps + 1 }
    let (w, work) := w.recordOuts i outs
    (w.pump work, some a)

def call_ {op : Type → Type} [HasOp (Overlay.interface ByteArray) op]
    (w : OWorld) (i : Nat) (x : op α) : OWorld :=
  (w.call i x).1

def stopServer (w : OWorld) (s : Nat) : OWorld :=
  let gone := w.wires.filter (·.2.2 == s)
  let w := { w with
    servers := w.servers.setIfInBounds s none
    wires := w.wires.filter (·.2.2 != s) }
  w.pump (gone.map fun (i, sid, _) => .refuse i sid)

def handleEvent (w : OWorld) (i : Nat) (ev : Io.Event ByteArray) : OWorld :=
  match w.nodes[i]? with
  | none => w
  | some nd =>
    let (_, st, outs, ctx, evs) :=
      Handler.run collectIo (L.handleEvent ev) nd.state #[] (mkCtx w.now w.steps nd.keys)
    let w := { w with
      nodes := w.nodes.setIfInBounds i { nd with state := st, keys := ctx.keys }
      events := w.events.append (evs.map (i, ·))
      steps := w.steps + 1 }
    let (w, work) := w.recordOuts i outs
    w.pump work

def handleTimer (w : OWorld) (i : Nat) : OWorld × Array String :=
  match w.nodes[i]? with
  | none => (w, #[])
  | some nd =>
    let (_, st, outs, ctx, evs) :=
      Handler.run collectIo L.handleTimer nd.state #[] (mkCtx w.now w.steps nd.keys)
    let w := { w with
      nodes := w.nodes.setIfInBounds i { nd with state := st, keys := ctx.keys }
      events := w.events.append (evs.map (i, ·))
      steps := w.steps + 1 }
    let (w, work) := w.recordOuts i outs
    (w.pump work, errors ctx)

/-- Let time pass and fire all timers of node `i` on the way. -/
def pass (w : OWorld) (i ms : Nat) : OWorld :=
  go 1000 w
where
  limit := w.now + Duration.millis ms
  go : Nat → OWorld → OWorld
    | 0, w => w
    | fuel + 1, w =>
      match ((w.nodes[i]?).bind fun nd => L.latest nd.state).filter (· ≤ limit) with
      | some t => go fuel ({ w with now := Time.max w.now t }.handleTimer i).1
      | none => { w with now := limit }

def mkMember (w : OWorld) (i : Nat) : OWorld × Option (BoxHandle .member × PublicKey ByteArray .member) :=
  match w.nodes[i]? with
  | none => (w, none)
  | some nd =>
    let (_, bh, _, bpk, kr, _) := nd.keys.createMemberKey (FakeCrypto.entropyOfNat (9000 + w.steps))
    ({ w with nodes := w.nodes.setIfInBounds i { nd with keys := kr }, steps := w.steps + 1 }, some (bh, bpk))

end OWorld

/-- Fill the blocked important-packet counter on one relay entry so the next
important write closes the connection. -/
private def saturateRelay {r : BoxRole} {cap : Nat}
    (rs : Relays ByteArray Sec r cap) (rk : PublicKey ByteArray .node) :
    Relays ByteArray Sec r cap :=
  { rs with relays := rs.relays.modify rk fun e =>
      match e.state with
      | .active a =>
        let connection' := match a.connection.stage with
          | .ready ch ping =>
            { a.connection with stage := .ready { ch with blocked := true, waiting := maxRelayWaiting } ping }
          | _ => a.connection
        { e with state := .active { a with connection := connection' } }
      | _ => e }

/-- Relays 0 and 1. While the direct route to a peer works, the node endpoint stays connected to the
one with the smaller key, which is the first one here. -/
def spareAndSleeper : NodeInfo ByteArray × NodeInfo ByteArray :=
  if compare (relay 0).key (relay 1).key == .lt then (relay 0, relay 1) else (relay 1, relay 0)

def regressionChecks : List Check :=
  let L := Overlay.layer ByteArray Sec
  let lan1 := addr4 192 168 1 10
  let wan1 := addr4 5 5 5 10
  let wan2 := addr4 5 5 5 11
  let carol : PublicKey ByteArray .node := (key 2).publicKey
  -- Item 2: all but three dead relays are dropped after one failed redial, freeing peer (6) and
  -- endpoint slots.
  let w6 := World.new 8 1
  let w6 := w6.reach 0 bob [0, 1, 2, 3, 4, 5]
  let w6 := (List.range 6).foldl (fun w s => w.stop s) w6
  let w6 := (w6.after 1000).tick
  let w6PeerSlots := ((w6.clients[0]?).bind (fun cl => cl.relays.peers.get? bob) |>.map (·.relays.size)).getD 99
  let w6EndpointSlots := ((w6.clients[0]?).map (·.relays.size)).getD 99
  let w6After := w6.reach 0 bob [6]
  let w6Added := (w6After.connectedTo 0).contains 6
  let owCap := OWorld.new 3 [{ maxRelays := 2 }]
  let owCap := (owCap.call_ 0 (NetOp.addSharedRelay (relay 0))).call_ 0 (NetOp.addSharedRelay (relay 1))
  let owCap := (owCap.stopServer 0).stopServer 1
  let (owCap, _) := ({ owCap with now := start + Duration.seconds 1 }).handleTimer 0
  let owCap := owCap.call_ 0 (NetOp.addSharedRelay (relay 2))
  let (_, capConn) := owCap.call 0 (NetOp.sharedRelays (β := ByteArray))
  -- Item 3a: unauthenticated setPeerAddr must not end or redirect an active direct route.
  let aw := OWorld.new 1 [{}]
  let aw := aw.call_ 0 (EndpointOp.addPeer nodeEndpointId bob (some wan1))
  let aw := aw.call_ 0 (EndpointOp.authenticated nodeEndpointId bob (.direct wan1))
  let (aw, rtWan2) := aw.call 0 (EndpointOp.setPeerAddr nodeEndpointId bob wan2 false)
  let (aw, rtLan1) := aw.call 0 (EndpointOp.setPeerAddr nodeEndpointId bob lan1 false)
  let (aw, rtForce) := aw.call 0 (EndpointOp.setPeerAddr nodeEndpointId bob wan2 true)
  let (aw, addrKept) := aw.call 0 (EndpointOp.peerAddr nodeEndpointId bob)
  let aw := aw.call_ 0 (EndpointOp.send nodeEndpointId bob .data hello)
  let sentAddr := aw.udpSends.back?.map (·.2.1)
  -- Once stale, setPeerAddr updates normally (including LAN -> WAN with replace = true).
  let awStale := { aw with now := start + Duration.seconds 8 }
  let awStale := awStale.call_ 0 (EndpointOp.setPeerAddr nodeEndpointId bob lan1 false)
  let (awStale, staleLan) := awStale.call 0 (EndpointOp.peerAddr nodeEndpointId bob)
  let awStale := awStale.call_ 0 (EndpointOp.setPeerAddr nodeEndpointId bob wan2 true)
  let (_, staleWan) := awStale.call 0 (EndpointOp.peerAddr nodeEndpointId bob)
  -- Item 3a: active group-endpoint slot also refuses unauthenticated setPeerAddr (replace = true).
  let (awG, m0?) := (OWorld.new 1 [{}]).mkMember 0
  let (awG, m1?) := awG.mkMember 0
  let grpAddrChecks := match m0?, m1? with
    | some (bh0, mp0), some (_, mp1) =>
      let (awG, p?) := awG.call 0 (EndpointOp.openEndpoint bh0 mp0 groupEndpointParams)
      let pid : EndpointId .member := match p? with | some (id, _) => id | none => ⟨0⟩
      let awG := awG.call_ 0 (EndpointOp.addPeer pid mp1 (some lan1))
      let awG := awG.call_ 0 (EndpointOp.authenticated pid mp1 (.direct lan1))
      let (awG, gRt) := awG.call 0 (EndpointOp.setPeerAddr pid mp1 wan1 true)
      let (_, gAddr) := awG.call 0 (EndpointOp.peerAddr pid mp1)
      [ equal "3a group active route kept" gRt (some (some .udp))
      , equal "3a group active addr kept" gAddr (some (some lan1)) ]
    | _, _ => [holds "3a member keys" false]
  -- Item 3a: setPeerAddr while direct is active must not wake a sleeping relay.
  let (spare, sleeper) := spareAndSleeper
  let direct (sw : OWorld) : OWorld :=
    (sw.call_ 0 (EndpointOp.authenticated nodeEndpointId bob (.direct wan1))).call_ 1
      (EndpointOp.authenticated nodeEndpointId alice (.direct wan2))
  let sw := OWorld.new 2 [{}, {}]
  let sw := (sw.call_ 1 (EndpointOp.addPeer nodeEndpointId alice none)).call_ 0
    (EndpointOp.addPeer nodeEndpointId bob none)
  let sw := [sleeper, spare].foldl (init := sw) fun sw r =>
    (sw.call_ 1 (EndpointOp.addPeerRelay nodeEndpointId alice r)).call_ 0
      (EndpointOp.addPeerRelay nodeEndpointId bob r)
  let sw := direct sw
  let sw := direct { sw with now := start + Duration.seconds 5 }
  let (sw, _) := ({ sw with now := start + Duration.seconds 10 }).handleTimer 0
  let (sw, _) := sw.handleTimer 1
  let (sw, swOther) := sw.call 1 (NetOp.sharedRelays (β := ByteArray))
  let sw := sw.call_ 0 (EndpointOp.setPeerAddr nodeEndpointId bob wan2 false)
  let (sw, swConn) := sw.call 0 (NetOp.sharedRelays (β := ByteArray))
  -- Item 3a bonus: setPeerAddr after expiry (before the wake-up) still wakes the sleeping relay.
  let swExp := ({ sw with now := start + Duration.seconds 14 }).call_ 0 (EndpointOp.setPeerAddr nodeEndpointId bob wan2 false)
  let (_, swExpConn) := swExp.call 0 (NetOp.sharedRelays (β := ByteArray))
  -- Item 22a: setOnionRelaysWanted inside call reports sharedRelays on the next wake-up.
  let nw := (OWorld.new 1 [{}]).call_ 0 (NetOp.addSharedRelay (relay 0))
  let nw := { nw with events := #[] }
  let (nw, _) := nw.call 0 (NetOp.setOnionRelaysWanted (β := ByteArray) true)
  let nwWake := (nw.nodes[0]?).bind fun nd => L.latest nd.state
  let (nw, badNw) := nw.handleTimer 0
  let nwWakeAfter := (nw.nodes[0]?).bind fun nd => L.earliest nd.state
  let gotOnionEv := nw.events.contains (0, .sharedRelays #[relay 0] #[relay 0])
  -- Item 22a: removePeer closing a saturated blocked relay notifies other peers and sharedRelays.
  let cw := OWorld.new 1 [{}]
  let cw := (cw.call_ 0 (EndpointOp.addPeer nodeEndpointId bob none)).call_ 0 (EndpointOp.addPeerRelay nodeEndpointId bob (relay 0))
  let cw := (cw.call_ 0 (EndpointOp.addPeer nodeEndpointId carol none)).call_ 0 (EndpointOp.addPeerRelay nodeEndpointId carol (relay 0))
  let cw : OWorld := match cw.nodes[0]? with
    | none => cw
    | some nd =>
      let st := nd.state
      let np := match st.core.nodeEndpoint with
        | some p => some { p with relays := saturateRelay p.relays (relay 0).key }
        | none => none
      { cw with nodes := cw.nodes.setIfInBounds 0 { nd with state := { st with core := { st.core with nodeEndpoint := np } } } }
  let cw := { cw with events := #[] }
  let cw := cw.call_ 0 (EndpointOp.removePeer nodeEndpointId bob)
  let cwWake := (cw.nodes[0]?).bind fun nd => L.latest nd.state
  let (cw, badCw) := cw.handleTimer 0
  let gotCarolDrop := cw.events.contains (0, .nodePeerRoute carol none none)
  let gotSharedDrop := cw.events.contains (0, .sharedRelays #[] #[])
  -- Item 22a: authenticated on target peer emits no redundant route event for that peer.
  let tw := (OWorld.new 0 [{}]).call_ 0 (EndpointOp.addPeer nodeEndpointId bob (some wan1))
  let tw := { tw with events := #[] }
  let (tw, twRt) := tw.call 0 (EndpointOp.authenticated nodeEndpointId bob (.direct wan1))
  let (tw, _) := tw.handleTimer 0
  let noRedundant := !tw.events.any fun | (0, .nodePeerRoute ..) => true | _ => false
  -- Item 22a: fresh init with no changes has no immediate wake.
  let freshWake := ((OWorld.new 0 [{}]).nodes[0]?).bind fun nd => L.latest nd.state
  -- Item 22a: saturated removePeer in a group endpoint notifies other member and groupRelays.
  let (gcw, gm0?) := (OWorld.new 1 [{}]).mkMember 0
  let (gcw, gm1?) := gcw.mkMember 0
  let (gcw, gm2?) := gcw.mkMember 0
  let grpNotifyChecks := match gm0?, gm1?, gm2? with
    | some (bh0, mp0), some (_, mp1), some (_, mp2) =>
      let (gcw, p?) := gcw.call 0 (EndpointOp.openEndpoint bh0 mp0 groupEndpointParams)
      let pid : EndpointId .member := match p? with | some (id, _) => id | none => ⟨0⟩
      let gcw := (gcw.call_ 0 (EndpointOp.addPeer pid mp1 none)).call_ 0 (EndpointOp.addPeerRelay pid mp1 (relay 0))
      let gcw := (gcw.call_ 0 (EndpointOp.addPeer pid mp2 none)).call_ 0 (EndpointOp.addPeerRelay pid mp2 (relay 0))
      let gcw : OWorld := match gcw.nodes[0]? with
        | none => gcw
        | some nd =>
          let st := nd.state
          let gps := st.core.groupEndpoints.modify pid fun p =>
            { p with relays := saturateRelay p.relays (relay 0).key }
          let nd' := { nd with state := { st with core := { st.core with groupEndpoints := gps } } }
          { gcw with nodes := gcw.nodes.setIfInBounds 0 nd' }
      let gcw := { gcw with events := #[] }
      let gcw := gcw.call_ 0 (EndpointOp.removePeer pid mp1)
      let (gcw, badGcw) := gcw.handleTimer 0
      [ holds "22a group removePeer notifies other member"
          (gcw.events.contains (0, .groupPeerRoute pid mp2 none))
      , holds "22a group removePeer notifies groupRelays"
          (gcw.events.contains (0, .groupRelays pid #[]))
      , equal "22a group removePeer fire law clean" badGcw #[] ]
    | _, _, _ => [holds "22a group member keys" false]
  -- Item 18: relay keepalive window has early < wake and lets two relays share one wake-up.
  let ww := (World.new 2 1).client 0 (Relays.addRelay (relay 0))
  let ww := (ww.after 2000).client 0 (Relays.addRelay (relay 1))
  let wwEarly := (ww.clients[0]?).bind (·.relays.earliest)
  let wwWake := (ww.clients[0]?).bind (·.relays.latest)
  let wwFired := (ww.after 30000).tick
  let pingsOf (w : World) (s : Nat) : Nat :=
    match w.servers[s]? with | some (some srv) => srv.pingsSeen | _ => 0
  let wwEarlyAfter := (wwFired.clients[0]?).bind (·.relays.earliest)
  [ equal "2 dead relays unassigned from peer" w6PeerSlots 3
  , equal "18 relay keepalive earliest < latest"
      (wwEarly, wwWake) (some (start + Duration.seconds 27), some (start + Duration.seconds 30))
  , equal "18 two relays share one keepalive wake"
      (pingsOf wwFired 0, pingsOf wwFired 1) (2, 2)
  , equal "18 shared relay wake fire law clean" wwFired.violations #[]
  , holds "18 relay early advances past 30s"
      (wwEarlyAfter.all (start + Duration.seconds 30 < ·))
  , equal "2 dead relays erased from endpoint" w6EndpointSlots 3
  , holds "2 new relay accepted after 6 dead" w6Added
  , equal "2 endpoint cap freed after dead relays"
      ((capConn.getD #[]).map fun (n : NodeInfo ByteArray) => n.addr.port) #[2]
  , equal "3a active route kept on wan2" rtWan2 (some (some .udp))
  , equal "3a active route kept on lan1" rtLan1 (some (some .udp))
  , equal "3a active route kept on replace=true" rtForce (some (some .udp))
  , equal "3a active addr not overwritten" addrKept (some (some wan1))
  , equal "3a send stays on active addr" sentAddr (some wan1)
  , equal "3a stale addr updates to lan1" staleLan (some (some lan1))
  , equal "3a stale lan1 replaced with replace=true" staleWan (some (some wan2))
  , equal "3a active setPeerAddr keeps relay asleep" swConn (some #[spare])
  , equal "both friends stay connected to the same relay" swOther (some #[spare])
  , equal "3a expired setPeerAddr wakes relay" ((swExpConn.getD #[]).size) 2
  , equal "22a setOnionRelaysWanted schedules wake" nwWake (some start)
  , holds "22a setOnionRelaysWanted emits sharedRelays" gotOnionEv
  , equal "22a setOnionRelaysWanted fire law clean" badNw #[]
  , holds "22a notify does not re-arm" (nwWakeAfter.all (start < ·))
  , equal "22a saturated removePeer schedules wake" cwWake (some start)
  , holds "22a saturated removePeer notifies other peer" gotCarolDrop
  , holds "22a saturated removePeer notifies sharedRelays" gotSharedDrop
  , equal "22a saturated removePeer fire law clean" badCw #[]
  , equal "22a authenticated returns route" twRt (some (some .udp))
  , holds "22a authenticated emits no redundant route" noRedundant
  , equal "22a fresh init has no wake" freshWake none ]
  ++ grpAddrChecks
  ++ grpNotifyChecks

def routingPolicyChecks : List Check :=
  -- Let a peer name many relays. None of them exists.
  let name (w : World) (ns : List Nat) : World :=
    ns.foldl (init := w) fun w n => w.client 0 (Relays.addPeerRelay bob (relay n))
  let named := name ((World.new 0 1).reach 0 bob []) (List.range 50)
  let namedLater := name { named with now := named.now + newRelaysInterval } (List.range' 50 50)
  let L := Overlay.layer ByteArray Sec
  let wan1 := addr4 5 5 5 10
  let carol : PublicKey ByteArray .node := (key 2).publicKey
  let r0 := relay 0
  let p95 : ByteArray := .mk (Array.replicate 95 1)
  let p96 : ByteArray := .mk (Array.replicate 96 2)
  let latestOf (w : OWorld) (i : Nat) : Option Time :=
    (w.nodes[i]?).bind fun nd => L.latest nd.state
  let earliestOf (w : OWorld) (i : Nat) : Option Time :=
    (w.nodes[i]?).bind fun nd => L.earliest nd.state
  let probeReadyOf (w : OWorld) (i : Nat) (peer : PublicKey ByteArray .node) : Option Time :=
    match w.nodes[i]? with
    | none => none
    | some nd =>
      match nd.state.core.nodeEndpoint with
      | none => none
      | some p => (p.peers.get? peer).bind (·.probeReadyAt)
  let isSleeping (w : World) (c : Nat) (rk : PublicKey ByteArray .node) : Bool :=
    ((w.clients[c]?).bind fun cl => cl.relays.relays.get? rk).any fun e =>
      e.state matches .sleeping
  let settleAtOf (w : World) (c : Nat) (rk : PublicKey ByteArray .node) : Option Time :=
    ((w.clients[c]?).bind fun cl => cl.relays.relays.get? rk).bind fun e =>
      match e.state with
      | .active a => a.settleAt
      | _ => none
  let nodeRelaySleeping (w : OWorld) (i : Nat) (rk : PublicKey ByteArray .node) : Bool :=
    match w.nodes[i]? with
    | none => false
    | some nd =>
      match nd.state.core.nodeEndpoint with
      | none => false
      | some p => (p.relays.relays.get? rk).any fun e => e.state matches .sleeping
  -- Item 29a. If we have no relay, we send one 95 B .data probe. The next probe waits 4 s for room.
  let pw := (OWorld.new 0 [{}]).call_ 0 (EndpointOp.addPeer nodeEndpointId bob (some wan1))
  let (pw1, sr1) := pw.call 0 (EndpointOp.send nodeEndpointId bob .data p95)
  let (pw2, sr2) := ({ pw1 with now := start + Duration.seconds 1 }).call 0
    (EndpointOp.send nodeEndpointId bob .data p95)
  let (pwEarly, badEarly) :=
    ({ pw2 with now := start + Duration.millis 3999, events := #[] }).handleTimer 0
  let (pwDue, badDue) :=
    ({ pwEarly with now := start + Duration.seconds 4, events := #[] }).handleTimer 0
  let (pw3, sr3) := pwDue.call 0 (EndpointOp.send nodeEndpointId bob .data p95)
  -- Item 29b: a 96 B .data packet without a relay stays unsent and never arms probeReady.
  let (pb0, srBig0) := pw.call 0 (EndpointOp.send nodeEndpointId bob .data p96)
  let (pb1, srBig1) := ({ pw1 with now := start + Duration.seconds 1 }).call 0
    (EndpointOp.send nodeEndpointId bob .data p96)
  let (pbDue, badPb) :=
    ({ pb1 with now := start + Duration.seconds 4, events := #[] }).handleTimer 0
  -- Item 29c: .setup still sends on an unauthenticated direct address and shifts probeReadyAt.
  let (ps0, srSet0) := pw.call 0 (EndpointOp.send nodeEndpointId bob .setup p96)
  let (ps1, srSet1) := ({ pw2 with now := start + Duration.seconds 2 }).call 0
    (EndpointOp.send nodeEndpointId bob .setup p96)
  let (ps4, _) := ({ ps1 with now := start + Duration.seconds 4, events := #[] }).handleTimer 0
  let (ps6, badPs6) := ({ ps4 with now := start + Duration.seconds 6, events := #[] }).handleTimer 0
  -- Item 29: authDirect clears probeReadyAt, and a stale address enforces the 95 B probe cap again.
  let pa := ({ pw2 with now := start + Duration.seconds 2 }).call_ 0
    (EndpointOp.authenticated nodeEndpointId bob (.direct wan1))
  let (pa4, _) := ({ pa with now := start + Duration.seconds 4, events := #[] }).handleTimer 0
  let (paStale, srStaleBig) := ({ pa4 with now := start + Duration.seconds 10 }).call 0
    (EndpointOp.send nodeEndpointId bob .data p96)
  let (_, srStaleOk) := paStale.call 0 (EndpointOp.send nodeEndpointId bob .data p95)
  -- Item 31a: an offline registered awake peer does not stop a relay from sleeping.
  let w0 := ((World.new 1 3).reach 0 bob [0]).reach 1 alice [0]
  let w0 := w0.reach 0 carol [0]
  let bobOnline := ((w0.clients[0]?).map (·.relays.onlineRelays bob)).getD 0
  let carolOnline := ((w0.clients[0]?).map (·.relays.onlineRelays carol)).getD 99
  let carolRegistered := ((w0.clients[0]?).map (·.relays.canReach carol)).getD false
  let w0 := w0.client 0 (Relays.setPeerAsleep bob true)
  let wBefore := (w0.after 9999).tick
  let wSlept := (wBefore.after 10000).tick
  let carolStillTied :=
    ((wSlept.clients[0]?).bind fun cl => cl.relays.peers.get? carol).any
      (·.relays.contains r0.key)
  -- Item 31b: repeated Relays.send for offline carol causes no redial loop.
  let connAtSleep := wSlept.connects.size
  let (wR1, rs1, wk1) := wSlept.stepClient 0 (Relays.send carol hello)
  let wR1 := ((wR1.pump wk1).after 11000).tick
  let (wR2, rs2, wk2) := wR1.stepClient 0 (Relays.send carol again)
  let wR2 := ((wR2.pump wk2).after 15000).tick
  let (wR3, rs3, wk3) := wR2.stepClient 0 (Relays.send carol hello)
  let wR3 := (wR3.pump wk3).tick
  -- Item 31c: re-calling assign or addPeerRelay for asleep bob does not wake the relay.
  let (wAT, retAT, wkAT) := wSlept.stepClient 0 (Relays.assign bob r0.key)
  let wAT := wAT.pump wkAT
  let (wAA, retAA, wkAA) := wAT.stepClient 0 (Relays.addPeerRelay bob r0)
  let wAA := wAA.pump wkAA
  let aliceConnsBefore := (wAA.connects.filter (·.1 == 0)).size
  -- Item 31c: re-calling addPeerRelay for awake assigned carol wakes the relay and returns false.
  let (wWA, retWA, wkWA) := wAA.stepClient 0 (Relays.addPeerRelay carol r0)
  let wakeConnsAdd := (wWA.connects.filter (·.1 == 0)).size - aliceConnsBefore
  let wWA := wWA.pump wkWA
  let wWATalk := { (wWA.reach 2 alice [0]) with events := #[] }
  let wWATalk := (wWATalk.send 0 carol hello).send 2 alice again
  let wWAStay := (wWATalk.after 20000).tick
  -- Item 31c: re-calling assign for awake assigned carol also wakes the relay and returns false.
  let (wWT, retWT, wkWT) := wAA.stepClient 0 (Relays.assign carol r0.key)
  let wakeConnsAssign := (wWT.connects.filter (·.1 == 0)).size - aliceConnsBefore
  let wWT := wWT.pump wkWT
  let wWTTalk := { (wWT.reach 2 alice [0]) with events := #[] }
  let wWTTalk := (wWTTalk.send 0 carol hello).send 2 alice again
  -- Item 31b/c via Overlay: EndpointOp.send (.setup and .data) never redials; addPeerRelay wakes.
  let (spare, sleeper) := spareAndSleeper
  let owS := OWorld.new 2 [{}, {}, {}]
  let owS := (owS.call_ 1 (EndpointOp.addPeer nodeEndpointId alice none)).call_ 0
    (EndpointOp.addPeer nodeEndpointId bob none)
  let owS := [sleeper, spare].foldl (init := owS) fun w r =>
    (w.call_ 1 (EndpointOp.addPeerRelay nodeEndpointId alice r)).call_ 0
      (EndpointOp.addPeerRelay nodeEndpointId bob r)
  let owS := (owS.call_ 0 (EndpointOp.addPeer nodeEndpointId carol none)).call_ 0
    (EndpointOp.addPeerRelay nodeEndpointId carol sleeper)
  let owS := owS.call_ 0 (EndpointOp.authenticated nodeEndpointId bob (.direct wan1))
  let owS := ({ owS with now := start + Duration.seconds 5 }).call_ 0
    (EndpointOp.authenticated nodeEndpointId bob (.direct wan1))
  let (owS, badOwS) := ({ owS with now := start + Duration.seconds 10 }).handleTimer 0
  let owConns := owS.connects.size
  let (owR, os1) := owS.call 0 (EndpointOp.send nodeEndpointId carol .setup hello)
  let (owR, od1) := owR.call 0 (EndpointOp.send nodeEndpointId carol .data hello)
  let (owR, _) := ({ owR with now := start + Duration.seconds 11 }).handleTimer 0
  let (owR, os2) := owR.call 0 (EndpointOp.send nodeEndpointId carol .setup again)
  let (owR, od2) := owR.call 0 (EndpointOp.send nodeEndpointId carol .data again)
  let (owR, badOwR) := ({ owR with now := start + Duration.seconds 12 }).handleTimer 0
  let (owAsleep, owRetBob) := owR.call 0 (EndpointOp.addPeerRelay nodeEndpointId bob sleeper)
  let owAliceBefore := (owAsleep.connects.filter (·.1 == 0)).size
  let (owWake, owRetCarol) := owAsleep.call 0 (EndpointOp.addPeerRelay nodeEndpointId carol sleeper)
  let owAliceDelta := (owWake.connects.filter (·.1 == 0)).size - owAliceBefore
  let owTalk := (owWake.call_ 2 (EndpointOp.addPeer nodeEndpointId alice none)).call_ 2
    (EndpointOp.addPeerRelay nodeEndpointId alice sleeper)
  let owTalk := { owTalk with events := #[] }
  let owTalk := owTalk.call_ 0 (EndpointOp.send nodeEndpointId carol .data hello)
  let owTalk := owTalk.call_ 2 (EndpointOp.send nodeEndpointId alice .data again)
  -- Item 31d: an already-asleep peer coming online after the grace period arms settle and sleeps.
  let wLate0 := ((World.new 1 2).reach 0 bob [0]).client 0 (Relays.setPeerAsleep bob true)
  let wGraceOn := (wLate0.after 5000).reach 1 alice [0]
  let wGraceTick := wGraceOn.tick
  let wLate := (wLate0.after 10000).tick
  let wLateOn := (wLate.after 12000).reach 1 alice [0]
  let wLateBobOnline := ((wLateOn.clients[0]?).map (·.relays.onlineRelays bob)).getD 0
  let wLateSlept := wLateOn.tick
  -- We listen on the relay before it goes to sleep.
  let wListen := (wGraceOn.after 9000).client 0 (Relays.listenOn r0)
  let wListening := (wListen.after 10_000).tick
  let wMix := (((World.new 1 3).reach 0 bob [0]).reach 0 carol [0]).reach 2 alice [0]
  let wMix := (wMix.client 0 (Relays.setPeerAsleep bob true)).after 10000 |>.tick
  let wMixOn := (wMix.after 12000).reach 1 alice [0]
  let wMixTick := wMixOn.tick
  [ equal "we try six new relays of a peer in a second, however many it names"
      (named.connects.size, namedLater.connects.size) (6, 12)
  , equal "29a first 95 B probe sends" (sr1, pw1.udpSends.size) (some { direct := true }, 1)
  , equal "29a first probe leaves probeReady clear" (probeReadyOf pw1 0 bob) none
  , equal "29a second 95 B probe within 4 s unsent" (sr2, pw2.udpSends.size) (some {}, 1)
  , equal "29a throttled probe arms probeReady"
      (probeReadyOf pw2 0 bob, latestOf pw2 0)
      (some (start + Duration.seconds 4), some (start + Duration.seconds 4))
  , holds "29a no nodePeerWritable before 4 s"
      (!pwEarly.events.contains (0, .nodePeerWritable bob) && badEarly.isEmpty)
  , holds "29a nodePeerWritable emitted at 4 s" (pwDue.events.contains (0, .nodePeerWritable bob))
  , equal "29a probeReady cleared and fire law clean" (probeReadyOf pwDue 0 bob, badDue) (none, #[])
  , holds "29a early advances past 4 s" ((earliestOf pwDue 0).all (start + Duration.seconds 4 < ·))
  , equal "29a 95 B probe sends again at 4 s" (sr3, pw3.udpSends.size) (some { direct := true }, 2)
  , equal "29b 96 B unsent when probe due"
      (srBig0, pb0.udpSends.size, probeReadyOf pb0 0 bob) (some {}, 0, none)
  , equal "29b 96 B unsent and unarmed within 4 s"
      (srBig1, pb1.udpSends.size, probeReadyOf pb1 0 bob, latestOf pb1 0) (some {}, 1, none, none)
  , holds "29b 96 B emits no nodePeerWritable at 4 s"
      (!pbDue.events.contains (0, .nodePeerWritable bob) && badPb.isEmpty)
  , equal "29c setup sends on unauthenticated addr"
      (srSet0, ps0.udpSends.size) (some { direct := true }, 1)
  , equal "29c setup within 4 s sends and shifts probeReady"
      (srSet1, probeReadyOf ps1 0 bob) (some { direct := true }, some (start + Duration.seconds 6))
  , holds "29c shifted probeReady fires at 6 s only"
      (!ps4.events.contains (0, .nodePeerWritable bob)
        && ps6.events.contains (0, .nodePeerWritable bob)
        && badPs6.isEmpty)
  , holds "29 authDirect clears probeReady"
      (probeReadyOf pa 0 bob == none && !pa4.events.contains (0, .nodePeerWritable bob))
  , equal "29 stale direct enforces 95 B probe cap"
      (srStaleBig, srStaleOk) (some {}, some { direct := true })
  , holds "31a bob online and carol registered only"
      (bobOnline == 1 && carolOnline == 0 && carolRegistered)
  , equal "31a relay stays open before settleTime" (wBefore.connectedTo 0) #[0]
  , holds "31a relay sleeps despite offline awake peer"
      (wSlept.connectedTo 0 == #[] && isSleeping wSlept 0 r0.key && carolStillTied)
  , equal "31a sleep fire law clean" wSlept.violations #[]
  , equal "31b Relays.send retries stay unsent" (rs1, rs2, rs3) (some {}, some {}, some {})
  , holds "31b Relays.send retries do not redial"
      (wR3.connects.size == connAtSleep && isSleeping wR3 0 r0.key && wR3.violations.isEmpty)
  , holds "31c asleep peer tie and addPeerRelay keep relay asleep"
      (retAT == some false && retAA == some false
        && wAA.connects.size == connAtSleep && isSleeping wAA 0 r0.key)
  , holds "31c addPeerRelay wakes relay for awake assigned peer"
      (retWA == some false && wakeConnsAdd == 1
        && wWA.connectedTo 0 == #[0] && !isSleeping wWA 0 r0.key)
  , holds "31c data flows both ways after addPeerRelay wake"
      ((wWATalk.eventsOf 2).contains (.data alice hello)
        && (wWATalk.eventsOf 0).contains (.data carol again))
  , equal "31c online awake peer keeps relay awake" (wWAStay.connectedTo 0) #[0]
  , holds "31c assign wakes relay for awake assigned peer"
      (retWT == some false && wakeConnsAssign == 1
        && wWT.connectedTo 0 == #[0] && !isSleeping wWT 0 r0.key)
  , holds "31c data flows both ways after assign wake"
      ((wWTTalk.eventsOf 2).contains (.data alice hello)
        && (wWTTalk.eventsOf 0).contains (.data carol again))
  , holds "31b overlay relay sleeps with offline carol"
      (nodeRelaySleeping owS 0 sleeper.key && badOwS.isEmpty)
  , equal "31b EndpointOp.send retries stay unsent"
      (os1, od1, os2, od2) (some {}, some {}, some {}, some {})
  , holds "31b EndpointOp.send retries do not redial"
      (owR.connects.size == owConns && nodeRelaySleeping owR 0 sleeper.key && badOwR.isEmpty)
  , holds "31c overlay asleep addPeerRelay keeps relay asleep"
      (owRetBob == some false && owAsleep.connects.size == owConns
        && nodeRelaySleeping owAsleep 0 sleeper.key)
  , holds "31c overlay awake addPeerRelay wakes and routes both ways"
      (owRetCarol == some false && owAliceDelta == 1 && !nodeRelaySleeping owWake 0 sleeper.key
        && owTalk.events.contains (2, .nodeRelayed (.relay sleeper.key alice) hello)
        && owTalk.events.contains (0, .nodeRelayed (.relay sleeper.key carol) again))
  , holds "31d offline asleep peer stays open with cleared settle"
      (wLate.connectedTo 0 == #[0] && settleAtOf wLate 0 r0.key == none)
  , equal "31d asleep peer coming online arms settle"
      (wLateBobOnline, settleAtOf wLateOn 0 r0.key)
      (1, some (start + Duration.seconds 12))
  , holds "31d relay sleeps once asleep peer comes online"
      (wLateSlept.connectedTo 0 == #[] && isSleeping wLateSlept 0 r0.key
        && wLateSlept.violations.isEmpty)
  , equal "31d asleep peer online during grace keeps settleTime"
      (settleAtOf wGraceOn 0 r0.key, wGraceTick.connectedTo 0)
      (some (start + Duration.seconds 10), #[0])
  , equal "31d a relay that we listen on stays awake for 30 s"
      ((wGraceOn.after 10_000).tick.connectedTo 0, wListening.connectedTo 0, settleAtOf wListening 0 r0.key,
        wListening.violations.size)
      (#[], #[0], some (start + Duration.seconds 39), 0)
  , holds "31d asleep peer online beside awake peer stays open"
      (settleAtOf wMixOn 0 r0.key == none && wMixTick.connectedTo 0 == #[0]
        && wMixTick.violations.isEmpty)
  , holds "preferring a relay that the peer doesn't have any more wakes its relays"
      (let w := ((World.new 1 2).reach 0 bob [0]).client 0 (Relays.setPeerAsleep bob true)
       let w := w.client 0 (Relays.prefer bob (relay 1).key)
       ((w.clients[0]?).bind fun cl => cl.relays.peers.get? bob).any (!·.asleep)) ]

def endpointAndOverlayChecks : List Check :=
  let L := Overlay.layer ByteArray Sec
  let lan1 := addr4 192 168 1 10
  let lan2 := addr4 192 168 1 11
  let wan1 := addr4 5 5 5 10
  let v6 := addr6 10
  -- 1. Dual-stack priority, LAN v4 replacement, peerAddr, byAddr safe erasure, inactive direct
  -- probe.
  let ow := OWorld.new 6 [{}, {}]
  let carol : PublicKey ByteArray .node := (key 2).publicKey
  let ow := ow.call_ 0 (EndpointOp.addPeer nodeEndpointId bob (some lan1))
  let ow := ow.call_ 0 (EndpointOp.setPeerAddr nodeEndpointId bob wan1 false)
  let (ow, keptLan) := ow.call 0 (EndpointOp.peerAddr nodeEndpointId bob)
  let ow := ow.call_ 0 (EndpointOp.setPeerAddr nodeEndpointId bob lan2 false)
  let (ow, replacedLan) := ow.call 0 (EndpointOp.peerAddr nodeEndpointId bob)
  let ow := ow.call_ 0 (EndpointOp.setPeerAddr nodeEndpointId bob v6 false)
  let (ow, preferV4) := ow.call 0 (EndpointOp.peerAddr nodeEndpointId bob)
  -- Inactive direct with no relay sends a size-eligible .data probe (stale LAN v4 beats stale v6).
  let (ow, sentInactive) := ow.call 0 (EndpointOp.send nodeEndpointId bob .data hello)
  let sentToStaleLan := ow.udpSends.back?.map (·.2.1)
  -- Authenticate v6: recent v6 beats stale LAN v4.
  let (ow, rtV6) := ow.call 0 (EndpointOp.authenticated nodeEndpointId bob (.direct v6))
  let ow := ow.call_ 0 (EndpointOp.send nodeEndpointId bob .data hello)
  let sentToRecentV6 := ow.udpSends.back?.map (·.2.1)
  -- Authenticate lan2: recent LAN v4 beats recent v6.
  let ow := ow.call_ 0 (EndpointOp.authenticated nodeEndpointId bob (.direct lan2))
  let ow := ow.call_ 0 (EndpointOp.send nodeEndpointId bob .data hello)
  let sentToRecentLan := ow.udpSends.back?.map (·.2.1)
  -- Authenticated WAN v4 replaces LAN v4; recent v6 beats recent WAN v4.
  let ow := ow.call_ 0 (EndpointOp.authenticated nodeEndpointId bob (.direct wan1))
  let ow := ow.call_ 0 (EndpointOp.send nodeEndpointId bob .data hello)
  let sentV6OverWan := ow.udpSends.back?.map (·.2.1)
  -- byAddr: unauthenticated carol cannot overwrite bob. Authenticated carol can, and survives bob
  -- removal.
  let ow := ow.call_ 0 (EndpointOp.addPeer nodeEndpointId carol (some wan1))
  let ow := ow.call_ 0 (EndpointOp.setPeerAddr nodeEndpointId carol wan1 true)
  let ow := ({ ow with events := #[] }).handleEvent 0 (.datagram wan1 (.mk #[PacketType.cryptoData, 8]))
  let keptBobGuess := ow.events.any fun
    | (0, .datagram .session _ _ (some k) _) => k == bob
    | _ => false
  let ow := ow.call_ 0 (EndpointOp.authenticated nodeEndpointId carol (.direct wan1))
  let ow := ow.call_ 0 (EndpointOp.removePeer nodeEndpointId bob)
  let ow := ({ ow with events := #[] }).handleEvent 0 (.datagram wan1 (.mk #[PacketType.cryptoData, 9]))
  let guessCarol := ow.events.any fun
    | (0, .datagram .session _ _ (some k) _) => k == carol
    | _ => false
  -- 2. OOB assigned flag, authenticated on .oob assigning relay, streamWritable, auto sleep & wake
  -- on directExpiry.
  let rw := OWorld.new 4 [{}, {}]
  let rw := rw.call_ 1 (NetOp.addSharedRelay (relay 0))
  let rw := rw.call_ 1 (EndpointOp.addPeer nodeEndpointId alice none)
  let rw := rw.call_ 0 (EndpointOp.addPeer nodeEndpointId bob none)
  let rw := rw.call_ 0 (EndpointOp.addPeerRelay nodeEndpointId bob (relay 0))
  let rw := rw.call_ 0 (EndpointOp.send nodeEndpointId bob .setup hello)
  let gotUnassignedOob := rw.events.contains (1, .nodeRelayed (.oob (relay 0).key alice false) hello)
  let rw := rw.call_ 1 (EndpointOp.authenticated nodeEndpointId alice (.oob (relay 0).key alice false))
  -- Now both are assigned: sendOn .oob should report assigned = true, and .send should use .relay!
  let rw := rw.call_ 0 (EndpointOp.sendOn nodeEndpointId (.oob (relay 0).key bob false) again)
  let gotTiedOob := rw.events.contains (1, .nodeRelayed (.oob (relay 0).key alice true) again)
  let rw := rw.call_ 0 (EndpointOp.send nodeEndpointId bob .data again)
  let gotRouted := rw.events.contains (1, .nodeRelayed (.relay (relay 0).key alice) again)
  -- streamWritable on node 0's stream.
  let s0? := (rw.wires.find? fun (i, _, _) => i == 0).map (·.2.1)
  let (roomOk, fullOk) := match s0? with
    | none => (false, false)
    | some s0 =>
      let rw0 := { rw with events := #[] }.handleEvent 0 (.streamWritable s0 true) -- already writable: no event
      let noSpurious := !rw0.events.contains (0, .nodePeerWritable bob)
      let rw1 := rw0.handleEvent 0 (.streamWritable s0 false)
      let (rw1, sr) := rw1.call 0 (EndpointOp.send nodeEndpointId bob .data hello)
      let rw2 := rw1.handleEvent 0 (.streamWritable s0 true)
      (noSpurious && rw2.events.contains (0, .nodePeerWritable bob), sr == some ({ relayFull := true } : SentRoutes))
  -- The only relay of a friend doesn't sleep while direct is active (past 10s settleTime).
  let rwD := rw.call_ 0 (EndpointOp.authenticated nodeEndpointId bob (.direct wan1))
  let rwD := { rwD with now := start + Duration.seconds 5 }
  let rwD := rwD.call_ 0 (EndpointOp.authenticated nodeEndpointId bob (.direct wan1))
  let rwD := { rwD with now := start + Duration.seconds 10 }
  let (rwD, badD1) := rwD.handleTimer 0
  let (rwD, connSlept) := rwD.call 0 (NetOp.sharedRelays (β := ByteArray))
  -- The peer doesn't acknowledge our packets. We last heard from it at 5 seconds.
  let relaysAfterSilence (seconds : Nat) : Option (Array (NodeInfo ByteArray)) × Bool :=
    let silent := { rwD with now := start + Duration.seconds seconds, events := #[] }
    let (silent, _) := silent.call 0 (EndpointOp.peerSilent nodeEndpointId bob)
    let isRelayed := (silent.handleTimer 0).1.events.any fun
      | (0, .nodePeerRoute p (some .tcp) _) => p == bob
      | _ => false
    ((silent.call 0 (NetOp.sharedRelays (β := ByteArray))).2, isRelayed)
  let rwD := { rwD with now := start + Duration.seconds 13 } -- 5 + 8 = 13s directExpiry
  let (rwD, badD2) := rwD.handleTimer 0
  let (rwD, connWoken) := rwD.call 0 (NetOp.sharedRelays (β := ByteArray))
  let gotExpiryRoute := rwD.events.any fun
    | (0, .nodePeerRoute p (some .tcp) _) => p == bob
    | _ => false
  -- 3. Group endpoints: monotonic IDs, lendRelays filtering, alternateSetup, groupPeerWritable,
  -- closeEndpoint, stop, counts.
  let gw := OWorld.new 5 [{}, {}]
  let (gw, m0?) := gw.mkMember 0
  let (gw, m1?) := gw.mkMember 1
  let (gw, m2?) := gw.mkMember 0
  let groupChecks := match m0?, m1?, m2? with
    | some (bh0, mp0), some (bh1, mp1), some (_, mp2) =>
      let (gw, p1?) := gw.call 0 (EndpointOp.openEndpoint bh0 mp0 groupEndpointParams)
      let pid1 : EndpointId .member := (p1?.map (·.1)).getD ⟨0⟩
      let gw := gw.call_ 0 (EndpointOp.closeEndpoint (β := ByteArray) pid1)
      let (gw, p2?) := gw.call 0 (EndpointOp.openEndpoint bh0 mp0 groupEndpointParams)
      let pid2 : EndpointId .member := (p2?.map (·.1)).getD ⟨0⟩
      -- Seed group endpoint with relay 0 and relay 1, then connect node endpoint to 0, 1, 2 (in
      -- order).
      -- lendRelays must skip 0 and 1 and lend relay 2!
      let gw := gw.call_ 0 (EndpointOp.addPeer pid2 mp1 (some wan1))
      let gw := gw.call_ 0 (EndpointOp.setPeerAddr pid2 mp1 lan1 false)
      let (gw, gKept) := gw.call 0 (EndpointOp.peerAddr pid2 mp1)
      let gw := gw.call_ 0 (EndpointOp.setPeerAddr pid2 mp1 lan1 true)
      let (gw, gReplaced) := gw.call 0 (EndpointOp.peerAddr pid2 mp1)
      let gw := gw.call_ 0 (EndpointOp.addPeerRelay pid2 mp1 (relay 0))
      let gw := gw.call_ 0 (EndpointOp.addPeerRelay pid2 mp1 (relay 1))
      let gw := gw.call_ 0 (NetOp.addSharedRelay (relay 0))
      let gw := gw.call_ 0 (NetOp.addSharedRelay (relay 1))
      let gw := gw.call_ 0 (NetOp.addSharedRelay (relay 2))
      let (gw, gRelays) := gw.call 0 (EndpointOp.endpointRelays (β := ByteArray) pid2)
      -- Connect member 1 on relays 0 and 1 so both routes are online.
      let (gw, q1?) := gw.call 1 (EndpointOp.openEndpoint bh1 mp1 groupEndpointParams)
      let qid1 : EndpointId .member := (q1?.map (·.1)).getD ⟨0⟩
      let gw := gw.call_ 1 (EndpointOp.addPeer qid1 mp0 none)
      let gw := gw.call_ 1 (EndpointOp.addPeerRelay qid1 mp0 (relay 0))
      let gw := gw.call_ 1 (EndpointOp.addPeerRelay qid1 mp0 (relay 1))
      -- Authenticate direct on pid2, then send .setup: alternates UDP and one online relay.
      let relayedTo (w : OWorld) (dst : Nat) (payload : ByteArray) :
          Array (PublicKey ByteArray .node) :=
        w.events.filterMap fun
          | (i, .groupRelayed _ (.relay r _) d) => if i == dst && d == payload then some r else none
          | (i, .groupRelayed _ (.oob r _ _) d) => if i == dst && d == payload then some r else none
          | _ => none
      let mp1Online := match gw.nodes[0]? with
        | none => 0
        | some nd =>
          match nd.state.core.groupEndpoints.get? pid2 with
          | none => 0
          | some p => p.relays.onlineRelays mp1
      let gw := gw.call_ 0 (EndpointOp.authenticated pid2 mp1 (.direct lan1))
      let (gw, srSetup1) := ({ gw with events := #[], udpSends := #[] }).call 0
        (EndpointOp.send pid2 mp1 .setup hello)
      let (udp1, rel1) := (gw.udpSends.size, (relayedTo gw 1 hello).size)
      let (gw, srSetup2) := ({ gw with events := #[], udpSends := #[] }).call 0
        (EndpointOp.send pid2 mp1 .setup hello)
      let (udp2, rel2) := (gw.udpSends.size, (relayedTo gw 1 hello).size)
      let (gw, srSetup3) := ({ gw with events := #[], udpSends := #[] }).call 0
        (EndpointOp.send pid2 mp1 .setup hello)
      let (udp3, rel3) := (gw.udpSends.size, (relayedTo gw 1 hello).size)
      -- Fallback to relay when no UDP address exists (qid1 knows mp0 only via relays 0 and 1).
      let (gwNoUdp1, srNoUdp1) := ({ gw with events := #[], udpSends := #[] }).call 1
        (EndpointOp.send qid1 mp0 .setup again)
      let (gwNoUdp2, srNoUdp2) := ({ gwNoUdp1 with events := #[], udpSends := #[] }).call 1
        (EndpointOp.send qid1 mp0 .setup again)
      -- Fallback to UDP when no relay can reach (mp2 has only a UDP address).
      let gwNoRel := gw.call_ 0 (EndpointOp.addPeer pid2 mp2 (some wan1))
      let (gwNoRel1, srNoRel1) := ({ gwNoRel with events := #[], udpSends := #[] }).call 0
        (EndpointOp.send pid2 mp2 .setup again)
      let (gwNoRel2, srNoRel2) := ({ gwNoRel1 with events := #[], udpSends := #[] }).call 0
        (EndpointOp.send pid2 mp2 .setup again)
      -- Data takes the direct route as long as it works. After that, it only takes relays if there
      -- are any, and we knock at the address once a second.
      let later (w : OWorld) (ms : Nat) (peer : PublicKey ByteArray .member) :
          OWorld × Option SentRoutes :=
        ({ w with now := w.now + Duration.millis ms, events := #[], udpSends := #[] }).call 0
          (EndpointOp.send pid2 peer .data hello)
      let (gwDirect, srDirect) := later gw 15_000 mp1
      let (gwKnock, srKnock) := later gw 16_000 mp1
      let srKnocks := [srKnock, (later gwKnock 900 mp1).2, (later gwKnock 1000 mp1).2]
      let (gwAlone, srAlone) := later gwNoRel 0 mp2
      -- groupPeerWritable on group stream.
      let gStream? := (gw.nodes[0]?).bind fun nd =>
        nd.state.core.streamOwner.foldl (init := none) fun acc s owner =>
          if acc.isSome then acc else if owner == some pid2 then some s else none
      let gRoomOk := match gStream? with
        | none => false
        | some gs =>
          let gw' := (gw.handleEvent 0 (.streamWritable gs false)).handleEvent 0 (.streamWritable gs true)
          gw'.events.contains (0, .groupPeerWritable pid2 mp1)
      -- Counts survive closeEndpoint, and stop closes all remaining outgoing streams.
      let dataCountBefore := ((gw.nodes[0]?).bind fun nd => (L.counts nd.state)[firstConnectionId]?).map (·.packets) |>.getD 0
      let gwClosed := gw.call_ 0 (EndpointOp.closeEndpoint (β := ByteArray) pid2)
      let dataCountAfter := ((gwClosed.nodes[0]?).bind fun nd => (L.counts nd.state)[firstConnectionId]?).map (·.packets) |>.getD 0
      let stopClosedAll := match gw.nodes[0]? with
        | none => false
        | some nd =>
          let openCount := nd.state.core.streamOwner.size
          let (_, st', outs, _, _) := Handler.run collectIo L.stop nd.state #[] (mkCtx start 999 nd.keys)
          let closedCount := (outs.filter fun | .close _ => true | _ => false).size
          openCount > 0 && closedCount == openCount && st'.core.streamOwner.isEmpty
      [ holds "openEndpoint IDs monotonic" (pid1.id < pid2.id)
      , equal "group endpoint replace=false keeps addr" gKept (some (some wan1))
      , equal "group endpoint replace=true overwrites" gReplaced (some (some lan1))
      , equal "lendRelays filters existing relays" ((gRelays.getD #[]).size) 3
      , holds "lendRelays added relay 2" ((gRelays.getD #[]).any (·.key == (relay 2).key))
      , equal "alternateSetup has two online relays" mp1Online 2
      , equal "alternateSetup even sends UDP only"
          (srSetup1, udp1, rel1) (some { direct := true }, 1, 0)
      , equal "alternateSetup odd sends to one online relay"
          (srSetup2, udp2, rel2) (some { relay := true }, 0, 1)
      , equal "alternateSetup third sends UDP only"
          (srSetup3, udp3, rel3) (some { direct := true }, 1, 0)
      , equal "alternateSetup falls back to relay without UDP"
          (srNoUdp1, gwNoUdp1.udpSends.size, (relayedTo gwNoUdp1 0 again).size,
            srNoUdp2, gwNoUdp2.udpSends.size, (relayedTo gwNoUdp2 0 again).size)
          (some { relay := true }, 0, 1, some { relay := true }, 0, 1)
      , equal "alternateSetup falls back to UDP without relay"
          (srNoRel1, gwNoRel1.udpSends.size, srNoRel2, gwNoRel2.udpSends.size)
          (some { direct := true }, 1, some { direct := true }, 1)
      , equal "data goes directly as long as that works"
          (srDirect, gwDirect.udpSends.size) (some { direct := true }, 1)
      , equal "data goes through a relay after that, with a knock each second" srKnocks
          [ some { relay := true, knock := some lan1 }, some { relay := true }
          , some { relay := true, knock := some lan1 } ]
      , equal "no data goes directly then" gwKnock.udpSends.size 0
      , equal "data goes directly without a relay"
          (srAlone, gwAlone.udpSends.size) (some { direct := true, knock := some wan1 }, 1)
      , holds "groupPeerWritable emitted" gRoomOk
      , holds "counts record data and survive closeEndpoint" (dataCountBefore == 1 && dataCountAfter == dataCountBefore)
      , holds "stop closes all outgoing streams" stopClosedAll ]
    | _, _, _ => [holds "created member keys" false]
  -- 4. saved.relays dialled in init and preserved in save (including undialled IPv6 when ipv6 =
  -- false).
  let (h, pub, kr) := (KeyRing.empty (β := ByteArray) (σ := Sec)).insertBox .node (key 50)
  let rV6 : NodeInfo ByteArray := ⟨addr6 77 443, (key 150).publicKey⟩
  let savedIn : Saved ByteArray := { relays := BoundedArray.truncate #[relay 0, rV6] }
  let (sInit, _, outsInit, _, _) :=
    Handler.run collectIo (Overlay.init { ipv6 := false } h pub savedIn) () #[] (mkCtx start 1 kr)
  let initConnects := (outsInit.filter fun | .connect .. => true | _ => false).size
  let initWrites := (outsInit.filter fun | .write .. => true | _ => false).size
  let savedOut := L.save sInit (.ofSeconds 1700000000)
  -- 5. dial with all-zero relay key emits no connect and no close.
  let zeroRelay : NodeInfo ByteArray := ⟨addr4 1 2 3 4 443, PublicKey.zero .node⟩
  let (_, _, outsZero, _, _) :=
    Handler.run collectIo (L.call (HasOp.lift (NetOp.addSharedRelay zeroRelay))) sInit #[] (mkCtx start 2 kr)
  -- 6. maxRelays cap enforced.
  let (sCap, _, _, ctxCap, _) :=
    Handler.run collectIo (Overlay.init { maxRelays := 2 } h pub) () #[] (mkCtx start 3 kr)
  let (_, sCap, outsCap, _, _) :=
    Handler.run collectIo (do
      L.call (HasOp.lift (NetOp.addSharedRelay (relay 0)))
      L.call (HasOp.lift (NetOp.addSharedRelay (relay 1)))
      L.call (HasOp.lift (NetOp.addSharedRelay (relay 2)))) sCap #[] (mkCtx start 4 ctxCap.keys)
  let capConnects := (outsCap.filter fun | .connect .. => true | _ => false).size
  let capSize := (sCap.core.nodeEndpoint.map (·.relays.size)).getD 0
  [ equal "LAN v4 kept against WAN v4" keptLan (some (some lan1))
  , equal "LAN v4 replaced by new LAN v4" replacedLan (some (some lan2))
  , equal "peerAddr prefers v4 over v6" preferV4 (some (some lan2))
  , equal "inactive direct without relay sends probe" sentInactive (some { direct := true })
  , equal "stale LAN v4 beats stale v6" sentToStaleLan (some lan2)
  , equal "authenticated v6 route is udp" rtV6 (some (some .udp))
  , equal "recent v6 beats stale LAN v4" sentToRecentV6 (some v6)
  , equal "recent LAN v4 beats recent v6" sentToRecentLan (some lan2)
  , equal "recent v6 beats recent WAN v4" sentV6OverWan (some v6)
  , holds "unauthenticated setPeerAddr keeps byAddr owner" keptBobGuess
  , holds "byAddr erasure keeps other peer" guessCarol
  , holds "unassigned OOB preserves assigned=false" gotUnassignedOob
  , holds "assigned OOB preserves assigned=true" gotTiedOob
  , holds "authenticated OOB assigned relay for routing" gotRouted
  , holds "nodePeerWritable emitted on unblock" roomOk
  , equal "we keep a direct route that just worked" (relaysAfterSilence 9) (some #[relay 0], false)
  , equal "we change to a relay before the direct route expires"
      (relaysAfterSilence 11) (some #[relay 0], true)
  , holds "relayFull reported when blocked" fullOk
  , equal "auto sleep clean" badD1 #[]
  , equal "relay stays connected when direct stays active" ((connSlept.getD #[]).size) 1
  , equal "auto wake clean" badD2 #[]
  , equal "relay wakes on directExpiry" ((connWoken.getD #[]).size) 1
  , holds "nodePeerRoute emitted on directExpiry" gotExpiryRoute
  , equal "saved relay dialled in init" (initConnects, initWrites) (1, 1)
  , equal "connecting and undialled saved relays preserved" savedOut.relays.items #[relay 0, rV6]
  , equal "invalid relay key emits no connect or close" outsZero.size 0
  , equal "maxRelays cap enforced" (capConnects, capSize) (2, 2) ]
  ++ groupChecks

def overLimitSizes (st : Overlay.State ByteArray Sec) : List String :=
  ((Overlay.layer ByteArray Sec).sizes st).filterMap fun sz =>
    match sz.limit with
    | some lim => if sz.count ≤ lim then none else some s!"{sz.name}:{sz.count}>{lim}"
    | none => none

def wave2RelayChecks : List Check :=
  let L := Overlay.layer ByteArray Sec
  -- H4: reject non-public peer-supplied and shared relays when lan is false.
  let blockedAddrs : List (String × SocketAddr) :=
    [ ("127.0.0.1", addr4 127 0 0 1 0)
    , ("10.0.0.99", addr4 10 0 0 99 0)
    , ("172.16.0.1", addr4 172 16 0 1 0)
    , ("192.168.1.1", addr4 192 168 1 1 0)
    , ("169.254.169.254", addr4 169 254 169 254 0)
    , ("169.254.0.1", addr4 169 254 0 1 0)
    , ("0.0.0.1", addr4 0 0 0 1 0)
    , ("::", addr6Bytes (Array.replicate 16 0) 0)
    , ("fd00::1", addr6Bytes #[0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 0)
    , ("::ffff:127.0.0.1", mapped4 127 0 0 1 0) ]
  let h4Base := (OWorld.new 2 [{}]).call_ 0 (EndpointOp.addPeer nodeEndpointId bob none)
  let h4Rejects := blockedAddrs.flatMap fun (label, a) =>
    let info : NodeInfo ByteArray := ⟨a, (relay 0).key⟩
    let (wp, okP) := h4Base.call 0 (EndpointOp.addPeerRelay nodeEndpointId bob info)
    let ws := h4Base.call_ 0 (NetOp.addSharedRelay info)
    [ holds s!"H4 addPeerRelay rejects {label}" (okP == some false && wp.connects.isEmpty)
    , holds s!"H4 addSharedRelay rejects {label}" ws.connects.isEmpty ]
  -- H4: explicit addRelay, reassign, lendRelays, addSavedRelay, lan=true, and 198.18.0.1 stay
  -- allowed.
  let localRelay : NodeInfo ByteArray := ⟨addr4 127 0 0 1 0, (relay 0).key⟩
  let h4Exp := h4Base.handleEvent 0 (.addRelay localRelay)
  let (h4Exp, retieOk) := h4Exp.call 0 (EndpointOp.addPeerRelay nodeEndpointId bob localRelay)
  let h4Exp := h4Exp.call_ 0 (NetOp.addSharedRelay localRelay)
  let (h4Exp, hm0?) := h4Exp.mkMember 0
  let (h4Exp, hm1?) := h4Exp.mkMember 0
  let h4LendOk := match hm0?, hm1? with
    | some (bh0, mp0), some (_, mp1) =>
      let (w, p?) := h4Exp.call 0 (EndpointOp.openEndpoint bh0 mp0 groupEndpointParams)
      let pid : EndpointId .member := (p?.map (·.1)).getD ⟨0⟩
      let w := w.call_ 0 (EndpointOp.addPeer pid mp1 none)
      let (w, tiedOk) := w.call 0 (EndpointOp.addPeerRelay pid mp1 localRelay)
      let (_, gr) := w.call 0 (EndpointOp.endpointRelays (β := ByteArray) pid)
      tiedOk == some true && (gr.getD #[]).any (·.key == localRelay.key)
    | _, _ => false
  let (hs, pubs, krs) := (KeyRing.empty (β := ByteArray) (σ := Sec)).insertBox .node (key 60)
  let (_, _, outsSavedLocal, _, _) := Handler.run collectIo
    (Overlay.init {} hs pubs { relays := BoundedArray.truncate #[localRelay] }) () #[] (mkCtx start 1 krs)
  let savedLocalDialled := outsSavedLocal.any fun | .connect .. => true | _ => false
  let h4Lan := (OWorld.new 1 [{ lan := true }]).call_ 0 (EndpointOp.addPeer nodeEndpointId bob none)
  let lanTakes (a : SocketAddr) : Bool :=
    let (w, ok) := h4Lan.call 0 (EndpointOp.addPeerRelay nodeEndpointId bob ⟨a, (relay 0).key⟩)
    ok == some true && !w.connects.isEmpty
  -- Bob uses our own relay. It's server 0 in this world.
  let ownKey := (key 0).publicKey
  let named (port : UInt16) : NodeInfo ByteArray := ⟨addr4 5 6 7 8 port, ownKey⟩
  let withOwn := { h4Base with servers := #[some { secret := key 0 }] }
  let told := withOwn.handleEvent 0 (.addRelay ⟨addr4 127 0 0 1 0, ownKey⟩)
  let nameOwn (w : OWorld) : OWorld :=
    w.call_ 0 (EndpointOp.addPeerRelay nodeEndpointId bob (named 9))
  let onOwn := nameOwn told
  let dialled (w : OWorld) : List Nat := w.connects.toList.map (·.2.2)
  let connectedTo (w : OWorld) : List Bool :=
    ((w.call 0 (NetOp.sharedRelays (β := ByteArray))).2.getD #[]).toList.map (·.key == ownKey)
  let savedOwn := (onOwn.nodes[0]?).any fun nd =>
    (OWorld.L.save nd.state (UnixTime.ofSeconds 0)).relays.items.any (·.key == ownKey)
  let lentOwn := match onOwn.mkMember 0 with
    | (w, some (bh, pub)) =>
      let (w, p?) := w.call 0 (EndpointOp.openEndpoint bh pub groupEndpointParams)
      let pid : EndpointId .member := (p?.map (·.1)).getD ⟨0⟩
      dialled w != dialled onOwn
        || ((w.call 0 (EndpointOp.endpointRelays (β := ByteArray) pid)).2.getD #[]).size != 0
    | _ => true
  let benchRelay : NodeInfo ByteArray := ⟨addr4 198 18 0 1 0, (relay 0).key⟩
  let (h4Bench, benchOk) := h4Base.call 0 (EndpointOp.addPeerRelay nodeEndpointId bob benchRelay)
  -- H3: prune unassigned connecting relays above keptRelays without closing assigned ones.
  let wPend := World.new 8 1
  let (wPend, _, _) := wPend.stepClient 0 (modify fun st => { st with relays := st.relays.addPeer bob })
  let wPend := (List.range 6).foldl (init := wPend) fun w n =>
    (w.stepClient 0 (Relays.addPeerRelay bob (relay n))).1
  let pendTied := (wPend.clients[0]?.map (·.relays.connectingCount)).getD 99
  let (wPendRm, _, _) := wPend.stepClient 0 (Relays.removePeer bob)
  let pendAfterRm := (wPendRm.clients[0]?.map (·.relays.connectingCount)).getD 99
  let wConn3 := (List.range 3).foldl (fun w n => w.client 0 (Relays.addRelay (relay n))) (World.new 8 1)
  let (wConn3, _, _) := wConn3.stepClient 0 (modify fun st => { st with relays := st.relays.addPeer bob })
  let wConn3 := (List.range 3).foldl (init := wConn3) fun w n =>
    (w.stepClient 0 (Relays.addPeerRelay bob (relay (3 + n)))).1
  let (wConn3Rm, _, _) := wConn3.stepClient 0 (Relays.removePeer bob)
  let conn3AfterRm := (wConn3Rm.clients[0]?.map fun cl =>
    (cl.relays.connectedCount, cl.relays.connectingCount)).getD (99, 99)
  let wUnassigned := (List.range 6).foldl (init := World.new 8 1) fun w n =>
    (w.stepClient 0 (Relays.addRelay (relay n))).1
  let unassignedCount := (wUnassigned.clients[0]?.map (·.relays.connectingCount)).getD 99
  let (sSh0, _, _, ctxSh0, _) := Handler.run collectIo (Overlay.init {} hs pubs) () #[] (mkCtx start 2 krs)
  let (_, sSh, outsSh, _, _) := Handler.run collectIo (do
    for n in [0:6] do
      L.call (HasOp.lift (NetOp.addSharedRelay (relay n)))) sSh0 #[] (mkCtx start 3 ctxSh0.keys)
  let shConnects := (outsSh.filter fun | .connect .. => true | _ => false).size
  let shConnecting := (sSh.core.nodeEndpoint.map (·.relays.connectingCount)).getD 99
  -- M6 via Relays: duplicate connectionResponse on a new ID still lets the relay sleep.
  let wM6 := ((World.new 1 2).reach 0 bob [0]).reach 1 alice [0]
  let wM6 := match wM6.servers[0]? with
    | some (some srv) =>
      let sid := World.serverStream 0 ⟨false, 0⟩
      let (srv, o1) := srv.sendTo sid (.connectionResponse 17 bob)
      let (srv, o2) := srv.sendTo sid (.connected 17)
      let w := { wM6 with servers := wM6.servers.setIfInBounds 0 (some srv) }
      let (w, wk) := w.applyServerOuts 0 (o1 ++ o2)
      w.pump wk
    | _ => wM6
  let wM6 := ((wM6.client 0 (Relays.setPeerAsleep bob true)).after 10000).tick
  let m6Slept := (wM6.clients[0]?.bind fun cl => cl.relays.relays.get? (relay 0).key).any fun e =>
    e.state matches .sleeping
  -- relaysToSave keeps connected, sleeping, backoff, and post-stop relays in priority order.
  let wSave := ((World.new 4 2).reach 0 bob [0]).reach 1 alice [0]
  let wSave := ((wSave.client 0 (Relays.setPeerAsleep bob true)).after 10000).tick
  let wSave := (wSave.client 0 (Relays.addRelay (relay 1))).stop 1
  let wSave := wSave.client 0 (Relays.addRelay (relay 2))
  let savedPorts := (wSave.clients[0]?.map fun cl =>
    cl.relays.relaysToSave.items.map (·.addr.port)).getD #[]
  let owStop := (OWorld.new 2 [{}]).call_ 0 (NetOp.addSharedRelay (relay 0))
  let savedPostStop := match owStop.nodes[0]? with
    | none => #[]
    | some nd =>
      let (_, st', _, _, _) := Handler.run collectIo L.stop nd.state #[] (mkCtx start 10 nd.keys)
      (L.save st' (.ofSeconds 1700000000)).relays.items.map (·.addr.port)
  -- peerAddr prefers active v6 over stale/unauthenticated v4.
  let pw := (OWorld.new 0 [{}]).call_ 0 (EndpointOp.addPeer nodeEndpointId bob (some (addr4 192 168 1 5)))
  let pw := pw.call_ 0 (EndpointOp.authenticated nodeEndpointId bob (.direct (addr6 5)))
  let (pw, paV6) := pw.call 0 (EndpointOp.peerAddr nodeEndpointId bob)
  let pw := pw.call_ 0 (EndpointOp.setPeerAddr nodeEndpointId bob (addr4 192 168 1 6) true)
  let (_, paStillV6) := pw.call 0 (EndpointOp.peerAddr nodeEndpointId bob)
  -- alternateSetup falls back to UDP when the relay is full.
  let aw := OWorld.new 2 [{}, {}]
  let (aw, am0?) := aw.mkMember 0
  let (aw, am1?) := aw.mkMember 1
  let altAndSizeChecks := match am0?, am1? with
    | some (bh0, mp0), some (bh1, mp1) =>
      let (aw, p0?) := aw.call 0 (EndpointOp.openEndpoint bh0 mp0 groupEndpointParams)
      let pid0 : EndpointId .member := (p0?.map (·.1)).getD ⟨0⟩
      let (aw, p1?) := aw.call 1 (EndpointOp.openEndpoint bh1 mp1 groupEndpointParams)
      let pid1 : EndpointId .member := (p1?.map (·.1)).getD ⟨0⟩
      let aw := (aw.call_ 0 (EndpointOp.addPeer pid0 mp1 (some (addr4 5 5 5 10)))).call_ 0
        (EndpointOp.addPeerRelay pid0 mp1 (relay 0))
      let aw := (aw.call_ 1 (EndpointOp.addPeer pid1 mp0 none)).call_ 1
        (EndpointOp.addPeerRelay pid1 mp0 (relay 0))
      let (aw, sr1) := ({ aw with udpSends := #[] }).call 0 (EndpointOp.send pid0 mp1 .setup hello)
      let gStreams := match aw.nodes[0]? with
        | none => #[]
        | some nd => nd.state.core.streamOwner.foldl (init := #[]) fun acc s owner =>
            if owner == some pid0 then acc.push s else acc
      let awBlocked := gStreams.foldl (fun w s => w.handleEvent 0 (.streamWritable s false)) aw
      let (awBlocked, sr2) := ({ awBlocked with udpSends := #[] }).call 0
        (EndpointOp.send pid0 mp1 .setup hello)
      -- Populate node endpoint and DHT search too, then sweep sizes against limits.
      let awSz : OWorld := match aw.nodes[0]? with
        | none => aw
        | some nd =>
          let d := nd.state.core.dht.addToLists start (addr4 5 5 5 20) (key 90).publicKey
          let st := { nd.state with core := { nd.state.core with dht := d } }
          { aw with nodes := aw.nodes.setIfInBounds 0 { nd with state := st } }
      let awSz := (awSz.call_ 0 (EndpointOp.addPeer nodeEndpointId bob (some (addr4 5 5 5 11)))).call_ 0
        (EndpointOp.addPeerRelay nodeEndpointId bob (relay 1))
      -- H3: global maxTotalRelays cap across nodeEndpoint and groupEndpoints.
      let gwCap := OWorld.new 5 [{ maxTotalRelays := 3 }]
      let (gwCap, cm0?) := gwCap.mkMember 0
      let (gwCap, cm1?) := gwCap.mkMember 0
      let capRes : Bool × List (Overlay.State ByteArray Sec) := match cm0?, cm1? with
        | some (cbh0, cmp0), some (_, cmp1) =>
          let (w, cp?) := gwCap.call 0 (EndpointOp.openEndpoint cbh0 cmp0 groupEndpointParams)
          let cpid : EndpointId .member := match cp? with | some (id, _) => id | none => ⟨0⟩
          let w := w.call_ 0 (EndpointOp.addPeer cpid cmp1 none)
          let w := w.call_ 0 (EndpointOp.addPeer nodeEndpointId bob none)
          let (w, g0) := w.call 0 (EndpointOp.addPeerRelay cpid cmp1 (relay 0))
          let (w, g1) := w.call 0 (EndpointOp.addPeerRelay cpid cmp1 (relay 1))
          let w := w.call_ 0 (NetOp.addSharedRelay (relay 2))
          let totalAt3 := (w.nodes[0]?.map (·.state.core.totalRelays)).getD 99
          let (w, g3) := w.call 0 (EndpointOp.addPeerRelay cpid cmp1 (relay 3))
          let (w, n3) := w.call 0 (EndpointOp.addPeerRelay nodeEndpointId bob (relay 3))
          let w := w.call_ 0 (NetOp.addSharedRelay (relay 4))
          let (w, assignExisting) := w.call 0 (EndpointOp.addPeerRelay nodeEndpointId bob (relay 2))
          let totalAfter := (w.nodes[0]?.map (·.state.core.totalRelays)).getD 99
          (g0 == some true && g1 == some true && totalAt3 == 3
            && g3 == some false && n3 == some false && assignExisting == some true
            && totalAfter == 3, w.nodes.toList.map (·.state))
        | _, _ => (false, [])
      let capOk := capRes.1
      let capStates := capRes.2
      -- H3: settle prunes an unassigned connecting relay above keptRelays.
      let wSet := (List.range 3).foldl (fun w n => w.client 0 (Relays.addRelay (relay n))) (World.new 5 1)
      let wSet := wSet.reach 0 bob [0]
      let wSet := wSet.after 5000
      let (wSet, _, _) := wSet.stepClient 0 (Relays.addRelay (relay 3))
      let setBefore := (wSet.clients[0]?.map (·.relays.connectingCount)).getD 99
      let wSet := (wSet.after 10000).tick
      let setAfter := (wSet.clients[0]?.map fun cl =>
        (cl.relays.connectedCount, cl.relays.connectingCount)).getD (99, 99)
      -- lendRelays counts active relays and re-runs when a group relay drops into backoff.
      let lw := OWorld.new 4 [{}]
      let (lw, lm0?) := lw.mkMember 0
      let (lw, lm1?) := lw.mkMember 0
      let lendRerunOk : Bool := match lm0?, lm1? with
        | some (lbh0, lmp0), some (_, lmp1) =>
          let (w, lp?) := lw.call 0 (EndpointOp.openEndpoint lbh0 lmp0 groupEndpointParams)
          let lpid : EndpointId .member := match lp? with | some (id, _) => id | none => ⟨0⟩
          let w := w.call_ 0 (EndpointOp.addPeer lpid lmp1 none)
          let w := w.call_ 0 (EndpointOp.addPeerRelay lpid lmp1 (relay 0))
          let w := w.call_ 0 (EndpointOp.addPeerRelay lpid lmp1 (relay 1))
          let w := w.call_ 0 (EndpointOp.addPeerRelay lpid lmp1 (relay 2))
          let w := w.call_ 0 (NetOp.addSharedRelay (relay 3))
          let (w, before) := w.call 0 (EndpointOp.endpointRelays (β := ByteArray) lpid)
          let w := w.stopServer 0
          let (_, after) := w.call 0 (EndpointOp.endpointRelays (β := ByteArray) lpid)
          !(before.getD #[]).any (·.key == (relay 3).key)
            && (after.getD #[]).any (·.key == (relay 3).key)
        | _, _ => false
      let szList := match awSz.nodes[0]? with | some nd => L.sizes nd.state | none => []
      let szOf (name : String) : Option Nat := (szList.find? (·.name == name)).map (·.count)
      -- Two peers each assigned to 6 relays (12 total) must stay within the per-peer limit of 6.
      let carol : PublicKey ByteArray .node := (key 2).publicKey
      let owMulti := ((OWorld.new 6 [{ dht := { searchSize := 2 } }]).call_ 0
        (EndpointOp.addPeer nodeEndpointId bob none)).call_ 0 (EndpointOp.addPeer nodeEndpointId carol none)
      let owMulti := (List.range 6).foldl (init := owMulti) fun w n =>
        (w.call_ 0 (EndpointOp.addPeerRelay nodeEndpointId bob (relay n))).call_ 0
          (EndpointOp.addPeerRelay nodeEndpointId carol (relay n))
      let owMulti : OWorld := match owMulti.nodes[0]? with
        | none => owMulti
        | some nd =>
          let d := (List.range 6).foldl (init := nd.state.core.dht) fun d n =>
            d.addToLists start (addr4 5 5 6 (n + 1).toUInt8) (key (200 + n)).publicKey
          let d := d.addSearch start (key 250).publicKey
          let st := { nd.state with core := { nd.state.core with dht := d } }
          { owMulti with nodes := owMulti.nodes.setIfInBounds 0 { nd with state := st } }
      let allStates := ([h4Base, h4Exp, h4Lan, h4Bench, owStop, pw, aw, awBlocked, awSz, owMulti].flatMap
        fun w => w.nodes.toList.map (·.state)) ++ capStates ++ [sSh]
      let badSizes := allStates.flatMap overLimitSizes
      -- 0x1c datagram routes to .peer with byAddr guess.
      let awNoise := ({ awSz with events := #[] }).handleEvent 0
        (.datagram (addr4 5 5 5 11) (.mk #[0x1c, 42]))
      let gotNoise := awNoise.events.contains
        (0, .datagram .session PacketType.noiseHandshake (addr4 5 5 5 11) (some bob) (.mk #[0x1c, 42]))
      -- Mapped IPv4 relay is unmapped when ipv6 is false.
      let mw := (OWorld.new 1 [{ ipv6 := false }]).call_ 0
        (NetOp.addSharedRelay ⟨mapped4 198 51 100 1 0, (relay 0).key⟩)
      let (_, mwConn) := mw.call 0 (NetOp.sharedRelays (β := ByteArray))
      [ equal "alternateSetup first is UDP" sr1 (some { direct := true })
      , equal "alternateSetup full relay falls back to UDP"
          (sr2, awBlocked.udpSends.size) (some { direct := true, relayFull := true }, 1)
      , equal "sizes sweep within limits" badSizes []
      , holds "H3 maxTotalRelays enforced across endpoints" capOk
      , equal "H3 settle prunes unassigned connecting relay" (setBefore, setAfter) (1, (3, 0))
      , holds "lendRelays re-runs on group relay drop" lendRerunOk
      , equal "sizes reports group.peers" (szOf "group.peers") (some 1)
      , equal "sizes reports dht.search.list" (szOf "dht.search.list") (some 1)
      , equal "sizes reports dht.search.toBootstrap" (szOf "dht.search.toBootstrap") (some 1)
      , equal "sizes reports node.relay.routes" (szOf "node.relay.connections") (some 1)
      , equal "sizes reports node.peer.relays" (szOf "node.peer.relays") (some 1)
      , equal "sizes reports group.relay.routes" (szOf "group.relay.connections") (some 1)
      , equal "sizes reports group.peer.relays" (szOf "group.peer.relays") (some 1)
      , holds "0x1c datagram routes to peer" gotNoise
      , equal "mapped IPv4 relay unmapped under ipv6=false"
          ((mwConn.getD #[]).map (·.addr)) #[addr4 198 51 100 1 0] ]
    | _, _ => [holds "wave2 member keys" false]
  h4Rejects ++
  [ holds "H4 explicit addRelay and reassign allowed"
      (retieOk == some true && !h4Exp.connects.isEmpty)
  , holds "H4 lendRelays and group reassign allowed" h4LendOk
  , holds "H4 addSavedRelay allows non-public" savedLocalDialled
  , holds "H4 lan=true allows non-public" (lanTakes (addr4 192 168 1 9 0))
  , equal "H4 lan=true rejects the loopback and link-local addresses of a peer"
      ([addr4 127 0 0 1 0, addr4 169 254 169 254 0, mapped4 127 0 0 1 0].map lanTakes)
      [false, false, false]
  , equal "we only connect to our own relay for a peer that uses it" (dialled told) []
  , equal "we reach our own relay on this host" (dialled onOwn, connectedTo onOwn) ([0], [true])
  , equal "without its address, we take the one that the peer names" (dialled (nameOwn withOwn)) [9]
  , equal "our own relay isn't saved or lent to groups" (savedOwn, lentOwn) (false, false)
  , holds "H4 198.18.0.1 allowed" (benchOk == some true && !h4Bench.connects.isEmpty)
  , equal "H3 assigned connecting relays kept" pendTied 6
  , equal "H3 removePeer keeps connecting relays until others work" pendAfterRm 6
  , equal "H3 removePeer prunes all connecting when 3 connected" conn3AfterRm (3, 0)
  , equal "H3 addRelay dials all relays until others work" unassignedCount 6
  , equal "H3 addSharedRelay stops at keptRelays" (shConnects, shConnecting) (keptRelays, keptRelays)
  , holds "M6 duplicate connectionResponse does not block sleep" m6Slept
  , equal "relaysToSave orders connected then sleeping then backoff" savedPorts #[2, 0, 1]
  , equal "relaysToSave keeps relays after stop" savedPostStop #[0]
  , equal "peerAddr prefers active v6 over stale LAN v4" paV6 (some (some (addr6 5)))
  , equal "peerAddr keeps active v6 after unauth v4 update" paStillV6 (some (some (addr6 5))) ]
  ++ altAndSizeChecks

/-! ### Outages -/

/-- Check that one of the relays in `worked` is connected, or that we will try it again. We don't need
a relay while we reach its peers directly. -/
def hasWayBack (w : World) (worked : List UInt16) : Bool :=
  (w.clients[0]?).any fun c => c.relays.relays.foldl (init := false) fun found relay e =>
    found || worked.contains e.info.addr.port && match e.state with
      | .active a => a.established || a.attempts > 0
      | .backoff .. => true
      | .sleeping => (c.relays.peersOf relay).any fun p => (c.relays.peers[p]?).any (·.asleep)

/-- Change something for relay `s` or for a peer that uses it. -/
def randomEvent (w : World) (kind s : Nat) (peer : PublicKey ByteArray .node) : World :=
  match kind with
  | 0 => w.stop s
  | 1 => w.unmute s
  | 2 => w.mute s
  | 3 => w.deafen s
  | 4 => w.disconnect s
  | 5 => (List.range 8).foldl World.mute w
  | 6 => (List.range 8).foldl World.stop w
  | 7 | 8 | 9 => w.reach 0 peer [s, (s + 1) % 8, (s + 2) % 8]
  | 10 => w.client 0 (Relays.setPeerAsleep peer true)
  | 11 => w.client 0 (Relays.setPeerAsleep peer false)
  | 12 => w.client 0 (Relays.removePeer peer)
  | 13 => w.client 0 (Relays.addRelay (relay s))
  | 14 => w.client 0 (Relays.addSharedRelay (relay s))
  | 15 => w.client 0 (Relays.listenOn (relay s))
  | 16 => w.client 0 (Relays.setOnionWanted (s % 2 == 0))
  | _ => (w.client 1 (Relays.addRelay (relay s))).reach 1 alice [s]

/-- Find the first step after which we don't try any relay that worked before. Also check if we connect
again once all relays are back. -/
def randomOutages (seed steps : Nat) : Option Nat × Bool :=
  let roll (dice n : Nat) : Nat × Nat :=
    let dice := (dice * 1103515245 + 12345) % 2147483648
    (dice / 65536 % n, dice)
  let isDeaf (w : World) (s : Nat) : Bool := (w.servers[s]?.join).any (·.deaf)
  let step := fun (w, dice, worked, lost) (step : Nat) =>
    let (kind, dice) := roll dice 18
    let (s, dice) := roll dice 8
    let (p, dice) := roll dice (1 + seed % 5)
    let (time, dice) := roll dice 8
    let look (w : World) (worked : List UInt16) (lost : Option Nat) : List UInt16 × Option Nat :=
      let worked := worked ++ (w.connectedTo 0).toList.filter fun port =>
        !worked.contains port && !isDeaf w port.toNat
      (worked, lost <|> if worked.isEmpty || hasWayBack w worked then none else some step)
    let w := randomEvent w kind s (key (1 + p)).publicKey
    let (worked, lost) := look w worked lost
    let w := w.pass ((#[500, 1500, 3000, 12000, 45000, 90000][time]?).getD 0)
    let (worked, lost) := look w worked lost
    (w, dice, worked, lost)
  let (w, _, worked, lost) := (List.range steps).foldl step (World.new 8 2, seed, [], none)
  let w := ((List.range 8).foldl World.unmute w).pass 120_000
  let sleeps := (w.clients[0]?).any fun c =>
    c.relays.relays.foldl (fun some _ e => some || e.state matches .sleeping) false
  (lost, worked.isEmpty || sleeps || !(w.connectedTo 0).isEmpty)

/-- The only relay that worked goes away while the list is full of new ones that don't answer. Get the
size of the list. Then start the relay again and get our connections. -/
def fullList : Nat × Array UInt16 :=
  let others := (List.range (RCap - 1)).map (· + 1)
  let w := ((World.new RCap 1).client 0 (Relays.addRelay (relay 0))).pass 1000
  let w := (others.foldl World.mute w).stop 0
  let w := others.foldl (fun w s => w.reach 0 (key (200 + s / 6)).publicKey [s]) w
  let size := ((w.clients[0]?).map (·.relays.size)).getD 0
  (size, (((w.pass 30_000).restart 0).pass 70_000).connectedTo 0)

/-- Three relays worked, but they don't answer any more. The client names three new ones while we dial
them again. Get all relays that we try. -/
def namedInOutage : List Nat :=
  let name (w : World) (s : Nat) : World := w.client 0 (Relays.addRelay (relay s))
  let w := (List.range 8).foldl World.mute ([0, 1, 2].foldl name (World.new 8 1))
  let w := [3, 4, 5].foldl name (w.pass 41_500)
  (List.range 8).filter fun s => (w.clients[0]?).any (·.relays.contains (relay s).key)

/-- The client names five relays while there is no network. Connections time out if `isSilent` is set.
Otherwise they fail at once. Get the number of relays that we try. Then switch on the network and get
the number of our connections. -/
def namedOffline (isSilent : Bool) : List Nat :=
  let w := (List.range 8).foldl (if isSilent then World.mute else World.stop) (World.new 8 1)
  let w := (List.range 5).foldl (fun w s => w.client 0 (Relays.addRelay (relay s))) w
  let w := w.pass 300_000
  let online := ((List.range 8).foldl World.unmute w).pass 70_000
  [((w.clients[0]?).map (·.relays.size)).getD 0, (online.connectedTo 0).size]

/-- The client names eight relays at once. The last three don't answer. Get our connections. -/
def namedAtOnce : Array UInt16 :=
  let w := [5, 6, 7].foldl World.mute (World.new 8 1)
  let (w, _, work) := w.stepClient 0 do
    for s in List.range 8 do
      discard <| Relays.addRelay (relay s)
  ((w.pump work).pass 60_000).connectedTo 0

/-- Twelve contacts tell us six relays each that don't answer, and then they leave. Get the size of the
list before and after that. Also get it when all attempts have failed. -/
def relaysOfOthers : List Nat :=
  let peer (s : Nat) : PublicKey ByteArray .node := (key (200 + s / 6)).publicKey
  let relays := List.range 72
  let w := relays.foldl (fun w s => w.reach 0 (peer s) [s]) (relays.foldl World.mute (World.new 72 1))
  let left := relays.foldl (fun w s => w.client 0 (Relays.removePeer (peer s))) w
  [w, left, left.pass 11_000].map fun w => ((w.clients[0]?).map (·.relays.size)).getD 0

/-- Three relays of a group don't answer any more. We get a new one while we dial them again. Find the
relays that the group uses a minute later. -/
def newRelayForGroup : Option (List UInt16) := do
  let (w, member?) := (OWorld.new 4 [{}]).mkMember 0
  let (handle, key) ← member?
  let (w, opened?) := w.call 0 (EndpointOp.openEndpoint handle key groupEndpointParams)
  let (group, _) ← opened?
  let w := [0, 1, 2].foldl (fun w s => w.handleEvent 0 (.addRelay (relay s))) w
  let w := ({ w.pass 0 1000 with muted := #[0, 1, 2] }).pass 0 41_000
  let w := (w.handleEvent 0 (.addRelay (relay 3))).pass 0 60_000
  let relays ← (w.call 0 (EndpointOp.endpointRelays (β := ByteArray) group)).2
  return (relays.map (·.addr.port)).toList

/-- Our only relay sleeps because we reach its peer directly. The client names one that doesn't answer.
Get the number of attempts in five minutes. -/
def deadWhileAsleep : Nat :=
  let w := (((World.new 2 2).reach 0 bob [0]).reach 1 alice [0]).client 0 (Relays.setPeerAsleep bob true)
  let w := ((w.pass 15_000).mute 1).client 0 (Relays.addRelay (relay 1))
  ((w.pass 300_000).connects.filter (· == (0, 1))).size

/-- Our only relay is gone. Get the number of attempts in five minutes. The onion needs relays if UDP
doesn't work. -/
def attempts (withoutUdp : Bool) : Nat :=
  let w := ((World.new 1 1).client 0 (Relays.addRelay (relay 0))).client 0 (Relays.setOnionWanted withoutUdp)
  let w := ((w.pass 15_000).stop 0).pass 300_000
  (w.pass 300_000).connects.size - w.connects.size

/-- UDP doesn't work, but a relay does. Get the number of requests to the node that the client named in
five minutes. Then the relay stops too, and we count again. -/
def asksWithoutUdp : Nat × Nat :=
  let node : NodeInfo ByteArray := ⟨addr4 5 5 5 5, (key 90).publicKey⟩
  let w := ((OWorld.new 1 [{}]).handleEvent 0 (.addRelay (relay 0))).handleEvent 0 (.bootstrap node)
  let count (w : OWorld) : OWorld × Nat :=
    let later := (w.pass 0 200_000).pass 0 300_000
    let asks (w : OWorld) : Nat := (w.udpSends.filter fun (_, to, _) => to == node.addr).size
    (later, asks later - asks (w.pass 0 200_000))
  let (w, onRelay) := count w
  (onRelay, (count { w with muted := #[0] }).2)

def outageChecks : List Check :=
  let failed := (List.range 60).filter fun seed => randomOutages seed 40 != (none, true)
  [ equal "random outages without a way back" (failed.map fun seed => (seed, randomOutages seed 40)) []
  , equal "the last relay stays if the list is full" fullList (RCap, #[0])
  , equal "new relays don't replace those that worked" namedInOutage [0, 1, 2, 3, 4, 5]
  , equal "a group gets a new relay while it dials old ones" newRelayForGroup (some [3])
  , equal "all relays that the client names get a chance" namedAtOnce.size keptRelays
  , equal "relays of contacts stay within the limit" relaysOfOthers [RCap, RCap, keptRelays]
  , equal "relays that the client names offline" ([false, true].map namedOffline) [[3, 3], [3, 3]]
  , equal "a dead relay while another one sleeps" deadWhileAsleep 1
  , equal "we try the last relay more often if UDP doesn't work" (attempts false, attempts true) (5, 38)
  , equal "we ask nodes more often if no relay works" asksWithoutUdp (5, 38) ]

def main : IO UInt32 :=
  let w := World.new 8 2
  let one := (w.client 0 (Relays.addRelay (relay 0))).tick
  let bobThere := ((w.client 1 (Relays.addRelay (relay 0))).client 1 (Relays.addRelay (relay 1))).tick
  let wanted := (bobThere.reach 0 bob [0, 1]).tick
  let blind := wanted.send 0 bob hello
  let both := (blind.reach 1 alice [0, 1]).tick
  let talked := both.send 0 bob again
  let failover := (both.stop 0).send 0 bob again
  -- Alice comes and goes ten times, and the relays report that. This starts after some time.
  let appears (w : World) : Nat := ((w.eventsOf 0).filter (· == .writable bob)).size
  let flapping (ms : Nat) : Nat :=
    appears ((List.range 10).foldl (init := both.after ms) fun w _ =>
      ((w.client 1 (Relays.removePeer alice)).tick.reach 1 alice [0, 1]).tick) - appears both
  let noWay := ((both.stop 0).stop 1).after 1
  -- We redial a relay at once if it worked for 10 seconds.
  let stable := ((World.new 1 1).after 1000).reach 0 bob [0]
  let redialled (ms : Nat) : Nat × Nat :=
    let lost := ((stable.after ms).tick.disconnect 0).tick
    (stable.connects.size, lost.connects.size)
  -- Dead relay gets one redial after 1s, then is dropped if another relay works; flapping
  -- relay and last relays back off 1s, 2s, ..., 60s.
  let dropped := one.stop 0
  let before1 := (dropped.after 999).tick
  let at1 := (before1.after 1000).tick
  let at3 := (at1.after 3000).tick
  let restored := (at3.restart 0).after 7000 |>.tick
  let named := (at1.restart 0).client 0 (Relays.addRelay (relay 0))
  let spare := (((one.client 0 (Relays.addRelay (relay 1))).pass 35_000).stop 0).pass 1500
  let flap1 := one.disconnect 0
  -- Saved relays worked before. We redial them if we start without a network.
  let offline := (w.stop 0).client 0 (Relays.addSavedRelay (relay 0))
  let started := (offline.restart 0).after 2000 |>.tick
  -- We save before the relay answers, in case of a crash.
  let saved (w : World) : Array UInt16 :=
    ((w.clients[0]?).map (·.relays.relaysToSave.items.map (·.addr.port))).getD #[]
  let (dialling, _, _) := (flap1.after 1000).stepClient 0 Relays.handleTimer
  let (firstDial, _, _) := w.stepClient 0 (Relays.addRelay (relay 0))
  let cutOff := (List.range 6).foldl (fun w n => w.client 0 (Relays.addRelay (relay n))) w
  let cutOff := (List.range 6).foldl (fun w n => w.stop n) cutOff
  let cutOff := (cutOff.after 1000).tick
  let flapAt1 := (flap1.after 1000).tick
  let flap2 := flapAt1.disconnect 0
  let flapBefore3 := (flap2.after 2999).tick
  let flapAt3 := (flapBefore3.after 3000).tick
  let unknown := (w.client 0 (Relays.addRelay (relay 9))).connectedTo 0
  let many := (List.range 6).foldl (fun w n => w.client 0 (Relays.addRelay (relay n))) w
  let kept := many.tick
  -- addPeerRelay checks cap 6 BEFORE inserting or dialling!
  let tied := (List.range 8).foldl (fun w n => w.reach 0 bob [n]) w
  let asleep := (both.client 0 (Relays.setPeerAsleep bob true)).tick
  let slept := (asleep.after 10000).tick
  -- Removing the last peer prunes sleeping relays, unless we have no others.
  let unused := slept.client 0 (Relays.removePeer bob)
  let pruned := (slept.client 0 (Relays.addRelay (relay 2))).pass 35_000
  let pruned := pruned.client 0 (Relays.removePeer bob)
  let woken := (slept.client 0 (Relays.setPeerAsleep bob false)).tick
  let onion := one.client 0 (Relays.setOnionWanted true)
  let onionList := ((onion.clients[0]?).map (·.relays.onionRelays)).getD #[]
  let (nonce, _) := (FakeCrypto.entropyOfNat 5).nonce
  let asked := onion.client 0 (Relays.sendOnion (relay 0).key nonce hello)
  let notWanted := ((one.clients[0]?).map (·.relays.onionRelays)).getD #[]
  -- connectionResponse 0 unties peer.
  let wRef := { w with servers := w.servers.setIfInBounds 0 (some { secret := key 100, refuseRoutes := true }) }
  let refused := wRef.reach 0 bob [0]
  let refusedTied := ((refused.clients[0]?).bind (fun cl => cl.relays.peers.get? bob) |>.map (·.relays.size)).getD 99
  -- setOnionWanted true wakes only up to keptRelays - onionCount (1 connected + 5 sleeping -> wakes
  -- 2).
  let wSleep := (List.range 5).foldl (fun w n => w.client 0 (Relays.addRelay (relay n))) w
  let wSleep := (List.range 5).foldl (fun w n => w.client 1 (Relays.addRelay (relay n))) wSleep
  let wSleep := wSleep.reach 0 bob [0, 1, 2, 3, 4]
  let wSleep := wSleep.reach 1 alice [0, 1, 2, 3, 4]
  let wSleep := wSleep.client 0 (Relays.setPeerAsleep bob true)
  let wSleep := (wSleep.after 10000).tick -- all 5 sleep
  let wSleep := wSleep.client 0 (Relays.addRelay (relay 5)) -- 1 connected
  let connectsBefore := wSleep.connects.size
  let wOnion := wSleep.client 0 (Relays.setOnionWanted true)
  let wokenForOnion := wOnion.connects.size - connectsBefore
  -- Losing an onion relay promotes another connected relay.
  let wFour := (List.range 4).foldl (fun w n => w.client 0 (Relays.addRelay (relay n))) w
  let wFour := wFour.client 0 (Relays.setOnionWanted true)
  let firstOnionPort := ((wFour.clients[0]?).bind (·.relays.onionRelays[0]?)).map (·.addr.port.toNat) |>.getD 0
  let wPromoted := wFour.stop firstOnionPort
  let promotedCount := ((wPromoted.clients[0]?).map (·.relays.onionCount)).getD 0
  run <|
    [ equal "connected to a relay" (one.connectedTo 0) #[0]
    , equal "data to unknown peer goes OOB" (blind.eventsOf 1)
        #[.oob (relay 0).key alice false hello, .oob (relay 1).key alice false hello]
    , equal "on a route once both want it"
        (talked.eventsOf 1 |>.extract 2 9) #[.writable alice, .data alice again]
    , equal "a relay that reports a peer again and again only counts once a second"
        (flapping 500, flapping 1000) (0, 1)
    , equal "a second relay takes over"
        (failover.eventsOf 1 |>.extract 2 9) #[.writable alice, .data alice again]
    , holds "no relay, no way" (!noWay.canSend 0 bob)
    , equal "a relay that worked for long is redialled at once" (redialled 11_000) (1, 2)
    , equal "a relay that worked for a moment has to wait" (redialled 5_000) (1, 1)
    , equal "backoff waits before 1s" before1.connects.size 1
    , equal "backoff retries once at 1s" at1.connects.size 2
    , equal "the last relay is dialled again and again" (at3.connects.size, at3.connectedTo 0) (3, #[])
    , equal "and works again once it's back" (restored.connectedTo 0) #[0]
    , equal "or at once if the client names it" (named.connectedTo 0) #[0]
    , equal "2 dead relay dropped after failed redial while another works"
        ((spare.clients[0]?).map (·.relays.size), spare.connectedTo 0) (some 1, #[1])
    , equal "a saved relay is dialled again" (offline.connectedTo 0, started.connectedTo 0) (#[], #[0])
    , equal "a relay is saved while we dial it again" (saved dialling) #[0]
    , equal "but not before it worked" (saved firstDial) #[]
    , equal "three of the last relays are kept" ((cutOff.clients[0]?).map (·.relays.size)) (some 3)
    , equal "flapping relay waits before +2s" flapBefore3.connects.size 2
    , equal "flapping relay retries at +2s" flapAt3.connects.size 3
    , equal "backoff bounded at 60s" (relayBackoffDelay 10) (.seconds 60)
    , equal "relay that never answered is dropped" unknown #[]
    , equal "all connect before tick" (many.connectedTo 0).size 6
    , equal "unused relays over three pruned" (kept.connectedTo 0).size 3
    , equal "peer has at most six relays"
        ((tied.clients[0]?).bind (fun cl => cl.relays.peers.get? bob) |>.map (·.relays.size)) (some 6)
    , equal "excess peer relays never dialled" tied.connects.size 6
    , equal "excess peer relays not inserted" ((tied.clients[0]?).map (·.relays.size)) (some 6)
    , equal "relays of direct peer stay during settle" (asleep.connectedTo 0).size 2
    , equal "then they sleep" (slept.connectedTo 0).size 0
    , equal "unused sleeping relays pruned" (pruned.connectedTo 0) #[2]
    , equal "but not if we have no others" (unused.connectedTo 0).size 2
    , equal "and wake when needed" (woken.connectedTo 0).size 2
    , holds "and work again" ((woken.send 0 bob again).eventsOf 1 |>.contains (.data alice again))
    , equal "no onion relay unless wanted" notWanted.size 0
    , equal "onion relay when wanted" (onionList.map (·.key)) #[(relay 0).key]
    , equal "onion request reaches relay" asked.onions #[0]
    , equal "connectionResponse 0 unassigns peer" refusedTied 0
    , equal "setOnionWanted wakes only needed sleeping relays" wokenForOnion 2
    , equal "losing onion relay promotes another connected relay" promotedCount 3
    , equal "relay fire law clean" (kept.violations ++ woken.violations ++ at3.violations) #[] ]
    ++ outageChecks
    ++ connectionChecks
    ++ endpointAndOverlayChecks
    ++ regressionChecks
    ++ routingPolicyChecks
    ++ wave2RelayChecks
