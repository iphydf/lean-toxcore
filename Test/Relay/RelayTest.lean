import Std.Data.TreeMap
import Test.Check
import Test.FakeCrypto
import Tox.RelayServer.Layer

/-!
Tests for `Tox.RelayServer` and `Tox.Wire.RelayChannel`. Client frames are
built directly from `RelayHandshake`, `RelayHandshakeResponse`, and `RelayChannel` so the
server is tested independently of `Overlay`.
-/

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Test
open scoped Test.FakeCrypto

private abbrev Sec := FakeCrypto.Secret
private abbrev Pub := PublicKey ByteArray .node
private abbrev Pkt := RelayPacket ByteArray .node
private abbrev Chan := RelayChannel ByteArray Sec
private abbrev SrvState := RelayServer.State ByteArray Sec

private def srvLayer :
    Layer ByteArray Sec (RelayServer.interface ByteArray) (Io.interface ByteArray) SrvState Unit :=
  RelayServer.layer ByteArray Sec

private def start : Time := Time.ofSeconds 1700000000
private def startUnix : UnixTime := UnixTime.ofSeconds 1700000000

private def key (n : Nat) : SecretKey Sec .node :=
  (FakeCrypto.entropyOfNat (1000 + n)).secretKey.1

private def relayKey : SecretKey Sec .node := key 0
private def relayPub : Pub := relayKey.publicKey
private def alice : Pub := (key 1).publicKey
private def bob : Pub := (key 2).publicKey
private def carol : Pub := (key 3).publicKey

private def hello : ByteArray := "hello".toUTF8

private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

private def flipLast (b : ByteArray) : ByteArray :=
  if h : 0 < b.size then
    let i := b.size - 1
    b.set i (b[i] + 1) (by omega)
  else b

private def setAt (arr : Array α) (i : Nat) (v : α) : Array α :=
  if h : i < arr.size then arr.set i v h else arr

private def streamOf (i : Nat) : StreamId := ⟨true, i.toUInt64⟩

/-- Events observed by a test client. -/
private inductive ClientEvent where
  | routed (id : UInt8) (peer : Pub)
  | online (peer : Pub) (up : Bool)
  | data (peer : Pub) (bytes : ByteArray)
  | oob (sender : Pub) (bytes : ByteArray)
  | onion (bytes : ByteArray)
  | pong (id : UInt64)
  deriving BEq, Repr

private inductive ClientStage where
  | handshaking (shared : SharedKey Sec) (link : SecretKey Sec .relaySession)
      (seed : NonceSeed ByteArray) (buffer : ByteArray)
  | ready (channel : Chan)
  | closed

private structure Client where
  stage : ClientStage
  connections : Std.TreeMap Pub UInt8 := {}
  byId : Std.TreeMap UInt8 Pub := {}
  autoPong : Bool := true
  pingsSeen : Nat := 0

private def Client.isReady (c : Client) : Bool :=
  c.stage matches .ready _

private def Client.start (secret : SecretKey Sec .node) (e : Entropy ByteArray Sec)
    (overrideConnectionPub : Option (PublicKey ByteArray .relaySession) := none) :
    Option (Client × ByteArray × Entropy ByteArray Sec) := do
  let shared ← secret.shared relayPub
  let (link, e) := e.secretKey (role := .relaySession)
  let (seed, e) := e.nonceSeed
  let shown := overrideConnectionPub.getD link.publicKey
  let (nonce, sealed, e) := shared.sealFresh (RelayHandshakeContents.mk shown seed.base) e
  let hs : RelayHandshake ByteArray .node := ⟨secret.publicKey, nonce, sealed⟩
  some ({ stage := .handshaking shared link seed .empty }, Wire.encode hs, e)

private def Client.write (c : Client) (pkt : Pkt) (important : Bool := false) :
    Client × Option ByteArray :=
  match c.stage with
  | .ready ch =>
    let (ch', out?) := ch.write pkt important
    ({ c with stage := .ready ch' }, out?)
  | _ => (c, none)

private def Client.applyPacket (c : Client) (pkt : Pkt) :
    Client × Array ClientEvent × Array ByteArray :=
  match pkt with
  | .connectionResponse id peer =>
    let c :=
      if id ≥ firstConnectionId then
        { c with connections := c.connections.insert peer id, byId := c.byId.insert id peer }
      else c
    (c, #[.routed id peer], #[])
  | .connected id =>
    match c.byId[id]? with
    | some peer => (c, #[.online peer true], #[])
    | none => (c, #[], #[])
  | .disconnected id =>
    match c.byId[id]? with
    | some peer => (c, #[.online peer false], #[])
    | none => (c, #[], #[])
  | .ping id =>
    let c := { c with pingsSeen := c.pingsSeen + 1 }
    if c.autoPong then
      let (c, out?) := c.write (.pong id) true
      (c, #[], match out? with | some b => #[b] | none => #[])
    else (c, #[], #[])
  | .pong id => (c, #[.pong id], #[])
  | .oobReceive sender bytes => (c, #[.oob sender bytes], #[])
  | .onionResponse bytes => (c, #[.onion bytes], #[])
  | .data id bytes =>
    match c.byId[id]? with
    | some peer => (c, #[.data peer bytes], #[])
    | none => (c, #[], #[])
  | .connectionRequest _ | .oobSend .. | .onionRequest .. =>
    ({ c with stage := .closed }, #[], #[])

private def Client.readFrames (c : Client) (ch : Chan) (bytes : ByteArray) :
    Client × Array ClientEvent × Array ByteArray :=
  let rec' : RelayReceived ByteArray Sec .node := ch.read bytes
  let init : Client × Array ClientEvent × Array ByteArray :=
    ({ c with stage := .ready rec'.channel }, #[], #[])
  let (c, evs, outs) := rec'.packets.foldl (init := init) fun (c, evs, outs) pkt =>
    let (c, e, o) := c.applyPacket pkt
    (c, evs ++ e, outs ++ o)
  let c := if rec'.broken then { c with stage := .closed } else c
  (c, evs, outs)

private def Client.receive (c : Client) (bytes : ByteArray) :
    Client × Array ClientEvent × Array ByteArray :=
  match c.stage with
  | .closed => (c, #[], #[])
  | .ready ch => c.readFrames ch bytes
  | .handshaking shared link seed buf =>
    let buf := buf ++ bytes
    if buf.size < relayHandshakeResponseSize then
      ({ c with stage := .handshaking shared link seed buf }, #[], #[])
    else
      let head := buf.extract 0 relayHandshakeResponseSize
      let rest := buf.extract relayHandshakeResponseSize buf.size
      let opened := do
        let w : RelayHandshakeResponse ByteArray ← Wire.decode head
        let h ← w.payload.open shared w.nonce
        let ls ← link.shared h.key
        some (RelayChannel.start ls seed h.nonce)
      match opened with
      | none => ({ c with stage := .closed }, #[], #[])
      | some ch => c.readFrames ch rest

private inductive Work where
  | toServer (stream : Nat) (bytes : ByteArray)
  | toClient (stream : Nat) (bytes : ByteArray)

private def recordIo : {γ : Type} → Io.Op ByteArray γ → Array (Io.Out ByteArray) →
    StepCtx ByteArray Sec → γ × Array (Io.Out ByteArray) × StepCtx ByteArray Sec
  | _, .send to data, outs, ctx => ((), outs.push (.send to data), ctx)
  | _, .broadcast port data, outs, ctx => ((), outs.push (.broadcast port data), ctx)
  | _, .connect stream addr, outs, ctx => ((), outs.push (.connect stream addr), ctx)
  | _, .write stream data, outs, ctx => ((), outs.push (.write stream data), ctx)
  | _, .close stream, outs, ctx => ((), outs.push (.close stream), ctx)

private structure World where
  server : SrvState
  keys : KeyRing ByteArray Sec
  entropy : Entropy ByteArray Sec
  clients : Array Client := #[]
  events : Array (Nat × ClientEvent) := #[]
  onions : Array (Nat × Nonce ByteArray × ByteArray) := #[]
  closed : Array Nat := #[]
  wrote : Array Work := #[]
  violations : Array String := #[]
  allIndexesValid : Bool := true
  now : Time := start
  pieces : Option Nat := none
  damage : ByteArray → ByteArray := id
  /-- When false, omit recording `.pong` events so 1024-ping flood tests stay compact. -/
  recordPongs : Bool := true

namespace World

private def mkNew (cfg : RelayServer.Config := {}) (seedNum : Nat := 1) : World :=
  let (handle, pub, keys) := KeyRing.empty.insertBox .node relayKey
  { server := RelayServer.init cfg handle pub
    keys
    entropy := FakeCrypto.entropyOfNat seedNum }

private def cut (w : World) (bytes : ByteArray) : Array ByteArray :=
  match w.pieces with
  | some n =>
    if n == 0 then #[bytes]
    else (Array.range ((bytes.size + n - 1) / n)).map fun i =>
      bytes.extract (i * n) ((i + 1) * n)
  | none => #[bytes]

private def applyOuts (w : World) (outs : Array (Io.Out ByteArray)) : World × Array Work :=
  outs.foldl (init := (w, #[])) fun (w, work) out =>
    match out with
    | .write stream bytes => (w, work.push (.toClient stream.number.toNat bytes))
    | .close stream => ({ w with closed := w.closed.push stream.number.toNat }, work)
    | _ => (w, work)

private def runServer (w : World)
    (h : Handler ByteArray Sec (Io.interface ByteArray) (RelayServer.Event ByteArray) SrvState α) :
    α × World × Array Work :=
  let ctx : StepCtx ByteArray Sec :=
    { clock := ⟨w.now, startUnix⟩, entropy := w.entropy, keys := w.keys }
  let (a, server, outs, ctx', evs) := Handler.run recordIo h w.server #[] ctx
  let onions := evs.foldl (init := w.onions) fun acc ev =>
    match ev with
    | .onionRequest stream nonce hop => acc.push (stream.number.toNat, nonce, hop)
  let sizesOk := (srvLayer.sizes server).all fun sz => sz.limit.all (sz.count ≤ ·)
  let valid := w.allIndexesValid && RelayServer.indexesValid server && sizesOk
  let w := { w with server, keys := ctx'.keys, entropy := ctx'.entropy, onions, allIndexesValid := valid }
  let (w, work) := w.applyOuts outs
  (a, w, work)

private def runQuiet (w : World)
    (h : Handler ByteArray Sec (Io.interface ByteArray) Empty SrvState α) :
    α × World × Array Work :=
  let ctx : StepCtx ByteArray Sec :=
    { clock := ⟨w.now, startUnix⟩, entropy := w.entropy, keys := w.keys }
  let (a, server, outs, ctx', _) := Handler.run recordIo h w.server #[] ctx
  let sizesOk := (srvLayer.sizes server).all fun sz => sz.limit.all (sz.count ≤ ·)
  let valid := w.allIndexesValid && RelayServer.indexesValid server && sizesOk
  let w := { w with server, keys := ctx'.keys, entropy := ctx'.entropy, allIndexesValid := valid }
  let (w, work) := w.applyOuts outs
  (a, w, work)

private def stepClient (w : World) (i : Nat) (bytes : ByteArray) : World × Array Work :=
  match w.clients[i]? with
  | none => (w, #[])
  | some c =>
    let (c, evs, outs) := c.receive bytes
    let evs := if w.recordPongs then evs else evs.filter fun | .pong _ => false | _ => true
    let events := evs.foldl (fun acc e => acc.push (i, e)) w.events
    let w := { w with clients := setAt w.clients i c, events }
    let work := outs.foldl (init := #[]) fun acc b =>
      acc ++ (w.cut (w.damage b)).map (.toServer i)
    (w, work)

private def pump (w : World) (work : Array Work) : World :=
  go 200000 w work.toList []
where
  go : Nat → World → List Work → List Work → World
    | 0, w, _, _ => w
    | _ + 1, w, [], [] => w
    | fuel + 1, w, [], back => go fuel w back.reverse []
    | fuel + 1, w, item :: front, back =>
      let w := { w with wrote := w.wrote.push item }
      let (w, more) :=
        match item with
        | .toServer i bytes => (w.runServer (srvLayer.handleEvent (.streamData (streamOf i) bytes))).2
        | .toClient i bytes => w.stepClient i bytes
      go fuel w front (more.toList.reverse ++ back)

private def hear (w : World) (ev : Io.Event ByteArray) : World :=
  let (_, w, work) := w.runServer (srvLayer.handleEvent ev)
  w.pump work

private def call (w : World) (op : RelayServer.Op ByteArray α) : World × α :=
  let (a, w, work) := w.runQuiet (srvLayer.call op)
  (w.pump work, a)

private def stop (w : World) : World :=
  let (_, w, work) := w.runQuiet srvLayer.stop
  w.pump work

/-- Wake the server and check that no deadline stays eligible at or before `now` right after
firing (before client replies arrive). -/
private def wakeChecked (w : World) : World :=
  let ((), w, work) := w.runServer srvLayer.handleTimer
  let earlyBad :=
    match srvLayer.earliest w.server with
    | some t => if t ≤ w.now then #[s!"early<=now:{t.us}<={w.now.us}"] else #[]
    | none => #[]
  let w := { w with violations := w.violations ++ earlyBad }
  w.pump work

private def after (w : World) (ms : Nat) : World :=
  { w with now := start + Duration.millis ms }

/-- Allocate a client and accept its stream without sending the handshake yet. -/
private def openOnly (w : World) (keyNum : Nat)
    (overrideConnectionPub : Option (PublicKey ByteArray .relaySession) := none) :
    World × Nat × ByteArray :=
  let i := w.clients.size
  match Client.start (key keyNum) w.entropy overrideConnectionPub with
  | none => (w, i, .empty)
  | some (c, hs, e) =>
    let w := { w with clients := w.clients.push c, entropy := e }
    let w := w.hear (.accepted (streamOf i))
    (w, i, hs)

private def sendRaw (w : World) (i : Nat) (bytes : ByteArray) : World :=
  w.pump ((w.cut (w.damage bytes)).map (.toServer i))

/-- Accept a client stream and deliver its handshake (leaves it unconfirmed). -/
private def connect (w : World) (keyNum : Nat) : World :=
  let (w, i, hs) := w.openOnly keyNum
  w.sendRaw i hs

/-- Send one encrypted packet from client `i`. -/
private def send (w : World) (i : Nat) (pkt : Pkt) (important : Bool := false) : World :=
  match w.clients[i]? with
  | none => w
  | some c =>
    let (c, out?) := c.write pkt important
    let w := { w with clients := setAt w.clients i c }
    match out? with
    | some b => w.sendRaw i b
    | none => w

/-- Send several encrypted packets from client `i` in one `streamData` chunk. -/
private def sendBatch (w : World) (i : Nat) (pkts : Array Pkt) : World :=
  match w.clients[i]? with
  | none => w
  | some c =>
    let (c, buf) := pkts.foldl (init := (c, ByteArray.empty)) fun (c, buf) pkt =>
      let (c, out?) := c.write pkt true
      (c, match out? with | some b => buf ++ b | none => buf)
    let w := { w with clients := setAt w.clients i c }
    w.sendRaw i buf

/-- Send `n` pings in one chunk from client `i` (used to fill `waiting`). -/
private def floodPings (w : World) (i : Nat) (n : Nat) : World :=
  let pkts := (Array.range n).map fun k => (RelayPacket.ping (k + 100).toUInt64 : Pkt)
  let saved := w.recordPongs
  let w := ({ w with recordPongs := false }).sendBatch i pkts
  { w with recordPongs := saved }

private def confirm (w : World) (i : Nat) (pingId : UInt64 := 1) : World :=
  w.send i (.ping pingId) true

private def route (w : World) (i : Nat) (peer : Pub) : World :=
  w.send i (.connectionRequest peer) true

private def unroute (w : World) (i : Nat) (peer : Pub) : World :=
  match w.clients[i]? with
  | none => w
  | some c =>
    match c.connections[peer]? with
    | none => w
    | some id =>
      let c := { c with connections := c.connections.erase peer, byId := c.byId.erase id }
      ({ w with clients := setAt w.clients i c }).send i (.disconnected id) true

private def sendData (w : World) (i : Nat) (peer : Pub) (bytes : ByteArray) : World :=
  match w.clients[i]?.bind (·.connections[peer]?) with
  | some id => w.send i (.data id bytes) false
  | none => w

private def setAutoPong (w : World) (i : Nat) (on : Bool) : World :=
  match w.clients[i]? with
  | some c => { w with clients := setAt w.clients i { c with autoPong := on } }
  | none => w

private def ready (w : World) (i : Nat) : Bool :=
  (w.clients[i]?).any (·.isReady)

private def eventsOf (w : World) (i : Nat) : Array ClientEvent :=
  w.events.filterMap fun (j, e) => if i == j then some e else none

private def onlineEvents (w : World) : Array (Nat × Pub × Bool) :=
  w.events.filterMap fun
    | (i, .online p up) => some (i, p, up)
    | _ => none

private def onlineAndData (w : World) (i : Nat) : Array ClientEvent :=
  (w.eventsOf i).filter fun
    | .online .. | .data .. => true
    | _ => false

private def sizeOf (w : World) (name : String) : Option (Nat × Option Nat) :=
  (srvLayer.sizes w.server).findSome? fun sz =>
    if sz.name == name then some (sz.count, sz.limit) else none

private def sizeBytesOf (w : World) (name : String) : Option Nat :=
  (srvLayer.sizes w.server).findSome? fun sz =>
    if sz.name == name then sz.bytes else none

private def countOf (w : World) (type : UInt8) : PacketCount :=
  (srvLayer.counts w.server)[type]?.getD {}

private def clearEvents (w : World) : World :=
  { w with events := #[] }

end World

private def mkTwo : World :=
  ((World.mkNew).connect 1).connect 2

private def mkConfirmed : World :=
  (mkTwo.confirm 0 11).confirm 1 22

private def mkJoined : World :=
  (mkConfirmed.route 0 bob).route 1 alice

private def mkChannelPair : Option (Chan × Chan) := do
  let e := FakeCrypto.entropyOfNat 777
  let (skA, e) := e.secretKey (role := .relaySession)
  let (skB, e) := e.secretKey (role := .relaySession)
  let (seedA, e) := e.nonceSeed
  let (seedB, _) := e.nonceSeed
  let shared ← skA.shared (skB.publicKey (β := ByteArray))
  some (RelayChannel.start shared seedA seedB.base, RelayChannel.start shared seedB seedA.base)

private def channelChecks : List Check :=
  match mkChannelPair with
  | none => [holds "channel pair constructed" false]
  | some (a, b) =>
    -- `setBlocked true` idempotence.
    let a1 := a.setBlocked true
    let (a2, o1) := a1.write (.ping 1 : Pkt) true
    let (a2, o2) := a2.write (.ping 2 : Pkt) true
    let (a2, o3) := a2.write (.ping 3 : Pkt) true
    let (a2, oData) := a2.write (.data 16 hello : Pkt) false
    let a3 := a2.setBlocked true
    let aFull := (List.range maxRelayWaiting).foldl
      (fun ch k => (ch.write (.ping k.toUInt64 : Pkt) true).1) a1
    let aFullAgain := aFull.setBlocked true
    let aOpen := a3.setBlocked false
    -- Oversized-packet nonce preservation.
    let nonceBefore := a.sender.next
    let (aOver, overOut) := a.write (.data 16 (zeros maxRelayPlain) : Pkt) true
    let (aExact, exactOut) := aOver.write (.data 16 (zeros (maxRelayPlain - 1)) : Pkt) false
    let (_, nextOut) := aExact.write (.data 16 hello : Pkt) false
    let wire := exactOut.getD .empty ++ nextOut.getD .empty
    let recv : RelayReceived ByteArray Sec .node := b.read wire
    let gotSizes := recv.packets.map fun
      | .data id d => (id, d.size)
      | p => (p.type, 0)
    -- L5: a few zero-length frames are skipped, but > 64 consecutive zero frames break the channel.
    let fewZeros : ByteArray := ByteArray.mk (Array.replicate 4 0) ++ exactOut.getD .empty
    let recvFew : RelayReceived ByteArray Sec .node := b.read fewZeros
    let zeroFlood : ByteArray := ByteArray.mk (Array.replicate 130 0)
    let recvZeroFlood : RelayReceived ByteArray Sec .node := b.read zeroFlood
    [ holds "blocked accepts important and drops data"
        (o1.isSome && o2.isSome && o3.isSome && oData.isNone)
    , equal "setBlocked true keeps waiting count" (a2.waiting, a3.waiting) (3, 3)
    , holds "setBlocked true stays blocked" (!a3.canWriteData)
    , holds "setBlocked true at cap stays full"
        (!aFull.canWriteImportant && !aFullAgain.canWriteImportant && aFullAgain.waiting == maxRelayWaiting)
    , holds "setBlocked false resets waiting" (aOpen.canWriteData && aOpen.waiting == 0)
    , holds "oversized packet rejected" overOut.isNone
    , equal "oversized packet preserves sender nonce" aOver.sender.next nonceBefore
    , holds "exact max plaintext accepted" exactOut.isSome
    , holds "receiver stays in sync after oversized reject" (!recv.broken)
    , equal "receiver decodes subsequent frames" gotSizes #[(16, maxRelayPlain - 1), (16, hello.size)]
    , holds "L5: a few zero-length frames are skipped cleanly" (!recvFew.broken && recvFew.packets.isEmpty == false)
    , holds "L5: excessive consecutive zero-length frames mark channel broken" recvZeroFlood.broken ]

private def coreChecks : List Check :=
  let two := mkTwo
  let handshakes := two.wrote.map fun
    | .toServer _ b => (true, b.size)
    | .toClient _ b => (false, b.size)
  let conf := mkConfirmed
  let oneSided := conf.route 0 bob
  let oneSidedData := oneSided.sendData 0 bob hello
  let joined := mkJoined
  let dupRoute := joined.clearEvents.route 0 bob
  let selfRoute := joined.clearEvents.route 0 alice
  let talked := joined.sendData 0 bob hello
  let smallData := ({ joined with pieces := some 1 }).sendData 0 bob hello
  let smallHs := (({ World.mkNew with pieces := some 1 }).connect 1).confirm 0 7
  let left := joined.unroute 1 alice
  let back := left.route 1 alice
  let ignoredDisc := ((joined.clearEvents.send 0 (.disconnected 0)).send 0 (.disconnected 15)).send 0 (.disconnected 99)
  let ignoredConn := joined.clearEvents.send 0 (.connected 16)
  -- Self-key client (`client == nodePub`).
  let selfWorld := (((World.mkNew.connect 0).connect 1).confirm 0 1).confirm 1 2
  let selfJoined := ((selfWorld.route 0 alice).route 1 relayPub).sendData 0 alice hello
  -- Route table limit (240 routes).
  let fullRoutes := (List.range maxConnectionIds).foldl
    (fun w k => w.route 0 (key (100 + k)).publicKey) (World.mkNew.connect 1 |>.confirm 0 1)
  let overflowPeer := (key 500).publicKey
  let overRoute := fullRoutes.clearEvents.route 0 overflowPeer
  -- OOB packets.
  let oobOk := ((conf.clearEvents.send 0 (.oobSend bob (zeros 1))).send 0 (.oobSend bob hello)).send
    0 (.oobSend bob (zeros maxOobData))
  let oobMiss := conf.send 0 (.oobSend carol hello)
  let oobEmpty := conf.send 0 (.oobSend bob .empty)
  let oobHuge := conf.send 0 (.oobSend bob (zeros (maxOobData + 1)))
  -- Onion packets (TCP_server.c:771 rejects hop.size <= 134; valid Hop is >= 154).
  let nonce := (FakeCrypto.entropyOfNat 5).nonce.1
  let hop154 := zeros 154
  let hop135 := zeros 135
  let onionOk := (conf.send 0 (.onionRequest nonce hop154)).send 0 (.onionRequest nonce hop135)
  let onionShort134 := conf.send 0 (.onionRequest nonce (zeros 134))
  let onionShort24 := conf.send 0 (.onionRequest nonce (zeros 24))
  let (answered, deliveredOk) := onionOk.clearEvents.call (.deliverOnion (streamOf 0) hello)
  let (_, deliveredUnknown) := conf.call (.deliverOnion (streamOf 99) hello)
  let (_, deliveredUnconf) := two.call (.deliverOnion (streamOf 0) hello)
  let (_, deliveredOut) := conf.call (.deliverOnion ⟨false, 0⟩ hello)
  -- Empty `.data` and protocol violations.
  let emptyData := joined.clearEvents.sendData 0 bob .empty
  let broken := ({ joined with damage := flipLast }).sendData 0 bob hello
  let stranger := conf.send 0 (.data 16 hello)
  let badResp := conf.send 0 (.connectionResponse 16 bob)
  let badOob := conf.send 0 (.oobReceive bob hello)
  let badOnion := conf.send 0 (.onionResponse hello)
  let badHs := ({ World.mkNew with damage := flipLast }).connect 1
  let (wZero, iZero, hsZero) := World.mkNew.openOnly 1 (some (PublicKey.zero .relaySession))
  let zeroLink := wZero.sendRaw iZero hsZero
  -- Trailing bad frame right after handshake closes the stream.
  let (wTrail, iTrail, hsTrail) := World.mkNew.openOnly 1
  let trailBad := wTrail.sendRaw iTrail (hsTrail ++ ByteArray.mk #[0x00, 0x05, 1, 2, 3, 4, 5])
  [ equal "handshake sizes" handshakes #[(true, 128), (false, 96), (true, 128), (false, 96)]
  , holds "both clients ready" (two.ready 0 && two.ready 1)
  , equal "unconfirmed before first packet" (RelayServer.clientCount two.server) 0
  , equal "unconfirmed size reported" (two.sizeOf "unconfirmed") (some (2, some 256))
  , equal "confirmed after first packet" (RelayServer.clientCount conf.server) 2
  , equal "first pings answered" (conf.eventsOf 0, conf.eventsOf 1) (#[.pong 11], #[.pong 22])
  , equal "one-sided route tells nobody" oneSided.onlineEvents #[]
  , holds "one-sided data dropped without close"
      (oneSidedData.closed.isEmpty && (oneSidedData.onlineAndData 1).isEmpty)
  , equal "mutual route tells both" joined.onlineEvents #[(1, alice, true), (0, bob, true)]
  , equal "duplicate route returns same id" (dupRoute.eventsOf 0) #[.routed 16 bob]
  , equal "self route denied with id 0" (selfRoute.eventsOf 0) #[.routed 0 alice]
  , equal "data arrives with sender" (talked.onlineAndData 1) #[.online alice true, .data alice hello]
  , equal "data one byte at a time" (smallData.onlineAndData 1) #[.online alice true, .data alice hello]
  , holds "handshake one byte at a time"
      (smallHs.ready 0 && RelayServer.clientCount smallHs.server == 1 && smallHs.eventsOf 0 == #[.pong 7])
  , equal "unroute notifies peer" (left.onlineAndData 0) #[.online bob true, .online bob false]
  , equal "reroute reconnects peer" (back.onlineAndData 0)
      #[.online bob true, .online bob false, .online bob true]
  , holds "unknown and reserved disconnect ignored"
      (ignoredDisc.closed.isEmpty && ignoredDisc.events.isEmpty)
  , holds "client-to-server connected ignored"
      (ignoredConn.closed.isEmpty && ignoredConn.events.isEmpty)
  , holds "self-key client allowed"
      (selfJoined.closed.isEmpty && selfJoined.onlineAndData 1 == #[.online relayPub true, .data relayPub hello])
  , holds "241st route denied without close"
      (overRoute.closed.isEmpty && overRoute.eventsOf 0 == #[.routed 0 overflowPeer])
  , equal "oob valid sizes delivered" (oobOk.eventsOf 1)
      #[.oob alice (zeros 1), .oob alice hello, .oob alice (zeros maxOobData)]
  , equal "oob to unknown peer ignored" oobMiss.closed #[]
  , equal "empty oob closes sender" oobEmpty.closed #[0]
  , equal "oversized oob closes sender" oobHuge.closed #[0]
  , equal "onion requests emitted" (onionOk.onions.map fun (s, n, h) => (s, n == nonce, h.size))
      #[(0, true, 154), (0, true, 135)]
  , holds "onion hop 134 closes sender" (onionShort134.closed == #[0] && onionShort134.onions.isEmpty)
  , holds "onion hop 24 closes sender" (onionShort24.closed == #[0] && onionShort24.onions.isEmpty)
  , holds "deliverOnion to confirmed client"
      (deliveredOk && answered.eventsOf 0 == #[.onion hello])
  , holds "deliverOnion rejects unknown/unconfirmed/outgoing"
      (!deliveredUnknown && !deliveredUnconf && !deliveredOut)
  , equal "empty data closes sender only" emptyData.closed #[0]
  , equal "empty data not forwarded to peer" (emptyData.eventsOf 1) #[.online alice false]
  , equal "damaged frame closes sender" broken.closed #[0]
  , equal "data on unassigned route closes sender" stranger.closed #[0]
  , equal "server-only packets close sender"
      (badResp.closed, badOob.closed, badOnion.closed) (#[0], #[0], #[0])
  , equal "bad handshake closes stream" badHs.closed #[0]
  , equal "low-order relay key closes stream" zeroLink.closed #[0]
  , equal "trailing broken frame closes stream" trailBad.closed #[0] ]

private def timerAndLifecycleChecks : List Check :=
  let conf := mkConfirmed
  let wake0 := srvLayer.latest conf.server
  let early0 := srvLayer.earliest conf.server
  let tooEarly := (conf.after 27999).wakeChecked
  let pinged := (conf.after 30000).wakeChecked
  let alive := ((pinged.after 39999).wakeChecked.after 40000).wakeChecked
  let silent0 := ((conf.setAutoPong 0 false).setAutoPong 1 false)
  let silentPing := (silent0.after 30000).wakeChecked
  let silentLate := (silentPing.after 39999).wakeChecked
  let silentDead := (silentLate.after 40000).wakeChecked
  -- Shared wake-up with 2 s slack window.
  let c1 := (World.mkNew.connect 1).confirm 0 1
  let c2 := ((c1.after 1000).connect 2).confirm 1 2
  let shared := (c2.after 30000).wakeChecked
  -- Pong and ping edge cases.
  let pongZero := conf.send 0 (.pong 0)
  let pingZero := conf.send 0 (.ping 0)
  let wrongPong := (silentPing.send 0 (.pong 0xdeadbeef)).after 40000 |>.wakeChecked
  -- Clock jump while a ping is awaiting a pong: timeout wins over pingInterval.
  let jumped := (silentPing.after 100000).wakeChecked
  let jumpedPings0 := (jumped.clients[0]?).map (·.pingsSeen)
  -- Clock jump while idle (no ping in flight): sends one ping and waits 10 s.
  let idleJump := (silent0.after 100000).wakeChecked
  -- Zero-duration config still satisfies the `fire` law.
  let zeroCfg : RelayServer.Config :=
    { pingInterval := .zero, pingTimeout := .zero, handshakeTimeout := .zero }
  let (z1, _, _) := (((World.mkNew zeroCfg).connect 1).confirm 0 1 |>.setAutoPong 0 false).openOnly 2
  let z2 := z1.wakeChecked
  let z3 := (z2.after 1).wakeChecked
  let z4 := (z3.after 2).wakeChecked
  -- Duplicate-key kick and replay protection.
  let joined := mkJoined
  let dupUnconf := joined.connect 1
  let dupConf := dupUnconf.confirm 2 33
  let dupLateClose := dupConf.hear (.streamClosed (streamOf 0))
  -- `maxClients` cap: duplicate succeeds, new distinct key rejected.
  let capW := ((((World.mkNew { maxClients := 1 }).connect 1).confirm 0 1).connect 2).confirm 1 2
  let capDup := (capW.connect 1).confirm 2 3
  -- Pending handshake timeouts (no reset on trickle byte).
  let (g0, gi, ghs) := World.mkNew.openOnly 1
  let gTrickle := (g0.after 5000).sendRaw gi (ghs.extract 0 1)
  let gBefore := (gTrickle.after 9999).wakeChecked
  let gAfter := (gBefore.after 10000).wakeChecked
  let u0 := World.mkNew.connect 1
  let uBefore := (u0.after 9999).wakeChecked
  let uAfter := (uBefore.after 10000).wakeChecked
  -- `unconfirmed` eviction: stream 0 has the smallest ID and finishes its
  -- handshake last; stream 1 (oldest in `unconfirmed`) is evicted, not 0.
  let (e0, _, hs0) := (World.mkNew { maxPending := 2 }).openOnly 1
  let (e1, _, hs1) := e0.openOnly 2
  let e2 := e1.sendRaw 1 hs1 -- unconfirmed: [1] (seq 2), handshaking: [0]
  let (e3, _, hs2) := e2.openOnly 3
  let e4 := e3.sendRaw 2 hs2 -- unconfirmed: [1, 2], handshaking: [0]
  let e5 := e4.sendRaw 0 hs0 -- evicts 1 (oldest), keeps 0 and 2
  let e6 := e5.confirm 0 9
  -- Also verify entry order beats `StreamId` order when 1 finishes before 0.
  let (o0, _, ohs0) := (World.mkNew { maxPending := 2 }).openOnly 1
  let (o1, _, ohs1) := o0.openOnly 2
  let o2 := ((o1.sendRaw 1 ohs1).after 1).sendRaw 0 ohs0 -- unconfirmed: 1 then 0
  let o3 := o2.connect 3 -- evicts 1 (entered first), not 0 (smaller ID)
  -- `handshaking` eviction and `maxPending = 0`.
  let (ge0, _, _) := (World.mkNew { maxPending := 2 }).openOnly 1
  let (ge1, _, _) := ge0.openOnly 2
  let (ge2, _, _) := ge1.openOnly 3
  let (gz, _, _) := (World.mkNew { maxPending := 0 }).openOnly 1
  -- Ignored `Io.Event`s (outgoing streams and non-stream events).
  let addr : SocketAddr := ⟨.v4 (Bytes.zero 4), 33445⟩
  let node : NodeInfo ByteArray := ⟨addr, carol⟩
  let ign := ((((((conf.hear (.accepted ⟨false, 0⟩))
    |>.hear (.streamData ⟨false, 0⟩ (zeros 200)))
    |>.hear (.streamClosed ⟨false, 0⟩))
    |>.hear (.streamWritable ⟨false, 0⟩ false))
    |>.hear (.datagram addr hello))
    |>.hear (.bootstrap node))
    |>.hear (.addRelay node)
  let (_, ignDeliver) := ign.call (.deliverOnion (streamOf 0) hello)
  -- `counts`, `sizes`, and `stop`.
  let talked := joined.sendData 0 bob hello
  let (st0, _, _) := (joined.connect 3).openOnly 4 -- clients: 0,1; unconfirmed: 2; handshaking: 3
  let stSizes := (st0.sizeOf "handshaking", st0.sizeOf "unconfirmed", st0.sizeOf "clients")
  let stopped := st0.stop
  let allViolations :=
    tooEarly.violations ++ alive.violations ++ silentDead.violations ++ shared.violations
      ++ wrongPong.violations ++ jumped.violations ++ idleJump.violations
      ++ z4.violations ++ gAfter.violations ++ uAfter.violations
  let allValid :=
    alive.allIndexesValid && silentDead.allIndexesValid && jumped.allIndexesValid
      && dupLateClose.allIndexesValid && e6.allIndexesValid && o3.allIndexesValid
      && stopped.allIndexesValid && z4.allIndexesValid
  [ equal "initial ping latest and earliest" (early0, wake0)
      (some (start + Duration.seconds 28), some (start + Duration.seconds 30))
  , equal "no ping before early window" ((tooEarly.clients[0]?).map (·.pingsSeen)) (some 0)
  , holds "answered ping stays alive"
      (alive.closed.isEmpty && srvLayer.latest alive.server == some (start + Duration.seconds 60))
  , holds "unanswered ping alive at 39999 ms" silentLate.closed.isEmpty
  , equal "unanswered ping closed at 40000 ms" silentDead.closed.size 2
  , equal "clients within 2 s share wake-up"
      ((shared.clients[0]?).map (·.pingsSeen), (shared.clients[1]?).map (·.pingsSeen))
      (some 1, some 1)
  , equal "pong 0 closes client" pongZero.closed #[0]
  , equal "ping 0 closes client" pingZero.closed #[0]
  , equal "mismatched pong ignored and still times out" wrongPong.closed.size 2
  , holds "clock jump times out pending ping without resending"
      (jumped.closed.size == 2 && jumpedPings0 == some 1)
  , holds "clock jump while idle sends one ping"
      (idleJump.closed.isEmpty && (idleJump.clients[0]?).map (·.pingsSeen) == some 1
        && srvLayer.latest idleJump.server == some (start + Duration.seconds 110))
  , holds "zero-duration config fires and closes cleanly" (z4.closed == #[1, 0])
  , holds "unconfirmed duplicate does not kick active client"
      (dupUnconf.closed.isEmpty && dupUnconf.onlineAndData 1 == #[.online alice true])
  , equal "confirmed duplicate closes older stream" dupConf.closed #[0]
  , equal "peer hears older duplicate disconnect" (dupConf.onlineAndData 1)
      #[.online alice true, .online alice false]
  , holds "late streamClosed ignores replaced stream"
      (dupLateClose.closed == #[0] && RelayServer.clientCount dupLateClose.server == 2)
  , holds "maxClients rejects new key and allows duplicate"
      (capW.closed == #[1] && capDup.closed == #[1, 0] && RelayServer.clientCount capDup.server == 1)
  , holds "handshaking timeout is 10 s without trickle reset"
      (gBefore.closed.isEmpty && gAfter.closed == #[0])
  , holds "unconfirmed timeout is 10 s"
      (uBefore.closed.isEmpty && uAfter.closed == #[0])
  , holds "unconfirmed eviction never evicts new smaller stream id"
      (e5.closed == #[1] && e6.closed == #[1] && RelayServer.clientCount e6.server == 1)
  , equal "unconfirmed eviction follows entry order" o3.closed #[1]
  , equal "handshaking eviction closes oldest" ge2.closed #[0]
  , equal "maxPending 0 closes immediately" gz.closed #[0]
  , holds "outgoing and non-stream events ignored"
      (ign.closed.isEmpty && ign.sizeOf "handshaking" == some (0, some 256)
        && RelayServer.clientCount ign.server == 2 && ignDeliver)
  , equal "counts track ping/pong/data tx and rx"
      (talked.countOf 4, talked.countOf 5, talked.countOf firstConnectionId)
      (⟨2, 18⟩, ⟨2, 18⟩, ⟨2, 12⟩)
  , equal "sizes report all three tables" stSizes
      (some (1, some 256), some (1, some 256), some (2, some 32768))
  , holds "stop closes all streams and clears state"
      (stopped.closed == #[3, 2, 0, 1] && RelayServer.clientCount stopped.server == 0
        && srvLayer.latest stopped.server == none)
  , equal "fire law violations (timers)" allViolations #[]
  , holds "timer queue indexes valid (timers)" allValid ]

private def backpressureChecks : List Check :=
  -- `blocked` during `handshaking` carries into `RelayChannel.start` and counts the handshake
  -- response.
  let (bg0, bgi, bghs) := World.mkNew.openOnly 1
  let bgHs := (bg0.hear (.streamWritable (streamOf bgi) false)).sendRaw bgi bghs
  let bgHsState := (bgHs.server.unconfirmed.get? (streamOf bgi)).map fun u =>
    (u.channel.blocked, u.channel.waiting)
  let bgUnblock := bgHs.hear (.streamWritable (streamOf bgi) true)
  let bgUnblockState := (bgUnblock.server.unconfirmed.get? (streamOf bgi)).map fun u =>
    (u.channel.blocked, u.channel.waiting)
  let bg1 := bgHs.confirm bgi 1
  let bg1State := (bg1.server.clients.get? alice).map fun g =>
    (g.channel.blocked, g.channel.waiting)
  let bgFull := bg1.floodPings bgi (maxRelayWaiting - 2)
  let bgOver := bgFull.send bgi (.ping 9999) true
  let (bg2, bgDrop) := bg1.call (.deliverOnion (streamOf bgi) hello)
  let (bg3, bgSend) := (bg2.hear (.streamWritable (streamOf bgi) true)).call (.deliverOnion (streamOf bgi) hello)
  -- `blocked` during `unconfirmed` carries into `confirm`.
  let bu0 := World.mkNew.connect 1
  let bu1 := (bu0.hear (.streamWritable (streamOf 0) false)).confirm 0 1
  let (_, buDrop) := bu1.call (.deliverOnion (streamOf 0) hello)
  -- Blocked confirmed client with `waiting == maxRelayWaiting`: no busy-loop on ping.
  let joined := mkJoined
  let stuck := (joined.hear (.streamWritable (streamOf 0) false)).floodPings 0 maxRelayWaiting
  let stuckData := stuck.clearEvents.sendData 1 alice hello
  let stuckAt30 := (stuck.after 30000).wakeChecked
  let writesAt30 := stuckAt30.wrote.size
  let stuckAt39 := (stuckAt30.after 39999).wakeChecked
  let stuckAt40 := (stuckAt39.clearEvents.after 40000).wakeChecked
  -- Recovery when room returns before `timeoutAt`.
  let recovered := (stuckAt30.after 35000).hear (.streamWritable (streamOf 0) true)
  let recoveredLater := (recovered.after 45000).wakeChecked
  -- Clock jump while blocked and full closes immediately.
  let stuckJump := (stuck.after 45000).wakeChecked
  -- `writeImportant` failure on `.pong` closes client and skips trailing packet.
  let pongFail := stuck.clearEvents.sendBatch 0 #[.ping 9999, .oobSend bob hello]
  -- `writeImportant` failure on `.connectionResponse` closes client and notifies peer.
  let routeFail := stuck.clearEvents.route 0 carol
  -- `writeImportant` failure on `.connected` for requester (1023 waiting:
  -- `connectionResponse` is 1024th, `connected` is 1025th and fails).
  let half := mkConfirmed.route 0 bob
  let bob1023 := (half.hear (.streamWritable (streamOf 1) false)).floodPings 1 (maxRelayWaiting - 1)
  let connFailClient := bob1023.clearEvents.route 1 alice
  -- `writeImportant` failure on `.connected` for waiting peer (Alice at 1024).
  let alice1024 := (half.hear (.streamWritable (streamOf 0) false)).floodPings 0 maxRelayWaiting
  let connFailPeer := alice1024.clearEvents.route 1 alice
  -- Cascading `writeImportant` failure on `.disconnected`: A - B - C, B stuck, A closes.
  let three := (mkJoined.connect 3).confirm 2 33
  let chain := (three.route 1 carol).route 2 bob
  let bStuck := (chain.hear (.streamWritable (streamOf 1) false)).floodPings 1 maxRelayWaiting
  let cascade := bStuck.clearEvents.hear (.streamClosed (streamOf 0))
  let allViolations :=
    stuckAt40.violations ++ recoveredLater.violations ++ stuckJump.violations
  let allValid :=
    stuckAt40.allIndexesValid && recoveredLater.allIndexesValid && stuckJump.allIndexesValid
      && pongFail.allIndexesValid && connFailClient.allIndexesValid
      && connFailPeer.allIndexesValid && cascade.allIndexesValid
  [ holds "blocked during handshaking preserved until writable"
      (!bgDrop && bgSend && bg3.eventsOf 0 == #[.pong 1, .onion hello])
  , equal "blocked handshake response counted in waiting budget"
      (bgHsState, bg1State, bgUnblockState) (some (true, 1), some (true, 2), some (false, 0))
  , holds "blocked handshake response reduces remaining important-write budget by 1"
      (bgFull.closed.isEmpty && bgOver.closed == #[bgi])
  , holds "blocked during unconfirmed preserved" (!buDrop && bu1.eventsOf 0 == #[.pong 1])
  , holds "1024 important pongs stay open and data drops"
      (stuck.closed.isEmpty && (stuckData.eventsOf 0).isEmpty && stuckData.closed.isEmpty)
  , holds "blocked ping sets timeout at 40 s without busy-loop"
      (stuckAt30.closed.isEmpty
        && srvLayer.earliest stuckAt30.server == some (start + Duration.seconds 40)
        && srvLayer.latest stuckAt30.server == some (start + Duration.seconds 40))
  , holds "blocked ping stays quiet before 40 s"
      (stuckAt39.closed.isEmpty && stuckAt39.wrote.size == writesAt30)
  , holds "blocked ping closes at 40 s and notifies peer"
      (stuckAt40.closed == #[0] && stuckAt40.eventsOf 1 == #[.online alice false])
  , holds "blocked ping recovers when stream becomes writable"
      (recoveredLater.closed.isEmpty && (recovered.clients[0]?).map (·.pingsSeen) == some 1)
  , equal "blocked ping closes on clock jump past timeout" stuckJump.closed #[0]
  , holds "failed pong closes client and skips trailing oob"
      (pongFail.closed == #[0] && pongFail.eventsOf 1 == #[.online alice false])
  , holds "failed connectionResponse closes client and notifies peer"
      (routeFail.closed == #[0] && routeFail.eventsOf 1 == #[.online alice false])
  , holds "failed connected on requester sends no spurious disconnect"
      (connFailClient.closed == #[1] && (connFailClient.eventsOf 0).isEmpty)
  , holds "failed connected on peer closes peer and disconnects requester"
      (connFailPeer.closed == #[0]
        && connFailPeer.eventsOf 1 == #[.routed 16 alice, .online alice true, .online alice false])
  , holds "failed disconnected cascades to stuck peer's neighbours"
      (cascade.closed == #[1] && cascade.eventsOf 2 == #[.online bob false])
  , equal "fire law violations (backpressure)" allViolations #[]
  , holds "timer queue indexes valid (backpressure)" allValid ]

private def rateLimitAndSizeChecks : List Check :=
  let burst := RelayServer.requestBurst
  let conf := mkConfirmed.clearEvents
  let oobBatch (n : Nat) : Array Pkt :=
    (Array.range n).map fun _ => .oobSend bob hello
  let countOob (w : World) (i : Nat) : Nat :=
    ((w.eventsOf i).filter fun | .oob .. => true | _ => false).size
  let oobFlood := conf.sendBatch 0 (oobBatch (burst + 7))
  let bobOob := oobFlood.clearEvents.send 1 (.oobSend alice hello)
  let oobAt4 := (oobFlood.clearEvents.after 4).sendBatch 0 (oobBatch 1)
  let oobAt5 := (oobAt4.clearEvents.after 5).sendBatch 0 (oobBatch 2)
  let oobAt15 := (oobAt5.clearEvents.after 15).sendBatch 0 (oobBatch 3)
  let oobRefilled := (oobAt15.clearEvents.after 2000).sendBatch 0 (oobBatch (burst + 5))
  let oobBadWhileEmpty := oobFlood.send 0 (.oobSend bob .empty)
  let nonce := (FakeCrypto.entropyOfNat 17).nonce.1
  let onionBatch (n : Nat) : Array Pkt :=
    (Array.range n).map fun _ => .onionRequest nonce (zeros 154)
  let onionFlood := oobFlood.sendBatch 0 (onionBatch (burst + 5))
  let onionAt10 := (onionFlood.after 10).sendBatch 0 (onionBatch 3)
  let onionBadWhileEmpty := onionFlood.send 0 (.onionRequest nonce (zeros 134))
  -- Partial buffers and route counts in `sizes`.
  let maxPartialFrame : ByteArray := ByteArray.mk #[0x08, 0x00] ++ zeros (maxRelayPacket - 1)
  let (sz0, gi, ghs) := (mkJoined.connect 3).openOnly 4
  let sz1 := sz0.sendRaw gi (ghs.extract 0 (relayHandshakeSize - 1))
  let sz2 := sz1.sendRaw 2 (ByteArray.mk #[0x00, 0x20, 1, 2, 3])
  let sz3 := sz2.sendRaw 0 maxPartialFrame
  let szUnrouted := mkJoined.unroute 1 alice
  let szStopped := sz3.stop
  let wantBufLimit := 256 * (relayHandshakeSize - 1) + (256 + 32768) * (2 + maxRelayPacket - 1)
  let wantBufTotal := (relayHandshakeSize - 1) + 5 + (2 + maxRelayPacket - 1)
  -- Fill one slot per stage to the maximum partial buffer size.
  let tight0 := (((World.mkNew { maxPending := 1, maxClients := 1 }).connect 1).confirm 0 1).connect 2
  let (tight1, tgi, tghs) := tight0.openOnly 3
  let tight2 := ((tight1.sendRaw tgi (tghs.extract 0 (relayHandshakeSize - 1)))
    |>.sendRaw 1 maxPartialFrame)
    |>.sendRaw 0 maxPartialFrame
  let tightLimit := (relayHandshakeSize - 1) + 2 * (2 + maxRelayPacket - 1)
  let allValid :=
    oobRefilled.allIndexesValid && onionAt10.allIndexesValid && sz3.allIndexesValid
      && szStopped.allIndexesValid && tight2.allIndexesValid
  [ equal "oob burst bounded without closing sender"
      (countOob oobFlood 1, oobFlood.closed) (burst, #[])
  , equal "oob rate limit is per client" (countOob bobOob 0) 1
  , equal "oob tokens refill at 1 per 5 ms up to burst"
      (countOob oobAt4 1, countOob oobAt5 1, countOob oobAt15 1, countOob oobRefilled 1)
      (0, 1, 2, burst)
  , equal "empty oob still closes when rate-limited" oobBadWhileEmpty.closed #[0]
  , equal "onion burst is separate and bounded without close"
      (onionFlood.onions.size, onionFlood.closed) (burst, #[])
  , equal "onion tokens refill after 10 ms" onionAt10.onions.size (burst + 2)
  , equal "short onion hop still closes when rate-limited" onionBadWhileEmpty.closed #[0]
  , equal "sizes report connections and disconnect updates count"
      (sz3.sizeOf "connections", szUnrouted.sizeOf "connections")
      (some (2, some (32768 * maxConnectionIds)), some (1, some (32768 * maxConnectionIds)))
  , equal "sizes report per-stage buffer bytes"
      (sz3.sizeBytesOf "handshaking", sz3.sizeBytesOf "unconfirmed", sz3.sizeBytesOf "clients")
      (some 127, some 5, some 2049)
  , equal "sizes report total bufferBytes and worst-case limit"
      (sz3.sizeOf "bufferBytes", sz3.sizeBytesOf "bufferBytes")
      (some (wantBufTotal, some wantBufLimit), some wantBufTotal)
  , equal "tight bufferBytes hits exact limit"
      (tight2.sizeOf "bufferBytes", tight2.closed)
      (some (tightLimit, some tightLimit), #[])
  , equal "stop clears connections and bufferBytes"
      (szStopped.sizeOf "connections", szStopped.sizeOf "bufferBytes")
      (some (0, some (32768 * maxConnectionIds)), some (0, some wantBufLimit))
  , holds "indexes and size limits valid (rate limit and sizes)" allValid ]

def main : IO UInt32 :=
  run (channelChecks ++ coreChecks ++ timerAndLifecycleChecks ++ backpressureChecks
    ++ rateLimitAndSizeChecks)
