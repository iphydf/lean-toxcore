import Test.Check
import Test.FakeCrypto
import Tox.Base.BoundedArray
import Tox.Base.Codec
import Tox.Base.Time
import Tox.Base.WireBytes
import Tox.Crypto.Box
import Tox.Crypto.Key
import Tox.Crypto.KeyRing
import Tox.Framework.Program
import Tox.Net.Address
import Tox.Overlay.Interface
import Tox.Rendezvous.Interface
import Tox.Rendezvous.Layer
import Tox.Rendezvous.Circuit
import Tox.Rendezvous.Wire
import Tox.Wire.Announce
import Tox.Wire.Common
import Tox.Wire.Onion
import Tox.Wire.Packet

/-!
Unit tests for the `Rendezvous` layer using `Test.FakeCrypto` and a stub
`Overlay` interpreter.
-/

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Tox.Rendezvous Test
open scoped Test.FakeCrypto

private abbrev Sec := Test.FakeCrypto.Secret
private abbrev St := Rendezvous.State ByteArray Sec
private abbrev Ev := Rendezvous.Event ByteArray

private def L : Layer ByteArray Sec (Rendezvous.interface ByteArray) (Overlay.netInterface ByteArray)
    St (Rendezvous.Saved ByteArray) :=
  Rendezvous.layer ByteArray Sec

/-! ### Test fixtures and fake overlay -/

private def v4 (a b c d : UInt8) (port : UInt16 := 33445) : SocketAddr :=
  let raw : ByteArray := .mk #[a, b, c, d]
  ⟨.v4 ((Bytes.ofByteArray? raw).getD default), port⟩

private def v6 (last : UInt8) (port : UInt16 := 33445) : SocketAddr :=
  let raw : ByteArray := .mk #[0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, last]
  ⟨.v6 ((Bytes.ofByteArray? raw).getD default), port⟩

private def sizeOf (s : St) (name : String) : Option (Nat × Option Nat) :=
  (L.sizes s).findSome? fun sz =>
    if sz.name == name then some (sz.count, sz.limit) else none

private def pubAddr (i : Nat) : SocketAddr :=
  v4 5 6 (i / 256).toUInt8 (i % 256).toUInt8

private def mkSecret (role : KeyRole) (tag : Nat) : SecretKey Sec role :=
  let arr := Array.ofFn fun (i : Fin 32) =>
    if i.val == 0 then ((tag % 254) + 1).toUInt8
    else if i.val == 1 then ((tag / 254) % 255 + 1).toUInt8
    else ((tag + i.val * 7) % 256).toUInt8
  ⟨⟨⟨⟨arr⟩, by simp [WireBytes.size, ByteArray.size, arr]⟩⟩⟩

private def mkSignPub (tag : Nat) : SignPublicKey ByteArray .group :=
  ⟨(mkSecret .group tag).publicKey.bytes⟩

private structure FakeNode where
  secret : SecretKey Sec .node
  info : NodeInfo ByteArray

private def mkNode (i : Nat) (addr : SocketAddr := pubAddr i) : FakeNode :=
  let secret := mkSecret .node (100 + i)
  ⟨secret, ⟨addr, secret.publicKey⟩⟩

private def mkTag (b : UInt8) : Tag32 ByteArray :=
  let arr := Array.replicate 32 b
  ⟨⟨⟨arr⟩, by simp [WireBytes.size, ByteArray.size, arr]⟩⟩

private structure FakeOverlay where
  reach : Overlay.DhtReach := {}
  sharedRelays : Array (NodeInfo ByteArray) := #[]
  onionRelaysReply : Array (NodeInfo ByteArray) := #[]
  randomNodes : Array (NodeInfo ByteArray) := #[]
  closeNodes : Array (NodeInfo ByteArray) := #[]
  closeNodesArgs : Array Nat := #[]
  datagrams : Array (SocketAddr × ByteArray) := #[]
  onionSends : Array (PublicKey ByteArray .node × Nonce ByteArray × ByteArray) := #[]
  asked : Array (NodeInfo ByteArray × PublicKey ByteArray .node) := #[]
  routed : Array (PublicKey ByteArray .node × RequestBody ByteArray) := #[]
  wantedCalls : Array Bool := #[]
  /-- Scripted results for `sendDatagram`; defaults to `defaultSendOk`. -/
  datagramResults : List Bool := []
  /-- Scripted results for `sendOnion`; defaults to `defaultSendOk`. -/
  onionResults : List Bool := []
  defaultSendOk : Bool := true
  routeResult : Nat := 1
  nodeId : PublicKey ByteArray .node := PublicKey.zero .node

private def runOverlay : {γ : Type} → Overlay.NetOp ByteArray γ → FakeOverlay →
    StepCtx ByteArray Sec → γ × FakeOverlay × StepCtx ByteArray Sec
  | _, .dhtReach, w, ctx => (w.reach, w, ctx)
  | _, .sharedRelays, w, ctx => (w.sharedRelays, w, ctx)
  | _, .randomNodes, w, ctx => (w.randomNodes, w, ctx)
  | _, .lanAddrs, w, ctx => (#[], w, ctx)
  | _, .closeNodes n, w, ctx =>
    (w.closeNodes.extract 0 n, { w with closeNodesArgs := w.closeNodesArgs.push n }, ctx)
  | _, .sendDatagram to data, w, ctx =>
    let (ok, rest) := match w.datagramResults with
      | r :: rs => (r, rs)
      | [] => (w.defaultSendOk, [])
    (ok, { w with datagrams := w.datagrams.push (to, data), datagramResults := rest }, ctx)
  | _, .sendOnion relay nonce hop, w, ctx =>
    let (ok, rest) := match w.onionResults with
      | r :: rs => (r, rs)
      | [] => (w.defaultSendOk, [])
    (ok, { w with onionSends := w.onionSends.push (relay, nonce, hop), onionResults := rest }, ctx)
  | _, .askNode node target, w, ctx =>
    ((), { w with asked := w.asked.push (node, target) }, ctx)
  | _, .routeDhtRequest to body, w, ctx =>
    (w.routeResult, { w with routed := w.routed.push (to, body) }, ctx)
  | _, .setOnionRelaysWanted wanted, w, ctx =>
    let reply := if wanted then w.onionRelaysReply else #[]
    (reply, { w with wantedCalls := w.wantedCalls.push wanted }, ctx)
  | _, .nodeId, w, ctx => (w.nodeId, w, ctx)
  | _, .selfAddr, w, ctx => (none, w, ctx)
  | _, .closest _ _, w, ctx => (.empty, w, ctx)
  | _, .addSharedRelay _, w, ctx => ((), w, ctx)

private structure Harness where
  state : St
  ov : FakeOverlay
  ctx : StepCtx ByteArray Sec
  events : Array Ev := #[]
  nodeSec : SecretKey Sec .node
  idSec : SecretKey Sec .identity
  rng : Entropy ByteArray Sec
  fireOk : Bool := true
  fireNote : String := ""

private def sizesValid (s : St) : Bool :=
  (L.sizes s).all fun sz => sz.limit.all (sz.count ≤ ·)

private def mkHarness (cfg : Config := {}) (ov : FakeOverlay := {})
    (saved : Rendezvous.Saved ByteArray := {}) (seed : Nat := 1)
    (start : Time := Time.ofSeconds 1000) (unix : UnixTime := UnixTime.ofSeconds 1700000000) :
    Harness :=
  let nodeSec := mkSecret .node 1
  let idSec := mkSecret .identity 2
  let (nodeHandle, nodePub, kr) := (KeyRing.empty : KeyRing ByteArray Sec).insertBox .node nodeSec
  let (idHandle, idPub, kr) := kr.insertBox .identity idSec
  let ctx : StepCtx ByteArray Sec :=
    { clock := ⟨start, unix⟩, entropy := FakeCrypto.entropyOfNat seed, keys := kr }
  let ov := { ov with nodeId := nodePub }
  let (st, _, ov, ctx, _) :=
    Handler.run runOverlay (Rendezvous.init cfg nodeHandle nodePub idHandle idPub saved) () ov ctx
  { state := st, ov, ctx, nodeSec, idSec, rng := FakeCrypto.entropyOfNat (seed + 999) }

namespace Harness

private def now (h : Harness) : Time := h.ctx.clock.now

private def setTime (h : Harness) (t : Time) : Harness :=
  { h with ctx := { h.ctx with clock := { h.ctx.clock with now := t } } }

private def setUnix (h : Harness) (u : UnixTime) : Harness :=
  { h with ctx := { h.ctx with clock := { h.ctx.clock with unix := u } } }

private def clearOut (h : Harness) : Harness :=
  { h with
    ov := { h.ov with datagrams := #[], onionSends := #[], asked := #[], routed := #[] }
    events := #[] }

private def call (h : Harness) (op : Rendezvous.Op ByteArray α) : α × Harness :=
  let (res, st, ov, ctx, _) := Handler.run runOverlay (L.call op) h.state h.ov h.ctx
  let idxOk := st.core.contacts.indexValid && st.core.groups.indexValid && sizesValid st
  let h' := { h with state := st, ov, ctx }
  if !idxOk && h'.fireOk then
    (res, { h' with fireOk := false, fireNote := "index/size invalid after call" })
  else (res, h')

private def call_ (h : Harness) (op : Rendezvous.Op ByteArray α) : Harness :=
  (h.call op).2

private def hear (h : Harness) (ev : Overlay.Event ByteArray) : Harness :=
  let (_, st, ov, ctx, evs) := Handler.run runOverlay (L.handleEvent ev) h.state h.ov h.ctx
  let idxOk := st.core.contacts.indexValid && st.core.groups.indexValid && sizesValid st
  let h' := { h with state := st, ov, ctx, events := h.events ++ evs }
  if !idxOk && h'.fireOk then
    { h' with fireOk := false, fireNote := "index/size invalid after handleEvent" }
  else h'

private def wakeAt (h : Harness) (t : Time) : Harness :=
  let h := h.setTime t
  let ((), st, ov, ctx, evs) :=
    Handler.run runOverlay L.handleTimer h.state h.ov { h.ctx with logs := #[] }
  let earlyOk := (L.earliest st).all (t < ·)
  let wakeOk := (L.latest st).all (t < ·)
  let idxOk := st.core.contacts.indexValid && st.core.groups.indexValid && sizesValid st
  let ok := (errors ctx).isEmpty && earlyOk && wakeOk && idxOk
  let note :=
    if !ok && h.fireOk then
      s!"fire law failed at {t.us}: {errors ctx} " ++
        s!"earliest={repr (L.earliest st)} latest={repr (L.latest st)} idx={idxOk}"
    else h.fireNote
  { h with
    state := st, ov, ctx, events := h.events ++ evs
    fireOk := h.fireOk && ok, fireNote := note }

private def stepNext (h : Harness) : Harness :=
  match L.latest h.state with
  | none => h
  | some t => h.wakeAt (Time.max h.now t)

private def stepUntil (h : Harness) (limit : Time) (fuel : Nat := 100) : Harness :=
  match fuel with
  | 0 => h
  | k + 1 =>
    match L.latest h.state with
    | none => h.setTime limit
    | some t =>
      if t ≤ limit then (h.wakeAt (Time.max h.now t)).stepUntil limit k
      else h.setTime limit

/-- We have looked for other nodes for long enough, so we also ask the only one that we know. -/
private def waited (h : Harness) : Harness :=
  { h with state.core.search := .looking (some (Time.ofSeconds 994, Time.ofSeconds 999)) }

end Harness

/-! ### Onion unwrapping and response builders -/

private def findByAddr (nodes : Array FakeNode) (addr : SocketAddr) : Option FakeNode :=
  nodes.find? (·.info.addr == addr)

private def unwrapInner (nodes : Array FakeNode) (nonce : Nonce ByteArray)
    (hop1 : Hop ByteArray) : Option (SocketAddr × OnionQuery ByteArray) := do
  let innerB ← Wire.decode (α := Inner ByteArray) hop1.next
  let nodeB ← findByAddr nodes hop1.to
  let skB ← nodeB.secret.shared innerB.key
  let hop2 ← innerB.payload.open skB nonce
  let innerC ← Wire.decode (α := Inner ByteArray) hop2.next
  let nodeC ← findByAddr nodes hop2.to
  let skC ← nodeC.secret.shared innerC.key
  let hop3 ← innerC.payload.open skC nonce
  let query ← Wire.decode (α := OnionQuery ByteArray) hop3.next
  some (hop3.to, query)

private def unwrapUdp (nodes : Array FakeNode) (to : SocketAddr) (pkt : ByteArray) :
    Option (PublicKey ByteArray .onion × SocketAddr × OnionQuery ByteArray) := do
  let op ← Wire.decode (α := OnionPacket ByteArray) pkt
  match op with
  | .request0 r =>
    let nodeA ← findByAddr nodes to
    let skA ← nodeA.secret.shared r.key
    let hop1 ← r.payload.open skA r.nonce
    let (dest, q) ← unwrapInner nodes r.nonce hop1
    some (r.key, dest, q)
  | _ => none

private def unwrapTcp (nodes : Array FakeNode) (nonce : Nonce ByteArray) (hopBytes : ByteArray) :
    Option (SocketAddr × OnionQuery ByteArray) := do
  let hop1 ← Wire.decode (α := Hop ByteArray) hopBytes
  unwrapInner nodes nonce hop1

private structure OpenedAnnounce where
  dest : FakeNode
  version : AnnounceVersion
  sender : PublicKey ByteArray .identity
  query : AnnounceQuery ByteArray

private def openAnnounceQuery (nodes : Array FakeNode) (destAddr : SocketAddr)
    (q : OnionQuery ByteArray) : Option OpenedAnnounce := do
  match q with
  | .announce v req =>
    let dest ← findByAddr nodes destAddr
    let sk ← dest.secret.shared req.key
    let aq ← req.payload.open sk req.nonce
    some ⟨dest, v, req.key, aq⟩
  | .data _ => none

private def udpAnnounces (nodes : Array FakeNode) (dgs : Array (SocketAddr × ByteArray)) :
    Array OpenedAnnounce :=
  dgs.filterMap fun (to, pkt) => do
    let (_, dest, q) ← unwrapUdp nodes to pkt
    openAnnounceQuery nodes dest q

private def udpDataRequests (nodes : Array FakeNode) (dgs : Array (SocketAddr × ByteArray)) :
    Array (SocketAddr × DataRequest ByteArray × Nat) :=
  dgs.filterMap fun (to, pkt) => do
    let (_, dest, q) ← unwrapUdp nodes to pkt
    match q with
    | .data r => some (dest, r, pkt.size)
    | _ => none

private def mkOldReply (oa : OpenedAnnounce) (status : AnnounceStatus ByteArray)
    (cand : Array (NodeInfo ByteArray)) (rng : Entropy ByteArray Sec) :
    Option ByteArray × Entropy ByteArray Sec :=
  match oa.dest.secret.shared oa.sender with
  | none => (none, rng)
  | some sk =>
    let ans : AnnounceAnswer ByteArray .old := ⟨status, .truncate cand, .empty⟩
    let (nonce, sealed, rng) := sk.sealFresh ans rng
    let resp : AnnounceResponse ByteArray .old := ⟨oa.query.transactionId, nonce, sealed⟩
    (some (Wire.encode (OnionDelivery.announceOld resp)), rng)

private def mkNewReply (oa : OpenedAnnounce) (status : AnnounceStatus ByteArray)
    (cand : Array (NodeInfo ByteArray)) (extra : ByteArray) (rng : Entropy ByteArray Sec) :
    Option ByteArray × Entropy ByteArray Sec :=
  match oa.dest.secret.shared oa.sender with
  | none => (none, rng)
  | some sk =>
    let ans : AnnounceAnswer ByteArray .current := ⟨status, .truncate cand, extra⟩
    let (nonce, sealed, rng) := sk.sealFresh ans rng
    let resp : AnnounceResponse ByteArray .current := ⟨oa.query.transactionId, nonce, sealed⟩
    (some (Wire.encode (OnionDelivery.announce resp)), rng)

private def deliverOld (h : Harness) (oa : OpenedAnnounce) (status : AnnounceStatus ByteArray)
    (cand : Array (NodeInfo ByteArray) := #[]) (source : Option SocketAddr := some (pubAddr 0)) :
    Harness :=
  let (bytes?, rng) := mkOldReply oa status cand h.rng
  let h := { h with rng }
  match bytes? with
  | none => h
  | some b =>
    match source with
    | some addr => h.hear (.datagram .rendezvous PacketType.announceResponseOld addr none b)
    | none => h.hear (.onionResponse b)

private def deliverNew (h : Harness) (oa : OpenedAnnounce) (status : AnnounceStatus ByteArray)
    (extra : ByteArray) (cand : Array (NodeInfo ByteArray) := #[]) : Harness :=
  let (bytes?, rng) := mkNewReply oa status cand extra h.rng
  let h := { h with rng }
  match bytes? with
  | none => h
  | some b => h.hear (.datagram .rendezvous PacketType.announceResponse (pubAddr 0) none b)

/-- Bring a harness to `announced = true` over UDP with `nodes`. `prepare` runs before that. -/
private def bootstrapUdp (nodes : Array FakeNode) (seed : Nat := 1) (beyondLan : Bool := true)
    (prepare : Harness → Harness := id) : Harness :=
  let infos := nodes.map (·.info)
  let ov : FakeOverlay :=
    { reach := { connected := true, beyondLan }, randomNodes := infos }
  let h := prepare (mkHarness {} ov {} seed)
  let h := (if nodes.size < circuitLength then h.waited else h).wakeAt (Time.ofSeconds 1003)
  let first := udpAnnounces nodes h.ov.datagrams
  let h := h.clearOut
  let h := first.foldl (init := h) fun h oa =>
    deliverOld h oa (.absent (mkTag 0x42))
  let second := udpAnnounces nodes h.ov.datagrams
  let h := h.clearOut
  let h := second.foldl (init := h) fun h oa =>
    deliverOld h oa (.announced (mkTag 0x42))
  h.wakeAt (Time.ofSeconds 1006)

private def mkDataResponse (sender : SecretKey Sec .identity) (recvId : PublicKey ByteArray .identity)
    (recvData : PublicKey ByteArray .data) (body : RequestBody ByteArray)
    (rng : Entropy ByteArray Sec) : Option ByteArray × Entropy ByteArray Sec :=
  match sender.shared recvId with
  | none => (none, rng)
  | some innerKey =>
    let wrapOuter (c : ByteArray) : ByteArray :=
      Wire.encode (⟨sender.publicKey, ⟨c⟩⟩ : ContactData ByteArray)
    let (nonce, boxes, rng) :=
      Crypto.sealOnionData innerKey (Wire.encode body) wrapOuter #[recvData] rng
    match boxes[0]? with
    | some (some (eph, outerCipher)) =>
      let dr : DataResponse ByteArray := ⟨nonce, eph, outerCipher⟩
      (some (Wire.encode (OnionDelivery.data dr)), rng)
    | _ => (none, rng)

/-! ### Individual tests -/

private def testWireAndBounds : List Check :=
  let n0 := mkNode 0
  let n1 := mkNode 1
  let ann : NodeIdAnnounce ByteArray :=
    ⟨12345, n0.info.key, .truncate #[AnyNode.ofTcp n0.info, AnyNode.ofUdp n1.info]⟩
  let id0 := (mkSecret .identity 10).publicKey
  let fd : ContactData ByteArray := ⟨id0, ⟨.mk #[1, 2, 3, 4]⟩⟩
  let nonce : Nonce ByteArray := ⟨Fixed.zero 24⟩
  let fdr : ContactDataRequest ByteArray := ⟨id0, nonce, ⟨.mk #[9, 8, 7]⟩⟩
  let wrapOk := (List.range 6).all fun s =>
    (encodeCircuitNumber 0xffffffff s).toNat % 6 == s
      && (encodeCircuitNumber 0xfffffffc s).toNat % 6 == s
      && (encodeCircuitNumber 0 s).toNat % 6 == s
  let t0 := Time.ofSeconds 10
  let (recent, recentOk) := (List.range 25).foldl (init := (({} : Recent ByteArray), true))
    fun (r, ok) i =>
      match Recent.allow r (.seconds 10) t0 (mkNode i).info.key with
      | some r => (r, ok && r.size ≤ 9 && r.next < 9)
      | none => (r, false)
  let dupBlocked := (Recent.allow recent (.seconds 10) (Time.ofSeconds 15) (mkNode 24).info.key).isNone
  let dupLater := (Recent.allow recent (.seconds 10) (Time.ofSeconds 20) (mkNode 24).info.key).isSome
  [ equal "nodeIdDataId is 156" nodeIdDataId 156
  , equal "size constants match wire"
      (maxDataRequestSize, maxDataResponseSize, maxOnionQuerySize,
        announceResponseMinSize, maxAnnounceResponseOldSize, maxAnnounceResponseSize)
      (1069, 1142, 1174, 82, 626, 703)
  , equal "NodeIdAnnounce round-trip" (Wire.decode (Wire.encode (β := ByteArray) ann)) (some ann)
  , equal "ContactData round-trip" (Wire.decode (Wire.encode (β := ByteArray) fd)) (some fd)
  , equal "ContactDataRequest round-trip" (Wire.decode (Wire.encode (β := ByteArray) fdr)) (some fdr)
  , holds "encodeCircuitNumber avoids UInt32 wrap" wrapOk
  , holds "Recent wraps next mod 9 and caps at 9" (recentOk && dupBlocked && dupLater) ]

private def testNoIdlePolling : List Check :=
  let h0 := mkHarness
  let h0 := h0.call_ (.watch (mkSecret .identity 20).publicKey)
  let h0 := h0.call_ (.searchGroup (mkSignPub 30) none)
  let h2 := h0.hear (.dhtReach { connected := true, beyondLan := true })
  let h3 := h2.hear (.dhtReach { connected := true, beyondLan := true })
  let h4 := h3.hear (.dhtReach { connected := true, beyondLan := false })
  [ equal "no wake with no nodes" (L.latest h0.state) none
  , equal "no early wake with no nodes" (L.earliest h0.state) none
  , equal "no datagrams sent when idle" h0.ov.datagrams.size 0
  , equal "no polling when DHT connected without circuit nodes" (L.latest h2.state) none
  , equal "setOnionRelaysWanted follows beyondLan changes"
      h4.ov.wantedCalls.toList [true, false, true]
  , holds s!"idle fire law: {h4.fireNote}" h4.fireOk ]

private def testAnnounceAndOffline : List Check :=
  let nodes := #[mkNode 0, mkNode 1, mkNode 2]
  let ov : FakeOverlay :=
    { reach := { connected := true, beyondLan := true }, randomNodes := nodes.map (·.info) }
  let h := mkHarness {} ov {} 2
  let wake0 := L.latest h.state
  let h := h.wakeAt (Time.ofSeconds 1003)
  let first := udpAnnounces nodes h.ov.datagrams
  let firstAllOld := !first.isEmpty && first.all fun oa =>
    oa.version == .old && oa.query.extra.isEmpty && oa.query.cookie == Tag32.zero
  let firstShownOk := h.ov.datagrams.all fun (to, pkt) =>
    (unwrapUdp nodes to pkt).any fun (shown, _, _) => shown == h.nodeSec.publicKey.asOnion
  let h := h.clearOut
  let h := first.foldl (init := h) fun h oa => deliverOld h oa (.absent (mkTag 7))
  let second := udpAnnounces nodes h.ov.datagrams
  let secondHasCookie := !second.isEmpty && second.all fun oa =>
    oa.version == .old && oa.query.cookie == mkTag 7
  let h := h.clearOut
  let h := second.foldl (init := h) fun h oa => deliverOld h oa (.announced (mkTag 7))
  let (upAt3, h) := h.call .isAnnounced
  let sawUp := h.events.contains (.announced true)
  -- Without the DHT or a relay, we can't send anything.
  let hOff := h.clearOut.hear (.dhtReach { connected := false, beyondLan := false })
  let h62 := hOff.wakeAt (Time.ofSeconds 1062)
  let (upAt62, h62) := h62.call .isAnnounced
  let h63 := h62.wakeAt (Time.ofSeconds 1063)
  let (upAt63, h63) := h63.call .isAnnounced
  let sawDown := h63.events.contains (.announced false)
  [ equal "first announce is due at once" wake0 (some (Time.ofSeconds 1000))
  , holds "self announce sends 0x83 with empty extra" firstAllOld
  , holds "UDP hop 1 shows the node ID" firstShownOk
  , holds "absent reply triggers immediate 0x83 with pingId" secondHasCookie
  , equal "announced at once" (upAt3, sawUp) (true, true)
  , equal "drops after downDelay" (upAt62, upAt63, sawDown) (true, false, true)
  , equal "no wake after dropping offline with no route" (L.latest h63.state) none
  , holds s!"announce fire law: {h63.fireNote}" h63.fireOk ]

private def testForgedTransactionId : List Check :=
  let nodes := #[mkNode 0]
  let ov : FakeOverlay :=
    { reach := { connected := true, beyondLan := true }, randomNodes := nodes.map (·.info) }
  let h := (mkHarness {} ov {} 3).waited.wakeAt (Time.ofSeconds 1003)
  let sent := udpAnnounces nodes h.ov.datagrams
  match sent[0]? with
  | none => [holds "expected outgoing self announce" false]
  | some oa =>
    let before := h.state.core.pending.occupied
    let (real?, rng) := mkOldReply oa (.announced (mkTag 9)) #[] h.rng
    let h := { h with rng }
    match real? with
    | none => [holds "expected encoded reply" false]
    | some real =>
      -- Flip a byte inside the ciphertext tag, keeping the exact transaction ID.
      let idx := 1 + 8 + 24
      let flipped : ByteArray := ⟨real.data.setIfInBounds idx ((real[idx]?.getD 0) ^^^ 0xff)⟩
      let forged88 : ByteArray := (⟨flipped.data.setIfInBounds 0 PacketType.announceResponse⟩ : ByteArray).push 0
      let h1 := h.hear (.datagram .rendezvous PacketType.announceResponseOld (pubAddr 0) none flipped)
      let h2 := h1.hear (.datagram .rendezvous PacketType.announceResponse (pubAddr 0) none forged88)
      let afterForge := h2.state.core.pending.occupied
      let h3 := h2.hear (.datagram .rendezvous PacketType.announceResponseOld (pubAddr 0) none real)
      let afterReal := h3.state.core.pending.occupied
      -- Replay at a later timestamp must be ignored because the entry was erased.
      let h4 := ({ h3 with state.core.search := .looking }.setTime (Time.ofSeconds 1004)).hear
        (.datagram .rendezvous PacketType.announceResponseOld (pubAddr 0) none real)
      [ equal "pending has 1 entry before forge" before 1
      , equal "forged 0x84 and 0x88 keep pending entry" afterForge 1
      , equal "forged responses don't tell us that a circuit works"
          h2.state.core.search.isFound false
      , equal "real response succeeds and erases pending"
          (afterReal, h3.state.core.search.isFound) (0, true)
      , equal "replayed response is ignored" h4.state.core.search.isFound false ]

private def testDataReadyAndSendData : List Check :=
  let nodes : Array FakeNode := (Array.range 6).map (mkNode ·)
  let h := (bootstrapUdp nodes 4).clearOut
  let contactSec := mkSecret .identity 50
  let contactDataSec := mkSecret .data 51
  let (ready0, h) := h.call (.watch contactSec.publicKey)
  let wakeAfterWatch := L.latest h.state
  let h := h.stepNext
  let queries : Array OpenedAnnounce :=
    (udpAnnounces nodes h.ov.datagrams).filter (·.query.search == contactSec.publicKey)
  let contactUsesOld := !queries.isEmpty && queries.all fun oa =>
    oa.version == .old && oa.query.extra.isEmpty
  -- Reply from the first queried node with `.absent` and offer remaining nodes so we get >= 5.
  let h := h.clearOut
  let (h, seen) : Harness × Array OpenedAnnounce :=
    match queries[0]? with
    | none => (h, #[])
    | some q0 =>
      let missing : Array FakeNode :=
        nodes.filter fun (n : FakeNode) => !queries.any (·.dest.info.key == n.info.key)
      let h := deliverOld h q0 (.absent (mkTag 1)) (missing.map (·.info))
      let extra : Array OpenedAnnounce :=
        (udpAnnounces nodes h.ov.datagrams).filter (·.query.search == contactSec.publicKey)
      (h, queries.extract 1 queries.size ++ extra)
  let readyAfterAbsent := h.events.contains (.dataReady contactSec.publicKey true)
  -- Reply `.found` from the second node: 1 of 2 live -> quorum (2-1)/4 + 1 = 1 -> ready!
  let h :=
    match seen[0]? with
    | none => h
    | some q1 => deliverOld h q1 (.found contactDataSec.publicKey)
  let readyAfterFound := h.events.contains (.dataReady contactSec.publicKey true)
  let (watchReady, h) := h.call (.watch contactSec.publicKey)
  -- Drop route -> dataReady false; restore route -> dataReady true.
  let h := h.clearOut.hear (.dhtReach { connected := false, beyondLan := false })
  let droppedOnNoRoute := h.events.contains (.dataReady contactSec.publicKey false)
  let h := h.clearOut.hear (.dhtReach { connected := true, beyondLan := true })
  let restoredOnRoute := h.events.contains (.dataReady contactSec.publicKey true)
  -- Add 3 more `.absent` nodes so live = 5, good = 1 < quorum 2 -> dataReady false.
  let h := h.clearOut
  let h := (seen.extract 1 4).foldl (init := h) fun h q => deliverOld h q (.absent (mkTag 2))
  let droppedOnQuorum := h.events.contains (.dataReady contactSec.publicKey false)
  -- Make a second contact with 3 `.found` nodes to test `sendData` count and sizes.
  let f2Sec := mkSecret .identity 60
  let f2Data := mkSecret .data 61
  let h := h.clearOut.call_ (.watch f2Sec.publicKey)
  -- The first contact can go first.
  let h := h.stepUntil (h.now + Duration.millis 100)
  let q2 : Array OpenedAnnounce :=
    (udpAnnounces nodes h.ov.datagrams).filter fun (oa : OpenedAnnounce) =>
      oa.query.search == f2Sec.publicKey
  let h := (q2.extract 0 3).foldl (init := h) fun h q => deliverOld h q (.found f2Data.publicKey)
  let goodCount := min 3 q2.size
  let h := h.clearOut
  let h := { h with ov := { h.ov with datagramResults := [true, false, true] } }
  let body : RequestBody ByteArray := ⟨PacketType.innerContactRequest, .mk #[1, 2, 3, 4, 5]⟩
  let (sentCount, h) := h.call (.sendData f2Sec.publicKey body)
  let reqs : Array (SocketAddr × DataRequest ByteArray × Nat) :=
    udpDataRequests nodes h.ov.datagrams
  let sameNonce :=
    match reqs[0]?, reqs[1]? with
    | some (_, r0, _), some (_, r1, _) => r0.nonce == r1.nonce && r0.key != r1.key
    | _, _ => false
  let decryptedOk := reqs.all fun (_, r, _) =>
    (do
      let outer ← f2Data.shared r.key
      let fd ← (⟨r.payload⟩ : Sealed ByteArray (ContactData ByteArray)).open outer r.nonce
      let inner ← f2Sec.shared fd.sender
      let got ← fd.payload.open inner r.nonce
      pure (fd.sender == h.idSec.publicKey && got == body)) == some true
  -- Outbound size boundary: 1 + 1020 = 1021 succeeds (1400 B 0x80); 1 + 1021 = 1022 fails.
  let h := h.clearOut
  let h := { h with ov := { h.ov with datagramResults := [] } }
  let maxBody : RequestBody ByteArray := ⟨PacketType.innerContactRequest, ⟨Array.replicate 1020 0xaa⟩⟩
  let overBody : RequestBody ByteArray := ⟨PacketType.innerContactRequest, ⟨Array.replicate 1021 0xbb⟩⟩
  let (maxSent, h) := h.call (.sendData f2Sec.publicKey maxBody)
  let maxPktSizes : Array Nat :=
    (udpDataRequests nodes h.ov.datagrams).map fun (_, _, sz) => sz
  let h := h.clearOut
  let (overSent, h) := h.call (.sendData f2Sec.publicKey overBody)
  let overDgs := h.ov.datagrams.size
  -- Inbound 0x86 size boundary: 1142 accepted, 1143 rejected.
  let (inMax?, rng) := mkDataResponse f2Sec h.idSec.publicKey h.state.core.dataPub maxBody h.rng
  let (inOver?, rng) := mkDataResponse f2Sec h.idSec.publicKey h.state.core.dataPub overBody rng
  let h := { h with rng }.clearOut
  let h := match inMax? with
    | some b => h.hear (.datagram .rendezvous PacketType.onionDataResponse (pubAddr 0) none b)
    | none => h
  let h := match inOver? with
    | some b => h.hear (.datagram .rendezvous PacketType.onionDataResponse (pubAddr 0) none b)
    | none => h
  let gotMax := h.events.contains (.data f2Sec.publicKey maxBody)
  let gotOver := h.events.contains (.data f2Sec.publicKey overBody)
  -- Low-order contact key returns 0.
  let (zeroSent, h) := (h.call_ (.watch (PublicKey.zero .identity))).call
    (.sendData (PublicKey.zero .identity) body)
  let expectedSent := if goodCount == 3 then 2 else 1
  [ equal "watch initially returns false" ready0 false
  , equal "watch schedules immediate lookup" wakeAfterWatch (some (Time.ofSeconds 1006))
  , holds "contact lookup sends 0x83" contactUsesOld
  , holds "no dataReady on absent" (!readyAfterAbsent)
  , holds "dataReady true on quorum" (readyAfterFound && watchReady)
  , holds "dataReady flips with route" (droppedOnNoRoute && restoredOnRoute)
  , holds "dataReady false when quorum lost (1 of 5)" (seen.size ≥ 4 && droppedOnQuorum)
  , holds "at least 2 found nodes for sendData" (goodCount ≥ 2)
  , equal "sendData counts only accepted sends" sentCount expectedSent
  , holds "sendData shares nonce with distinct ephemeral keys" sameNonce
  , holds "sendData packets decrypt cleanly" decryptedOk
  , equal "1021-byte payload accepted at 1400-byte 0x80"
      (maxSent, maxPktSizes.all (· == 1400)) (goodCount, true)
  , equal "1022-byte payload rejected" (overSent, overDgs) (0, 0)
  , equal "inbound 0x86 boundary (1142 ok, 1143 dropped)"
      (inMax?.map (·.size), inOver?.map (·.size), gotMax, gotOver)
      (some 1142, some 1143, true, false)
  , equal "low-order contact returns 0" zeroSent 0
  , holds s!"dataReady/sendData fire law: {h.fireNote}" h.fireOk ]

private def testDataReadyExpiry : List Check :=
  let nodes := #[mkNode 0]
  let h := (bootstrapUdp nodes 5).clearOut
  let fSec := mkSecret .identity 70
  let fData := mkSecret .data 71
  let h := (h.call_ (.watch fSec.publicKey)).stepNext
  let qs := (udpAnnounces nodes h.ov.datagrams).filter (·.query.search == fSec.publicKey)
  let h := qs.foldl (init := h) fun h q => deliverOld h q (.found fData.publicKey)
  let wasReady := h.events.contains (.dataReady fSec.publicKey true)
  -- Stop replying; after 3 unanswered pings (3 s apart) + 15 s timeout, node expires.
  let h := h.clearOut.stepUntil (Time.ofSeconds 1040)
  let expired := h.events.contains (.dataReady fSec.publicKey false)
  [ holds "contact became dataReady" wasReady
  , holds "dataReady flips false on node expiry" expired
  , holds s!"expiry fire law: {h.fireNote}" h.fireOk ]

private def testBootstrapUdpOffAndLanFilter : List Check :=
  let bs := mkNode 0
  let lanNode := mkNode 1 (v4 192 168 1 50)
  let wanNode := mkNode 2 (v4 8 8 8 8)
  -- All-zero relay key proves no hop-1 shared key is derived when direct = false.
  let relay : NodeInfo ByteArray := ⟨v4 9 9 9 9 443, PublicKey.zero .node⟩
  let ov : FakeOverlay :=
    { reach := { connected := false, beyondLan := false }, onionRelaysReply := #[relay] }
  let h := mkHarness {} ov {} 6
  let h := h.hear (.bootstrap bs.info)
  let bsCount := h.state.core.bootstrapNodes.size
  let h := h.wakeAt (Time.ofSeconds 1006)
  let udpCount := h.ov.datagrams.size
  let tcpSends := h.ov.onionSends
  let opened := tcpSends.filterMap fun (_, nonce, hop) => do
    let (dest, q) ← unwrapTcp #[bs] nonce hop
    openAnnounceQuery #[bs] dest q
  let tcpOk := !opened.isEmpty && opened.all (·.version == .old)
  -- Reply via TCP relay (source = none) offering one LAN and one WAN node.
  let h := h.clearOut
  let h := match opened[0]? with
    | none => h
    | some oa => deliverOld h oa (.announced (mkTag 3)) #[lanNode.info, wanNode.info] none
  let pinged := h.ov.onionSends.filterMap fun (_, nonce, hop) =>
    (unwrapTcp #[bs] nonce hop).map (·.1)
  let pingedWan := pinged.contains wanNode.info.addr
  let pingedLan := pinged.contains lanNode.info.addr
  -- Also test sendData over TCP relay when sendOnion returns false.
  let fSec := mkSecret .identity 75
  let fData := mkSecret .data 76
  let h := (h.clearOut.call_ (.watch fSec.publicKey)).stepNext
  let fq := h.ov.onionSends.filterMap fun (_, nonce, hop) => do
    let (dest, q) ← unwrapTcp #[bs] nonce hop
    let oa ← openAnnounceQuery #[bs] dest q
    guard (oa.query.search == fSec.publicKey)
    some oa
  let h := fq.foldl (init := h) fun h oa => deliverOld h oa (.found fData.publicKey) #[] none
  let h := { h with ov := { h.ov with onionResults := [false] } }
  let (tcpSentFalse, h) := h.call (.sendData fSec.publicKey ⟨0x20, .mk #[1]⟩)
  let h := { h with ov := { h.ov with onionResults := [true] } }
  let (tcpSentTrue, h) := h.call (.sendData fSec.publicKey ⟨0x20, .mk #[1]⟩)
  [ equal "bootstrap stored with UDP off" bsCount 1
  , equal "no UDP datagrams sent with UDP off" udpCount 0
  , holds "TCP 2-hop 0x83 sent without hop-1 shared key" tcpOk
  , equal "TCP response pings WAN and rejects LAN" (pingedWan, pingedLan) (true, false)
  , equal "TCP sendData counts only accepted sendOnion" (tcpSentFalse, tcpSentTrue) (0, 1)
  , holds s!"TCP fire law: {h.fireNote}" h.fireOk ]

private def setGroupTarget (h : Harness) (chatId : SignPublicKey ByteArray .group)
    (target : PublicKey ByteArray .identity) : Harness :=
  let st := h.state
  let core := { st.core with
    groups := st.core.groups.modify chatId fun cur =>
      { cur with lookup := { cur.lookup with target } } }
  { h with state := { st with core } }

private def deliverDataFrom (h : Harness) (sender : SecretKey Sec .identity)
    (body : RequestBody ByteArray) : Harness :=
  let (pkt?, rng) := mkDataResponse sender h.idSec.publicKey h.state.core.dataPub body h.rng
  let h := { h with rng }
  match pkt? with
  | some b => h.hear (.datagram .rendezvous PacketType.onionDataResponse (pubAddr 0) none b)
  | none => h

private def testSearchGroupAndIsolation : List Check :=
  let nodes := #[mkNode 0]
  let h := (bootstrapUdp nodes 7).clearOut
  let chatId := mkSignPub 80
  let ga1 : GroupAnnounce ByteArray := ⟨(mkSecret .member 81).publicKey, some (v4 1 2 3 4), none⟩
  let ga2 : GroupAnnounce ByteArray := ⟨(mkSecret .member 82).publicKey, some (v4 1 2 3 5), none⟩
  let pa1 : PublicAnnounce ByteArray := ⟨chatId, ga1⟩
  let pa2 : PublicAnnounce ByteArray := ⟨chatId, ga2⟩
  -- Start with no announce -> 0x83.
  let h := h.call_ (.searchGroup chatId none)
  let target0 := (h.state.core.groups.get? chatId).map (·.lookup.target)
  let h := h.stepNext
  let gq0 := (udpAnnounces nodes h.ov.datagrams).filter fun oa =>
    some oa.query.search == target0
  let emptyUsesOld := !gq0.isEmpty && gq0.all fun oa =>
    oa.version == .old && oa.query.extra.isEmpty
  -- Set announce -> immediate 0x87 in call, same target, wake > now.
  let h := h.clearOut.setTime (Time.ofSeconds 1007)
  let h := h.call_ (.searchGroup chatId (some pa1))
  let target1 := (h.state.core.groups.get? chatId).map (·.lookup.target)
  let wakeAfterPrompt := (L.earliest h.state).all (Time.ofSeconds 1007 < ·)
  let gq1 := (udpAnnounces nodes h.ov.datagrams).filter fun oa =>
    some oa.query.search == target0
  let prompt87 := !gq1.isEmpty && gq1.all fun oa =>
    oa.version == .current && oa.query.extra == Wire.encode pa1
  -- Same announce again -> no extra packet.
  let h := h.clearOut.call_ (.searchGroup chatId (some pa1))
  let unchangedSent := h.ov.datagrams.size
  -- We repeat it for as long as we are in the group. Nodes forget it after a minute.
  let later := (List.range 1200).foldl (init := (h.clearOut, 1007, 0)) fun (w, last, longest) n =>
    let w := w.clearOut.stepUntil (Time.ofSeconds (1008 + n))
    let asked := (udpAnnounces nodes w.ov.datagrams).filter (·.query.extra == Wire.encode pa1)
    let w := asked.foldl (init := w) fun w oa => deliverNew w oa (.absent (mkTag 4)) .empty
    if asked.isEmpty then (w, last, longest) else (w, 1008 + n, max longest (1008 + n - last))
  let longestGap := max later.2.2 (1007 + 1200 - later.2.1)
  -- Changed announce -> immediate 0x87 with pa2.
  let h := (h.clearOut.setTime (Time.ofSeconds 1008)).call_ (.searchGroup chatId (some pa2))
  let gq2 := (udpAnnounces nodes h.ov.datagrams).filter fun oa =>
    some oa.query.search == target0
  let changed87 := !gq2.isEmpty && gq2.all fun oa =>
    oa.version == .current && oa.query.extra == Wire.encode pa2
  -- Malformed 0x88 extra must not emit groupAnnounces.
  let h := h.clearOut.setTime (Time.ofSeconds 1009)
  let h := match gq1[0]? with
    | none => h
    | some oa => deliverNew h oa (.absent (mkTag 4)) (.mk #[0xff, 0x01])
  let badEmitted := h.events.any fun | .groupAnnounces _ _ => true | _ => false
  -- Valid 0x88 extra emits groupAnnounces.
  let list : BoundedArray maxSentAnnounces (GroupAnnounce ByteArray) := .truncate #[ga2]
  let h := h.clearOut.setTime (Time.ofSeconds 1010)
  let h := match gq2[0]? with
    | none => h
    | some oa => deliverNew h oa (.absent (mkTag 5)) (GroupAnnounce.listCodec.encode list)
  let goodEmitted := h.events.contains (.groupAnnounces chatId list)
  -- Clear announce -> next lookup sends 0x83 with empty extra.
  let h := h.clearOut.call_ (.searchGroup chatId none)
  let clearedEmpty := ((h.state.core.groups.get? chatId).map (·.groupData.isEmpty)) == some true
  let h := h.stepUntil (Time.ofSeconds 1015)
  let gq3 := (udpAnnounces nodes h.ov.datagrams).filter fun oa =>
    some oa.query.search == target0
  let clearedUsesOld := !gq3.isEmpty && gq3.all fun oa =>
    oa.version == .old && oa.query.extra.isEmpty
  -- Ignore NodeIdAnnounce from the group target or search key. FakeCrypto
  -- clears bit 7 of byte 31. Align the stored target with fakeGroupSec.publicKey.
  let h := h.clearOut
  let dataBefore := ((L.counts h.state)[PacketType.onionDataResponse]?.getD {}).packets
  let (h, targetMatched) : Harness × Bool := match h.state.core.groups.get? chatId with
    | none => (h, false)
    | some g =>
      let fakeGroupSec : SecretKey Sec .identity := ⟨⟨g.lookup.target.bytes⟩⟩
      let targetPub : PublicKey ByteArray .identity := fakeGroupSec.publicKey
      let h := setGroupTarget h chatId targetPub
      let ann : NodeIdAnnounce ByteArray := ⟨999, (mkNode 9).info.key, .empty⟩
      let body : RequestBody ByteArray := ⟨nodeIdDataId, Wire.encode ann⟩
      let h := deliverDataFrom (deliverDataFrom h fakeGroupSec body) g.lookup.search body
      let matched := ((h.state.core.groups.get? chatId).map (·.lookup.target)) == some targetPub
      (h, matched)
  let dataAfter := ((L.counts h.state)[PacketType.onionDataResponse]?.getD {}).packets
  let groupGotNodeId := h.events.any fun | .nodeId _ _ => true | _ => false
  let h := h.call_ (.stopGroup chatId)
  let hasCounts :=
    [PacketType.announceRequestOld, PacketType.announceResponseOld,
      PacketType.announceRequest, PacketType.announceResponse,
      PacketType.onionDataResponse].all (fun k => (L.counts h.state).contains k)
      && !(L.counts h.state).contains nodeIdDataId
  [ equal "all members search near the chat ID" (target0.map (·.bytes), target1.map (·.bytes))
      (some chatId.bytes, some chatId.bytes)
  , holds s!"a node hears from us before it forgets us (longest gap {longestGap} s)"
      (longestGap ≤ 50)
  , holds "group without announce sends 0x83" emptyUsesOld
  , holds "group with announce promptly sends 0x87" prompt87
  , holds "prompt searchGroup leaves early > now" wakeAfterPrompt
  , equal "unchanged searchGroup sends nothing" unchangedSent 0
  , holds "changed searchGroup promptly sends new 0x87" changed87
  , equal "only a valid 0x88 extra emits groupAnnounces" (badEmitted, goodEmitted) (false, true)
  , holds "searchGroup none clears payload and reverts to 0x83" (clearedEmpty && clearedUsesOld)
  , holds "handleNodeId ignores group search keys"
      (targetMatched && dataAfter == dataBefore + 2 && !groupGotNodeId)
  , equal "stopGroup removes entry" h.state.core.groups.size 0
  , holds "counts record outer onion kinds without inner 0x86 ID" hasCounts
  , holds s!"group fire law: {h.fireNote}" h.fireOk ]

private def testNoReplayCloseNodesAndOnline : List Check :=
  let nodes := #[mkNode 0]
  let r0 := (mkNode 10).info
  let r1 := (mkNode 11).info
  let r2 := (mkNode 12).info
  let h := (bootstrapUdp nodes 8).clearOut
  let h := { h with ov := { h.ov with closeNodes := #[(mkNode 20).info, (mkNode 21).info, (mkNode 22).info] } }
  let h := h.hear (.sharedRelays #[r0] #[])
  let fSec := mkSecret .identity 90
  let fData := mkSecret .data 91
  let fDht := mkSecret .node 92
  let h := (h.call_ (.watch fSec.publicKey)).stepNext
  let qs := (udpAnnounces nodes h.ov.datagrams).filter (·.query.search == fSec.publicKey)
  let h := h.clearOut
  let h := qs.foldl (init := h) fun h q => deliverOld h q (.found fData.publicKey)
  let h := h.call_ (.setNodeId fSec.publicKey fDht.publicKey)
  -- Wake at same unix timestamp (1700000000): both nodeIdOnion and nodeIdDht fire.
  let h := h.stepNext
  let onionNr := (udpDataRequests nodes h.ov.datagrams).filterMap fun (_, r, _) => do
    let outer ← fData.shared r.key
    let fd ← (⟨r.payload⟩ : Sealed ByteArray (ContactData ByteArray)).open outer r.nonce
    let inner ← fSec.shared fd.sender
    let body ← fd.payload.open inner r.nonce
    guard (body.id == nodeIdDataId)
    let ann ← Wire.decode (α := NodeIdAnnounce ByteArray) body.data
    some ann.noReplay
  let dhtNr := h.ov.routed.filterMap fun (_, body) => do
    let req ← Wire.decode (α := ContactDataRequest ByteArray) body.data
    let sk ← fSec.shared req.sender
    let inner ← req.payload.open sk req.nonce
    let ann ← Wire.decode (α := NodeIdAnnounce ByteArray) inner.data
    some ann.noReplay
  let closeArgs1 := h.ov.closeNodesArgs.toList
  -- With 3 relays, at most 2 are included, so closeNodes is called with 2.
  let h := { h with ov := { h.ov with closeNodesArgs := #[] } }
  let h := h.hear (.sharedRelays #[r0, r1, r2] #[])
  let h := (h.setUnix (UnixTime.ofSeconds 1700000000)).stepUntil (Time.ofSeconds 1030)
  let closeArgs3 := h.ov.closeNodesArgs.toList
  -- Incoming DHT request: mismatched sender rejected, matching accepted, replay rejected.
  let udpHint := (mkNode 30).info
  let tcpHint := (mkNode 31).info
  let mkDhtReq (nr : UInt64) (rng : Entropy ByteArray Sec) :
      Option (RequestBody ByteArray) × Entropy ByteArray Sec :=
    match fSec.shared h.state.core.idPub with
    | none => (none, rng)
    | some sk =>
      let ann : NodeIdAnnounce ByteArray :=
        ⟨nr, fDht.publicKey, .truncate #[AnyNode.ofUdp udpHint, AnyNode.ofTcp tcpHint]⟩
      let inner : RequestBody ByteArray := ⟨nodeIdDataId, Wire.encode ann⟩
      let (nonce, sealed, rng) := sk.sealFresh inner rng
      let req : ContactDataRequest ByteArray := ⟨fSec.publicKey, nonce, sealed⟩
      (some ⟨nodeIdDataId, Wire.encode req⟩, rng)
  let (req500?, rng) := mkDhtReq 500 h.rng
  let (req10?, rng) := mkDhtReq 10 rng
  let h := { h with rng }.clearOut
  let h := match req500? with
    | none => h
    | some b =>
      -- Wrong DHT sender first.
      h.hear (.dhtRequest (pubAddr 0) (mkNode 99).info.key b)
  let wrongRejected := h.events.isEmpty
  let h := match req500? with
    | none => h
    | some b => h.hear (.dhtRequest (pubAddr 0) fDht.publicKey b)
  let got500 := h.events.contains (.nodeId fSec.publicKey fDht.publicKey)
    && h.events.contains (.relay fSec.publicKey tcpHint)
    && h.ov.asked.contains (udpHint, fDht.publicKey)
  let h := h.clearOut
  let h := match req500? with
    | none => h
    | some b => h.hear (.dhtRequest (pubAddr 0) fDht.publicKey b)
  let replayRejected := h.events.isEmpty
  -- setOnline true pauses contact timers; setOnline false resets lastNoReplay and runCount.
  let h := h.call_ (.setOnline fSec.publicKey true)
  let fd := contactDeadlines (β := ByteArray) (σ := Sec) h.state.config h.state.gates
  let onlineQuiet := match h.state.core.contacts.get? fSec.publicKey with
    | some f =>
      (fd.due .lookup f).isNone && (fd.due .nodeIdOnion f).isNone && (fd.due .nodeIdDht f).isNone
    | none => false
  let h := h.call_ (.setOnline fSec.publicKey false)
  let h := match req10? with
    | none => h
    | some b => h.hear (.dhtRequest (pubAddr 0) fDht.publicKey b)
  let got10 := h.events.contains (.nodeId fSec.publicKey fDht.publicKey)
  let resetOk := match h.state.core.contacts.get? fSec.publicKey with
    | some f => f.lookup.runCount == 0 && f.lastNoReplay == 10
    | none => false
  [ equal "noReplay uses UnixTime and bumps monotonically"
      (onionNr.toList, dhtNr.toList) ([1700000000], [1700000001])
  , equal "closeNodes asked for 3 with 1 relay" closeArgs1 [3, 3]
  , holds "closeNodes asked for 2 with 3 relays" (!closeArgs3.isEmpty && closeArgs3.all (· == 2))
  , holds "dhtRequest rejects mismatched sender" wrongRejected
  , holds "dhtRequest accepts valid announce and routes hints" got500
  , holds "dhtRequest rejects replay" replayRejected
  , holds "setOnline true pauses contact timers" onlineQuiet
  , holds "setOnline false resets lastNoReplay and backoff" (got10 && resetOk)
  , holds s!"noReplay fire law: {h.fireNote}" h.fireOk ]

/-- Search for a contact that two nodes know. The second node answers a second later. Returns an entry
for each second in which we sent our node ID: the second, the nodes that got it, and the counters. -/
private def nodeIdPackets (h : Harness) (contact : SecretKey Sec .identity)
    (data : SecretKey Sec .data) (nodes : Array FakeNode) (seconds : Nat) :
    Harness × List (Nat × List Nat × List Nat) :=
  let asked (h : Harness) : Array OpenedAnnounce :=
    (udpAnnounces nodes h.ov.datagrams).filter (·.query.search == contact.publicKey)
  let found (h : Harness) (qs : Array OpenedAnnounce) : Harness :=
    qs.foldl (init := h.clearOut) fun h q => deliverOld h q (.found data.publicKey)
  let counterOf (r : DataRequest ByteArray) : Option Nat := do
    let outer ← data.shared r.key
    let fd ← (⟨r.payload⟩ : Sealed ByteArray (ContactData ByteArray)).open outer r.nonce
    let body ← fd.payload.open (← contact.shared fd.sender) r.nonce
    let announce ← Wire.decode (α := NodeIdAnnounce ByteArray) body.data
    some (announce.noReplay.toNat - 1700000000)
  let h := (h.call_ (.watch contact.publicKey)).stepNext
  let start := h.now
  let h := ((asked h).extract 0 1).foldl (init := h.clearOut) fun h q =>
    deliverOld h q (.found data.publicKey) (nodes.map (·.info))
  let rec go (h : Harness) (late : Array OpenedAnnounce) (log : List (Nat × List Nat × List Nat)) :
      Nat → Harness × List (Nat × List Nat × List Nat)
    | 0 => (h, log.reverse)
    | fuel + 1 =>
      let isLate := !late.isEmpty && (L.latest h.state).all (start + Duration.seconds 1 < ·)
      let h := if isLate then found (h.setTime (start + Duration.seconds 1)) late else h.clearOut.stepNext
      let late := if isLate then #[] else late
      if start + Duration.seconds seconds < h.now then (h, log.reverse)
      else
        let sent := (udpDataRequests nodes h.ov.datagrams).toList.filterMap fun (addr, r, _) =>
          return ((← nodes.findIdx? (·.info.addr == addr)), (← counterOf r))
        let to := (List.range nodes.size).filter fun i => sent.any (·.1 == i)
        let log := if sent.isEmpty then log
          else ((h.now.since start).us / 1_000_000, to, (sent.map (·.2)).eraseDups) :: log
        go (if isLate then h else found h (asked h)) late log fuel
  go h (asked h) [] 200

/-- Let the nodes answer until `limit` that they don't know a contact. We can stop later, because we
always go to the next deadline. -/
private def answerUntil (nodes : Array FakeNode) (h : Harness) (limit : Time) : Nat → Harness
  | 0 => h
  | fuel + 1 =>
    if limit ≤ h.now then h
    else
      let h := h.clearOut.stepNext
      let h := (udpAnnounces nodes h.ov.datagrams).foldl (init := h) fun h q =>
        let isSelf := q.query.search == h.idSec.publicKey
        deliverOld h q (if isSelf then .announced (mkTag 0x42) else .absent (mkTag 1))
      answerUntil nodes h limit fuel

private def testNodeIdPackets : List Check :=
  let nodes := #[mkNode 0, mkNode 1]
  let contact := mkSecret .identity 90
  let (h, log) := nodeIdPackets (bootstrapUdp nodes 8) contact (mkSecret .data 91) nodes 80
  let firstNode := (log.head?.map (·.2.1)).getD []
  -- We know `count` nodes. Count the requests after an answer that contains the node `key`.
  let ask (count : Nat) (key : PublicKey ByteArray .node) : Nat :=
    let nodes := (Array.range count).map (mkNode ·)
    let h := ((bootstrapUdp nodes 8).clearOut.call_ (.watch contact.publicKey)).stepNext
    let qs := (udpAnnounces nodes h.ov.datagrams).filter (·.query.search == contact.publicKey)
    let h := (qs.extract 0 1).foldl (init := h.clearOut) fun h q =>
      deliverOld h q (.absent (mkTag 1)) #[⟨pubAddr 7, key⟩]
    h.ov.datagrams.size
  let own := (bootstrapUdp #[mkNode 0] 8).state.core.nodePub
  let outage (alive : Array FakeNode) : Array (NodeInfo ByteArray) :=
    let h := (bootstrapUdp nodes 8).hear (.dhtReach {})
    let h := { h with ov := { h.ov with randomNodes := alive.map fun (n : FakeNode) => n.info } }
    (h.hear (.dhtReach { connected := true, beyondLan := true })).state.core.circuitNodes.items.items
  let keysOf (nodes : Array (NodeInfo ByteArray)) := (nodes.map (·.key)).toList
  -- Add a node after we searched for a few minutes.
  let lonely := answerUntil #[mkNode 0]
    ((bootstrapUdp #[mkNode 0] 8).call_ (.watch contact.publicKey)) (Time.ofSeconds 1200) 500
  let joined := { lonely with
    ov := { lonely.ov with randomNodes := nodes.map fun (n : FakeNode) => n.info } }.clearOut
  let joined := (joined.hear (.randomNodes 2)).stepUntil (joined.now + Duration.seconds 5)
  let asksNew := (udpAnnounces nodes joined.ov.datagrams).any fun q =>
    q.query.search == contact.publicKey && q.dest.info.key == (mkNode 1).info.key
  [ equal "our node ID goes to each node that knows the contact, and soon again" log
      [ (0, firstNode, [0]), (1, [0, 1].filter (!firstNode.contains ·), [0]), (3, [0, 1], [1])
      , (9, [0, 1], [2]), (21, [0, 1], [3]), (45, [0, 1], [4]), (75, [0, 1], [5]) ]
  , equal "we don't ask ourselves" (ask 3 (mkNode 7).info.key, ask 3 own) (1, 0)
  , equal "only if we know nearly nobody, because our contact may only have told us where it is" (ask 1 own) 1
  , equal "after an outage we only use nodes that answer"
      (keysOf (outage #[mkNode 3])) (keysOf #[(mkNode 3).info])
  , holds "a new node in a small network is asked for our contacts" asksNew
  , holds s!"node ID fire law: {h.fireNote}" h.fireOk ]

/-- Another node answers us. It can belong to somebody who only wants to see our circuits. -/
private def testAnsweringNodes : List Check :=
  let nodes := #[mkNode 0, mkNode 1]
  let offered := mkNode 7
  let contact := mkSecret .identity 90
  let h := ((bootstrapUdp nodes 8).clearOut.call_ (.watch contact.publicKey)).stepNext
  let h := (udpAnnounces nodes h.ov.datagrams).foldl (init := h.clearOut) fun h q =>
    deliverOld h q (.absent (mkTag 1)) #[offered.info]
  let asked := (udpAnnounces (nodes.push offered) h.ov.datagrams).filter
    (·.dest.info.key == offered.info.key)
  let h := asked.foldl (init := h) fun h q => deliverOld h q (.absent (mkTag 1))
  let keys := h.state.core.circuitNodes.items.items.map (·.key)
  [equal "we don't build circuits from the nodes that we ask"
    (!asked.isEmpty, keys.contains offered.info.key, keys.size) (true, false, 2)]

private def testSaveFallback : List Check :=
  let p0 := (mkNode 0).info
  let p1 := (mkNode 1).info
  let p2 := (mkNode 2).info
  let bs := (Array.range 6).map fun i => (mkNode (50 + i)).info
  let ov : FakeOverlay :=
    { reach := { connected := true, beyondLan := true }, randomNodes := #[p0, p1, p2] }
  let h := mkHarness {} ov {} 9
  let h := (#[p1] ++ bs).foldl (fun h n => h.hear (.bootstrap n)) h
  let saved := L.save h.state (UnixTime.ofSeconds 1700000000)
  let want := #[p2, p1, p0] ++ bs.extract 0 5
  -- Reload into a fresh instance: saved nodes populate bootstrapNodes and round-trip.
  let hReload := mkHarness {} {} saved 10
  let resaved := L.save hReload.state (UnixTime.ofSeconds 1700000001)
  -- Ring wrap with 35 circuit nodes: newest 8 are 34..27, no bootstrap fallback.
  let many := (Array.range 35).map fun i => (mkNode (200 + i)).info
  let wrapped := nodesToSave (NodeRing.addAll {} many).1 {} (NodeRing.addAll {} bs).1
  let old := nodesToSave (NodeRing.addAll {} #[p0]).1 (NodeRing.addAll {} #[p0, p1]).1
    (NodeRing.addAll {} #[p1, p2]).1
  let wantWrapped := (Array.range 8).filterMap fun i => many[34 - i]?
  [ equal "save takes newest circuitNodes then deduplicated bootstrap" saved.circuitNodes.items want
  , equal "init loads saved circuitNodes into bootstrapNodes"
      (hReload.state.core.bootstrapNodes.size, hReload.state.core.circuitNodes.size, resaved.circuitNodes.items)
      (8, 0, want)
  , equal "save after ring wrap returns 8 newest" wrapped.items wantWrapped
  , equal "after an outage, we also save nodes that worked before" old.items #[p0, p1, p2] ]

private def replyAllSelf (nodes : Array FakeNode) (h : Harness) : Nat → Harness
  | 0 => h
  | k + 1 =>
    let oas := udpAnnounces nodes h.ov.datagrams
    if oas.isEmpty then h
    else
      let h := h.clearOut
      let h := oas.foldl (init := h) fun h oa =>
        let status :=
          if oa.query.cookie == Tag32.zero then .absent (mkTag 0x55)
          else .announced (mkTag 0x55)
        let missing := nodes.filter fun n =>
          !h.state.core.announceNodes.any (·.node.key == n.info.key)
        deliverOld h oa status (missing.map (·.info))
      replyAllSelf nodes h k

/-- We start with 120 contacts, and all of them are offline. Nobody answers. -/
private def testManyContacts : List Check :=
  let nodes := (Array.range 8).map (mkNode ·)
  let keys := (Array.range 120).map fun i => (mkSecret .identity (300 + i)).publicKey
  let watchAll (h : Harness) : Harness := keys.foldl (fun h key => h.call_ (.watch key)) h
  -- The number of packets every 50 ms, and all packets.
  let watchFor (steps : Nat) (h : Harness) : Harness × Array Nat × Array (SocketAddr × ByteArray) :=
    (List.range steps).foldl (init := (h, #[], #[])) fun (h, counts, all) _ =>
      let h := h.clearOut.stepUntil (h.now + Duration.millis 50) 1000
      (h, counts.push h.ov.datagrams.size, all ++ h.ov.datagrams)
  let asked (sent : Array (SocketAddr × ByteArray)) : Nat :=
    let sought := (udpAnnounces nodes sent).map (·.query.search)
    (keys.filter sought.contains).size
  let most (counts : Array Nat) : Nat := counts.foldl max 0
  -- The client adds the contacts before we have a circuit, or after that.
  let start := bootstrapUdp nodes 8 (prepare := watchAll)
  let (early, earlyCounts, earlySent) := watchFor 100 start
  let earlyCounts := earlyCounts.push start.ov.datagrams.size
  let (late, lateCounts, lateSent) := watchFor 100 (watchAll (bootstrapUdp nodes 8))
  let slow := (watchFor 1200 late).2.1
  [ equal "we look for all contacts" (asked earlySent, asked lateSent) (120, 120)
  , holds s!"but not at once (got {most earlyCounts}, {most lateCounts} packets)"
      (most earlyCounts ≤ 32 && most lateCounts ≤ 32)
  , holds s!"also not later (got {most slow} packets)" (most slow ≤ 32)
  , holds s!"many contacts fire law: {early.fireNote} {late.fireNote}" (early.fireOk && late.fireOk) ]

private def testSmallNetworkAndFireLaw : List Check :=
  -- 8-node network (7..11 range): lastPopulated must be set and not repopulate every second.
  let nodes := (Array.range 8).map (mkNode ·)
  let ov : FakeOverlay :=
    { reach := { connected := true, beyondLan := true }, randomNodes := nodes.map (·.info) }
  let h := (mkHarness {} ov {} 11).wakeAt (Time.ofSeconds 1003)
  let h := replyAllSelf nodes h 6
  let count8 := h.state.core.announceNodes.size
  -- Step to 1006, then to next announce (~1018).
  let h := replyAllSelf nodes (h.wakeAt (Time.ofSeconds 1006)) 6
  let lpAt6 := h.state.core.lastPopulated
  let hasSlack := match soloDeadlines.due .announce h.state with
    | some w => w.earliest < w.latest && w.earliest ≥ Time.ofSeconds 1016
    | none => false
  let h := h.stepNext
  let lpAfter18 := h.state.core.lastPopulated
  let statusNonEmpty := !(L.status h.state h.now).isEmpty
  -- Step through 120 s of replies and check fire law; then check stable keepalive sends 1 packet.
  let h := (List.range 12).foldl (init := replyAllSelf nodes h 4) fun h _ =>
    let h := h.stepNext
    replyAllSelf nodes h 4
  let lpStill3 := h.state.core.lastPopulated
  -- Fire law when all sends fail and clock jumps.
  let hFail := { h with ov := { h.ov with defaultSendOk := false, routeResult := 0 } }
  let fSec := mkSecret .identity 120
  let hFail := hFail.call_ (.watch fSec.publicKey)
  let hFail := hFail.call_ (.setNodeId fSec.publicKey (mkSecret .node 121).publicKey)
  let hFail := hFail.call_ (.searchGroup (mkSignPub 122) none)
  let hFail := (List.range 25).foldl (fun h _ => h.stepNext) hFail
  let hFail := hFail.wakeAt (hFail.now + Duration.seconds 500)
  -- Fire law under degenerate zero-duration config.
  let zeroCfg : Config :=
    { announceNew := .zero, announceStored := .zero, announceStable := .zero
      nodeTimeout := .zero, circuitFirstTimeout := .zero, circuitTimeout := .zero
      populateInterval := .zero, nodeIdOnionInterval := .zero, nodeIdDhtInterval := .zero
      downDelay := .zero }
  let hZero := mkHarness zeroCfg ov {} 12
  let hZero := (List.range 10).foldl (fun h _ => h.stepNext) hZero
  -- Also exercise waking at `earliest` (slack boundary) to verify fire law when firing early.
  let hEarly := match L.earliest h.state with
    | some t => h.wakeAt t
    | none => h
  [ equal "8-node network stores all 8 nodes" count8 8
  , equal "lastPopulated set on initial populate" lpAt6 (some (Time.ofSeconds 1006))
  , holds "stored announce window uses slack and waits >= 13 s" hasSlack
  , equal "8-node network does not repopulate at 18 s" lpAfter18 lpAt6
  , equal "8-node network keeps lastPopulated across 120 s" lpStill3 lpAt6
  , holds "status is non-empty" statusNonEmpty
  , holds s!"normal fire law: {h.fireNote}" h.fireOk
  , holds s!"early-slack fire law: {hEarly.fireNote}" hEarly.fireOk
  , holds s!"failed-send fire law: {hFail.fireNote}" hFail.fireOk
  , holds s!"zero-config fire law: {hZero.fireNote}" hZero.fireOk ]

private def testWantsAndLayerWoke : List Check :=
  let n0 := (mkNode 0).info
  let mKey := (mkSecret .member 5).publicKey
  let pid : Overlay.EndpointId .member := ⟨1⟩
  let addr := pubAddr 0
  let wanted : List (Overlay.Event ByteArray) :=
    [ .datagram .rendezvous PacketType.announceResponseOld addr none .empty
    , .onionResponse .empty
    , .dhtRequest addr n0.key ⟨nodeIdDataId, .empty⟩
    , .bootstrap n0
    , .sharedRelays #[] #[]
    , .dhtReach {}
    , .randomNodes 1 ]
  let ignored : List (Overlay.Event ByteArray) :=
    [ .datagram .dht 0 addr none .empty
    , .datagram .lan 0x21 addr none .empty
    , .datagram .onionRouter 0x80 addr none .empty
    , .datagram .session 0x18 addr none .empty
    , .datagram .group 0x5a addr none .empty
    , .datagram .unknown 0xff addr none .empty
    , .nodeRelayed (.direct addr) .empty
    , .groupRelayed pid (.direct addr) .empty
    , .nodePeerRoute n0.key none none
    , .groupPeerRoute pid mKey none
    , .nodePeerWritable n0.key
    , .groupPeerWritable pid mKey
    , .selfAddr none
    , .groupRelays pid #[] ]
  let nodes := #[mkNode 0]
  let ov : FakeOverlay :=
    { reach := { connected := true, beyondLan := true }, randomNodes := nodes.map (·.info) }
  let h := (mkHarness {} ov {} 13).waited.setTime (Time.ofSeconds 1003)
  let ((), st, ov', ctx', _) := Handler.run runOverlay L.handleTimer h.state h.ov h.ctx
  let noErrors := (errors ctx').isEmpty
  let advanced := (L.earliest st).all (Time.ofSeconds 1003 < ·)
  [ holds "filter accepts all handled overlay events" (wanted.all L.filter)
  , holds "filter rejects all unhandled overlay events" (ignored.all (!L.filter ·))
  , holds "layer.handleTimer runs without error logs and advances deadlines"
      (noErrors && advanced && !ov'.datagrams.isEmpty) ]

private def mkNodeIdRequest (sender : SecretKey Sec .identity) (recvId : PublicKey ByteArray .identity)
    (nodeId : PublicKey ByteArray .node) (nr : UInt64) (rng : Entropy ByteArray Sec) :
    Option (RequestBody ByteArray) × Entropy ByteArray Sec :=
  match sender.shared recvId with
  | none => (none, rng)
  | some sk =>
    let ann : NodeIdAnnounce ByteArray := ⟨nr, nodeId, .empty⟩
    let inner : RequestBody ByteArray := ⟨nodeIdDataId, Wire.encode ann⟩
    let (nonce, sealed, rng) := sk.sealFresh inner rng
    let req : ContactDataRequest ByteArray := ⟨sender.publicKey, nonce, sealed⟩
    (some ⟨nodeIdDataId, Wire.encode req⟩, rng)

private def deliverNodeId (h : Harness) (sender : SecretKey Sec .identity)
    (nodeId : PublicKey ByteArray .node) (nr : UInt64) : Harness :=
  let (req?, rng) := mkNodeIdRequest sender h.state.core.idPub nodeId nr h.rng
  let h := { h with rng }
  match req? with
  | some b => h.hear (.dhtRequest (pubAddr 0) nodeId b)
  | none => h

private def testClearNodeIdAndUnwatch : List Check :=
  let nodes := #[mkNode 0]
  let h := (bootstrapUdp nodes 20).clearOut
  let fSec := mkSecret .identity 130
  let fData := mkSecret .data 131
  let fDht1 := (mkSecret .node 132).publicKey
  let fDht2 := (mkSecret .node 133).publicKey
  -- clearNodeId on an unknown key is a no-op.
  let h := h.call_ (.clearNodeId fSec.publicKey)
  let unknownOk := h.state.core.contacts.size == 0
  -- Watch, receive dhtpk, trigger one successful DHT send, then one failed send.
  let h := h.call_ (.watch fSec.publicKey)
  let h := deliverNodeId h fSec fDht1 500
  let h := h.stepNext
  let sentAfterOk := (h.state.core.contacts.get? fSec.publicKey).map fun f =>
    (f.nodeId, f.lastNodeIdDht.isSome, f.lastSentNoReplay)
  let h := { h with ov := { h.ov with routeResult := 0 } }.clearOut
  let h := h.wakeAt (h.now + Duration.seconds 20)
  let qOld := (udpAnnounces nodes h.ov.datagrams).filter (·.query.search == fSec.publicKey)
  let hadFail := (h.state.core.contacts.get? fSec.publicKey).any (·.nodeIdDhtFail.isSome)
  let sentNrBefore := ((h.state.core.contacts.get? fSec.publicKey).map (·.lastSentNoReplay)).getD 0
  -- Clear the node ID and check that DHT send state resets while replay counters stay.
  let h := h.clearOut.call_ (.clearNodeId fSec.publicKey)
  let fd := contactDeadlines (β := ByteArray) (σ := Sec) h.state.config h.state.gates
  let clearedState := (h.state.core.contacts.get? fSec.publicKey).map fun f =>
    (f.nodeId, f.lastNodeIdDht, f.nodeIdDhtFail, f.lastNoReplay,
      f.lastSentNoReplay == sentNrBefore, (fd.due .nodeIdDht f).isNone)
  let h := deliverNodeId h fSec fDht1 500
  let replayBlocked := !h.events.any fun | .nodeId _ _ => true | _ => false
  let h := { h with ov := { h.ov with routeResult := 1 } }
  let h := h.clearOut.wakeAt (h.now + Duration.seconds 1)
  let noRouteWhileCleared := h.ov.routed.isEmpty
  -- Setting a new key sends right away without waiting on the old interval or backoff.
  let h := h.clearOut.call_ (.setNodeId fSec.publicKey fDht2)
  let h := h.stepNext
  let routedNew := h.ov.routed.map (·.1)
  -- Unwatch after dhtpk leaves no stale contact state (L11).
  let h := deliverNodeId h fSec fDht2 600
  let h := h.clearOut.call_ (.unwatch fSec.publicKey)
  let unwatchedOk :=
    (h.state.core.contacts.get? fSec.publicKey).isNone
      && h.state.core.contacts.size == 0
      && h.state.core.contacts.latest.isNone
      && sizeOf h.state "contacts" == some (0, none)
      && sizeOf h.state "contactNodes" == some (0, some 0)
      && sizeOf h.state "contactRecent" == some (0, some 0)
  let h := deliverNodeId h fSec fDht2 700
  let ignoredWhileUnwatched :=
    h.events.isEmpty && (h.state.core.contacts.get? fSec.publicKey).isNone
  let (rewatchReady, h) := h.call (.watch fSec.publicKey)
  let freshState := (h.state.core.contacts.get? fSec.publicKey).map fun f =>
    (f.nodeId, f.lastNoReplay, f.lastSentNoReplay, f.dataReady, f.lookup.nodes.isEmpty)
  let h := match qOld[0]? with
    | some q => deliverOld h q (.found fData.publicKey)
    | none => h
  let staleReplyIgnored :=
    !qOld.isEmpty
      && (h.state.core.contacts.get? fSec.publicKey).any (·.lookup.nodes.isEmpty)
      && !h.events.contains (.dataReady fSec.publicKey true)
  let h := deliverNodeId h fSec fDht1 10
  let rewatchAccepted := h.events.contains (.nodeId fSec.publicKey fDht1)
  [ holds "clearNodeId on unknown key is a no-op" unknownOk
  , holds "contact recorded nodeId and DHT send before clear"
      (sentAfterOk.any fun (k, sent, nr) => k == some fDht1 && sent && nr > 0)
  , holds "failed DHT send recorded backoff before clear" hadFail
  , equal "clearNodeId clears nodeId and DHT send state only" clearedState
      (some (none, none, none, 500, true, true))
  , holds "clearNodeId preserves replay protection and stops routing"
      (replayBlocked && noRouteWhileCleared)
  , equal "setNodeId after clearNodeId routes promptly" routedNew #[fDht2]
  , holds "unwatch after dhtpk removes contact and timers" unwatchedOk
  , holds "dhtpk ignored while unwatched" ignoredWhileUnwatched
  , equal "rewatch starts with clean state" (rewatchReady, freshState)
      (false, some (none, 0, 0, false, true))
  , holds "rewatch ignores stale lookup reply and accepts fresh dhtpk"
      (staleReplyIgnored && rewatchAccepted)
  , holds s!"clearNodeId/unwatch fire law: {h.fireNote}" h.fireOk ]

/-- Check that we tell a contact our node ID when it comes back after a long time. c-toxcore can't
connect to us without it. -/
private def testContactReturns : List Check :=
  let nodes := #[mkNode 0]
  let contact := mkSecret .identity 90
  let h := answerUntil nodes
    ((bootstrapUdp nodes 8).call_ (.watch contact.publicKey)) (Time.ofSeconds 1900) 500
  -- The DHT doesn't know the contact at first.
  let h := { h with ov := { h.ov with routeResult := 0 } }.clearOut
  let h := deliverNodeId h contact (mkNode 9).info.key 500
  let back := h.now
  let h := h.stepUntil (back + Duration.seconds 3)
  let asked := (udpAnnounces nodes h.ov.datagrams).any (·.query.search == contact.publicKey)
  [ equal "we try to tell it after 0, 1 and 3 seconds" h.ov.routed.size 3
  , holds "we search for it at once" asked
  , holds s!"returning contact fire law: {h.fireNote}" h.fireOk ]

private def testCountsAndSizes : List Check :=
  let nodes := #[mkNode 0]
  let cand := (mkNode 1).info
  let h := (bootstrapUdp nodes 21).clearOut
  let fSec := mkSecret .identity 140
  let fData := mkSecret .data 141
  let fDht := (mkSecret .node 142).publicKey
  let h := (h.call_ (.watch fSec.publicKey)).stepNext
  let fq := (udpAnnounces nodes h.ov.datagrams).filter (·.query.search == fSec.publicKey)
  let h := fq.foldl (init := h) fun h q => deliverOld h q (.found fData.publicKey) #[cand]
  let countOf (s : St) (k : UInt8) : PacketCount := (L.counts s)[k]?.getD {}
  let totalBytes (s : St) : Nat := (L.counts s).foldl (fun n _ c => n + c.bytes) 0
  -- Outbound 0x85 carrying body.id = 0x83 must not bump 0x83 or double-count bytes.
  let c83Before := countOf h.state PacketType.announceRequestOld
  let c85Before := countOf h.state PacketType.onionDataRequest
  let bytesBeforeOut := totalBytes h.state
  let body83 : RequestBody ByteArray := ⟨PacketType.announceRequestOld, .mk #[1, 2, 3, 4]⟩
  let (sentOut, h) := h.clearOut.call (.sendData fSec.publicKey body83)
  let outQuerySz :=
    ((udpDataRequests nodes h.ov.datagrams)[0]?).map fun (_, r, _) =>
      (Wire.encode (β := ByteArray) (OnionQuery.data r)).size
  let c83AfterOut := countOf h.state PacketType.announceRequestOld
  let c85AfterOut := countOf h.state PacketType.onionDataRequest
  let bytesDeltaOut := totalBytes h.state - bytesBeforeOut
  -- Inbound 0x86 carrying body.id = 0x83 and body.id = 0x55 must only bump 0x86.
  let (in83?, rng) := mkDataResponse fSec h.idSec.publicKey h.state.core.dataPub body83 h.rng
  let body55 : RequestBody ByteArray := ⟨0x55, .mk #[9, 8]⟩
  let (in55?, rng) := mkDataResponse fSec h.idSec.publicKey h.state.core.dataPub body55 rng
  let h := { h with rng }.clearOut
  let c86Before := countOf h.state PacketType.onionDataResponse
  let bytesBeforeIn := totalBytes h.state
  let h := match in83? with
    | some b => h.hear (.datagram .rendezvous PacketType.onionDataResponse (pubAddr 0) none b)
    | none => h
  let h := match in55? with
    | some b => h.hear (.datagram .rendezvous PacketType.onionDataResponse (pubAddr 0) none b)
    | none => h
  let wantInBytes := (in83?.map (·.size)).getD 0 + (in55?.map (·.size)).getD 0
  let c83AfterIn := countOf h.state PacketType.announceRequestOld
  let c86AfterIn := countOf h.state PacketType.onionDataResponse
  let bytesDeltaIn := totalBytes h.state - bytesBeforeIn
  let has55 := (L.counts h.state).contains 0x55
  let delivered83 := h.events.contains (.data fSec.publicKey body83)
  -- Record 0 packets when routeResult is 0 and 3 when routeResult is 3.
  let h := { h with ov := { h.ov with routeResult := 0 } }
  let h := h.call_ (.setNodeId fSec.publicKey fDht)
  let h := h.stepNext
  let hasDhtAfterZero := (L.counts h.state).contains nodeIdDataId
  let h := { h with ov := { h.ov with routeResult := 3 } }
  let h := h.wakeAt (h.now + Duration.seconds 3)
  let cDhtAfter3 := countOf h.state nodeIdDataId
  let h := deliverNodeId h fSec fDht 42
  let cDhtAfterIn := countOf h.state nodeIdDataId
  let oneDhtSz := 1 + minNodeIdAnnounceSize
  -- Check sizes for relays, onionRelays, contactRecent, and groupRecent.
  let r0 := (mkNode 10).info
  let r1 := (mkNode 11).info
  let h := h.hear (.sharedRelays #[r0, r1] #[r0])
  let chatId := mkSignPub 143
  let h := (h.clearOut.call_ (.searchGroup chatId none)).stepNext
  let gTarget := (h.state.core.groups.get? chatId).map (·.lookup.target)
  let gq := (udpAnnounces nodes h.ov.datagrams).filter fun oa => some oa.query.search == gTarget
  let h := gq.foldl (init := h) fun h q => deliverOld h q (.absent (mkTag 6)) #[cand]
  [ equal "outbound 0x85 does not collide with 0x83 or double-count"
      (sentOut, c83AfterOut == c83Before, c85AfterOut.packets - c85Before.packets,
        some (c85AfterOut.bytes - c85Before.bytes), some bytesDeltaOut)
      (1, true, 1, outQuerySz, outQuerySz)
  , equal "inbound 0x86 does not collide with 0x83 or double-count"
      (delivered83, c83AfterIn == c83Before, c86AfterIn.packets - c86Before.packets,
        c86AfterIn.bytes - c86Before.bytes, bytesDeltaIn, has55)
      (true, true, 2, wantInBytes, wantInBytes, false)
  , equal "sendNodeIdOverDht records 0 on failure and sent on success"
      (hasDhtAfterZero, cDhtAfter3, cDhtAfterIn)
      (false, ⟨3, 3 * oneDhtSz⟩, ⟨4, 4 * oneDhtSz⟩)
  , equal "sizes include relays, onionRelays, and lookup recent"
      (sizeOf h.state "relays", sizeOf h.state "onionRelays",
        sizeOf h.state "contactRecent", sizeOf h.state "groupRecent")
      (some (2, none), some (1, none), some (1, some maxRecentlyPinged),
        some (1, some maxRecentlyPinged))
  , holds s!"counts/sizes fire law: {h.fireNote}" h.fireOk ]

private abbrev Circuits := FirstHops ByteArray × CircuitTable ByteArray Sec

/-- Circuits that start with UDP. -/
private def near (working : Array (NodeInfo ByteArray))
    (unknown : Array (NodeInfo ByteArray) := #[]) : CircuitNodes ByteArray :=
  { direct := true, working, unknown }

/-- Circuits that start at a relay. -/
private def behind (relays working : Array (NodeInfo ByteArray)) : CircuitNodes ByteArray :=
  { working, relays }

private def runSelect (cfg : Config) (circuits : Circuits) (nodes : CircuitNodes ByteArray)
    (number : Option UInt32) (now : Time) (seed : Nat)
    (dest : PublicKey ByteArray .node := PublicKey.zero .node)
    (use : CircuitUse := .announce) : Circuits × Option (Circuit ByteArray Sec) :=
  let ctx : StepCtx ByteArray Sec :=
    { clock := ⟨now, UnixTime.ofSeconds 1700000000⟩
      entropy := FakeCrypto.entropyOfNat seed
      keys := KeyRing.empty }
  let (hops, table, circuit) := (Handler.run runOverlay
    (selectCircuit (ε := Empty) cfg use circuits.1 circuits.2 nodes dest number)
    () {} ctx).1
  ((hops, table), circuit)

private def mkRing (infos : Array (NodeInfo ByteArray)) : Array (NodeInfo ByteArray) :=
  (NodeRing.addAll {} infos).1.items.items

private def testCircuitSelection : List Check :=
  let t0 := Time.ofSeconds 100
  let cfg : Config := {}
  let emptyT : Circuits := (.empty, .empty)
  let n0 := (mkNode 0).info
  let n1 := (mkNode 1).info
  let n2 := (mkNode 2).info
  let ring3 := mkRing #[n0, n1, n2]
  let distinct3 := (List.range 30).all fun seed =>
    match (runSelect cfg emptyT (near ring3) (some 0) t0 seed).2 with
    | some p =>
      match p.first with
      | .node a => a.key != p.b.key && a.key != p.c.key && p.b.key != p.c.key
      | .relay _ => false
    | none => false
  let ring2 := mkRing #[n0, n1]
  let noAdj2 := (List.range 20).all fun seed =>
    match (runSelect cfg emptyT (near ring2) (some 0) t0 seed).2 with
    | some p =>
      match p.first with
      | .node a => a.key != p.b.key && p.b.key != p.c.key
      | .relay _ => false
    | none => false
  let ring1 := mkRing #[n0]
  let singleOk := (runSelect cfg emptyT (near ring1) (some 0) t0 1).2.isSome
  let relayDistinct := (List.range 20).all fun seed =>
    match (runSelect cfg emptyT (behind #[n0] ring3) (some 0) t0 seed).2 with
    | some p =>
      p.first == .relay n0.key && p.b.key != n0.key && p.c.key != n0.key && p.b.key != p.c.key
    | none => false
  -- IPv6 filtering on hop 1 when ipv6 = false.
  let cfg4 : Config := { ipv6 := false }
  let v6a := (mkNode 10 (v6 1)).info
  let v6b := (mkNode 11 (v6 2)).info
  let v4c := (mkNode 12 (v4 1 2 3 4)).info
  let mixedRing := mkRing #[v6a, v6b, v4c]
  let v4Hop1Only := (List.range 20).all fun seed =>
    match (runSelect cfg4 emptyT (near mixedRing) (some 0) t0 seed).2 with
    | some p =>
      p.first == .node v4c && p.b.key != v4c.key && p.c.key != v4c.key && p.b.key != p.c.key
    | none => false
  let v6OnlyRing := mkRing #[v6a, v6b]
  let v6Blocked := !(near v6OnlyRing).canBuild cfg4
    && (runSelect cfg4 emptyT (near v6OnlyRing) (some 0) t0 1).2.isNone
  let relay : NodeInfo ByteArray := ⟨v4 9 9 9 9 443, PublicKey.zero .node⟩
  let v6Relay := { near v6OnlyRing with relays := #[relay] }
  let v6FallsBack := v6Relay.canBuild cfg4
    && ((runSelect cfg4 emptyT v6Relay (some 0) t0 1 n0.key).2.map (·.first)
      == some (.relay relay.key))
  -- Skip a circuit in slot 0 after circuitFirstTimeout (4 s) even before circuitTimeout (10 s).
  let ((hops0, tbl0), p0?) := runSelect cfg emptyT (near ring1) (some 0) t0 5
  let reuseCheck := match p0? with
    | none => (false, false)
    | some p0 =>
      let busy := { p0 with uses := cfg.circuitMaxUses, lastUsed := t0, lastSuccess := t0, created := t0 }
      let circuits := (hops0, (tbl0.insert 0 busy).1)
      let t3 := t0 + Duration.seconds 3
      let t5 := t0 + Duration.seconds 5
      let (_, at3?) := runSelect cfg circuits (near ring1) (some 0) t3 6
      let ((_, tbl5), at5?) := runSelect cfg circuits (near ring1) (some 0) t5 7
      let reusedLive := at3?.any fun p => p.created == t0 && p.uses == cfg.circuitMaxUses + 1
      let skippedDead := busy.timedOut cfg t5
        && at5?.any (fun p => p.created == t5)
        && ((tbl5.get? 0).any fun p => p.created == t5)
      (reusedLive, skippedDead)
  -- LAN-only (connected = true, empty circuitNodes) falls back to onionRelays.
  let bs := mkNode 30
  let lanCanBuild := { near #[] #[bs.info] with relays := #[relay] }.canBuild cfg
  let ov : FakeOverlay :=
    { reach := { connected := true, beyondLan := false }, onionRelaysReply := #[relay] }
  let hLan := ((mkHarness {} ov {} 22).hear (.bootstrap bs.info)).wakeAt (Time.ofSeconds 1006)
  -- UDP is blocked, but there's another node in our own network. It can't reach anybody outside.
  let neighbour := mkNode 31 (v4 192 168 1 2)
  let officeOf (relays : Array (NodeInfo ByteArray)) (seconds : Nat) : Bool × Bool :=
    let ov := { ov with onionRelaysReply := relays, randomNodes := #[neighbour.info] }
    let h := ((mkHarness {} ov {} 23).hear (.bootstrap bs.info)).stepUntil
      (Time.ofSeconds (1000 + seconds))
    (h.ov.datagrams.isEmpty, h.ov.onionSends.isEmpty)
  -- The destination must not find out who we are.
  let startsAt (dest : PublicKey ByteArray .node) (nodes : CircuitNodes ByteArray) :
      List (Option Bool) :=
    ((List.range 60).map fun seed =>
      (runSelect cfg emptyT nodes none t0 seed dest).2.map (·.firstKey == dest)).eraseDups
  let eight := (Array.range 8).map fun i => (mkNode i).info
  -- One person runs many nodes on a host.
  let crowd := (Array.range 20).map fun i =>
    (⟨v4 9 9 9 9 (2000 + i).toUInt16, (mkNode (200 + i)).info.key⟩ : NodeInfo ByteArray)
  let hostsDiffer := (List.range 60).all fun seed =>
    (runSelect cfg emptyT (near (crowd ++ #[n0, n1, n2])) none t0 seed).2.any fun p =>
      match p.first with
      | .node a => !a.addr.ip.sameHost p.b.addr.ip && !a.addr.ip.sameHost p.c.addr.ip
          && !p.b.addr.ip.sameHost p.c.addr.ip
      | .relay _ => false
  [ holds "3-node endpoint samples 3 distinct hops" distinct3
  , holds "2-node endpoint avoids adjacent duplicate hops" noAdj2
  , holds "1-node endpoint still builds a circuit" singleOk
  , holds "TCP relay circuit avoids repeating relay and hop 2" relayDistinct
  , holds "ipv6 false picks only IPv4 for hop 1" v4Hop1Only
  , holds "ipv6 false rejects IPv6-only endpoint without relay" v6Blocked
  , holds "ipv6 false falls back to relay on IPv6-only endpoint" v6FallsBack
  , equal "reusedIdx reuses live circuit and skips timed-out circuit" reuseCheck (true, true)
  , equal "a node in our own network doesn't keep us from using a relay outside"
      (officeOf #[relay] 1) (true, false)
  , equal "without a relay outside we use the nodes in our own network, but wait for others first"
      (officeOf #[] 4, officeOf #[] 5) ((true, true), (false, true))
  , equal "circuits don't start at the destination" (startsAt n0.key (near eight)) [some false]
  , equal "not even with three nodes" (startsAt n0.key (near ring3)) [some false]
  , equal "not even if it's our only relay" (startsAt relay.key (behind #[relay] eight)) [none]
  , equal "not even if the others may be gone" (startsAt n0.key (near #[n0] eight)) [none]
  , equal "also not if it's the only node" (startsAt n0.key (near #[n0])) [none]
  , equal "unless we have waited for others" (startsAt n0.key { near #[n0] with isSmall := true })
      [some true]
  , holds "the nodes of a circuit are on different hosts" hostsDiffer
  , holds "connected with empty circuitNodes falls back to onionRelays"
      (lanCanBuild && hLan.ov.datagrams.isEmpty && !hLan.ov.onionSends.isEmpty && hLan.fireOk) ]

private def testInvalidGroupAnnounceFilter : List Check :=
  let nodes := #[mkNode 0]
  let h := (bootstrapUdp nodes 23).clearOut
  let chatId := mkSignPub 150
  let validAnn : GroupAnnounce ByteArray := ⟨(mkSecret .member 151).publicKey, some (v4 1 2 3 4), none⟩
  let empty1 : GroupAnnounce ByteArray := ⟨(mkSecret .member 152).publicKey, none, none⟩
  let empty2 : GroupAnnounce ByteArray := ⟨(mkSecret .member 153).publicKey, none, none⟩
  let pa : PublicAnnounce ByteArray := ⟨chatId, validAnn⟩
  let h := h.call_ (.searchGroup chatId (some pa))
  let target := (h.state.core.groups.get? chatId).map (·.lookup.target)
  let gq1 := (udpAnnounces nodes h.ov.datagrams).filter fun oa => some oa.query.search == target
  let mixed : BoundedArray maxSentAnnounces (GroupAnnounce ByteArray) := .truncate #[empty1, validAnn, empty2]
  let h := (h.clearOut.setTime (Time.ofSeconds 1007))
  let h := match gq1[0]? with
    | some oa => deliverNew h oa (.absent (mkTag 1)) (GroupAnnounce.listCodec.encode mixed)
    | none => h
  let mixedEmitted := h.events.filterMap fun
    | .groupAnnounces cid anns => if cid == chatId then some anns.items else none
    | _ => none
  -- All-invalid response emits no groupAnnounces event.
  let h := (h.clearOut.stepUntil (Time.ofSeconds 1011))
  let gq2 := (udpAnnounces nodes h.ov.datagrams).filter fun oa => some oa.query.search == target
  let onlyEmpty : BoundedArray maxSentAnnounces (GroupAnnounce ByteArray) := .truncate #[empty1]
  let h := h.clearOut.setTime (Time.ofSeconds 1012)
  let h := match gq2[0]? with
    | some oa => deliverNew h oa (.absent (mkTag 2)) (GroupAnnounce.listCodec.encode onlyEmpty)
    | none => h
  let emptyEmitted := h.events.any fun | .groupAnnounces _ _ => true | _ => false
  [ equal "mixed 0x88 filters out invalid group announces" mixedEmitted #[#[validAnn]]
  , equal "all-invalid 0x88 emits no groupAnnounces event" emptyEmitted false
  , holds s!"group announce filter fire law: {h.fireNote}" h.fireOk ]

private def testSecurityHardening : List Check :=
  let nodes := #[mkNode 0]
  let h := (bootstrapUdp nodes 24).clearOut
  let fSec := mkSecret .identity 160
  let fDht := (mkSecret .node 161).publicKey
  let h := h.call_ (.watch fSec.publicKey)
  -- 1. applyNodeId rejects self nodePub without emitting .nodeId or advancing lastNoReplay.
  let hSelfNode := deliverNodeId h.clearOut fSec h.state.core.nodePub 500
  let selfNodeRejected :=
    hSelfNode.events.isEmpty
      && (hSelfNode.state.core.contacts.get? fSec.publicKey).any (fun f => f.lastNoReplay == 0 && f.nodeId.isNone)
  -- 2. applyNodeId on public DHT (beyondLan = true) filters non-public/port-0 .udp close nodes.
  let goodUdpHint := (mkNode 44).info
  let annHints1 : NodeIdAnnounce ByteArray :=
    ⟨100, fDht, .truncate
      #[ AnyNode.ofUdp ⟨v4 127 0 0 1, (mkNode 40).info.key⟩
       , AnyNode.ofUdp ⟨v4 169 254 169 254, (mkNode 41).info.key⟩
       , AnyNode.ofUdp ⟨v4 0 0 0 0, (mkNode 42).info.key⟩
       , AnyNode.ofUdp goodUdpHint ]⟩
  let annHints2 : NodeIdAnnounce ByteArray :=
    ⟨101, fDht, .truncate #[AnyNode.ofUdp ⟨v4 1 2 3 4 0, (mkNode 43).info.key⟩]⟩
  let sendAnnHints (cur : Harness) (ann : NodeIdAnnounce ByteArray) : Harness :=
    match fSec.shared cur.state.core.idPub with
    | none => cur
    | some sk =>
      let inner : RequestBody ByteArray := ⟨nodeIdDataId, Wire.encode ann⟩
      let (nonce, sealed, rng) := sk.sealFresh inner cur.rng
      let req : ContactDataRequest ByteArray := ⟨fSec.publicKey, nonce, sealed⟩
      ({ cur with rng }).hear (.dhtRequest (pubAddr 0) fDht ⟨nodeIdDataId, Wire.encode req⟩)
  let hHints := sendAnnHints (sendAnnHints h.clearOut annHints1) annHints2
  let onlyGoodAsked := hHints.ov.asked == #[(goodUdpHint, fDht)]
  -- 3. Self-sender (sender == self idPub) ignored in handleDhtRequest and handleDeliveryBytes .data.
  let hSelfChecked := match h.ctx.keys.exportBox? h.state.core.idHandle with
    | none => (false, false)
    | some selfSec =>
      let selfPub : PublicKey ByteArray .identity := selfSec.publicKey
      let hSelfWatched := h.call_ (.watch selfPub) |>.clearOut
      let selfDhtOk := match selfSec.shared selfPub with
        | none => false
        | some sk =>
          let ann : NodeIdAnnounce ByteArray := ⟨1, fDht, .empty⟩
          let inner : RequestBody ByteArray := ⟨nodeIdDataId, Wire.encode ann⟩
          let (nonce, sealed, rng) := sk.sealFresh inner hSelfWatched.rng
          let req : ContactDataRequest ByteArray := ⟨selfPub, nonce, sealed⟩
          let h' := ({ hSelfWatched with rng }).hear (.dhtRequest (pubAddr 0) fDht ⟨nodeIdDataId, Wire.encode req⟩)
          h'.events.isEmpty
      let selfDataOk :=
        let body : RequestBody ByteArray := ⟨32, ByteArray.mk #[1, 2, 3, 4, 5]⟩
        let h' := deliverDataFrom hSelfWatched.clearOut selfSec body
        h'.events.isEmpty
      (selfDhtOk, selfDataOk)
  -- 4. pingNodes rejects non-routable (0.0.0.0, broadcast, ULA, multicast, port 0) from public source,
  -- and over TCP relay (source = none) accepts LAN candidates only from LAN responders.
  let hPing := (bootstrapUdp nodes 25).clearOut
  let hPing := (hPing.call_ (.watch fSec.publicKey)).stepNext
  let qs := (udpAnnounces nodes hPing.ov.datagrams).filter (·.query.search == fSec.publicKey)
  let badPingNodes : Array (NodeInfo ByteArray) :=
    #[ ⟨v4 0 0 0 0, (mkNode 60).info.key⟩
     , ⟨v4 255 255 255 255, (mkNode 61).info.key⟩
     , ⟨v4 169 254 169 254, (mkNode 62).info.key⟩
     , ⟨v4 1 2 3 4 0, (mkNode 63).info.key⟩ ]
  let hPing := hPing.clearOut
  let hPing := match qs[0]? with
    | some q => deliverOld hPing q (.absent (mkTag 9)) badPingNodes
    | none => hPing
  let pingFiltered := hPing.ov.datagrams.isEmpty
  let hPing2 := (bootstrapUdp nodes 26).clearOut
  let hPing2 := (hPing2.call_ (.watch fSec.publicKey)).stepNext
  let qs2 := (udpAnnounces nodes hPing2.ov.datagrams).filter (·.query.search == fSec.publicKey)
  let hPingTcpPub := match qs2[0]? with
    | some q =>
      deliverOld hPing2.clearOut q (.absent (mkTag 10))
        #[⟨v4 127 0 0 1, (mkNode 64).info.key⟩, ⟨v4 10 0 0 1, (mkNode 65).info.key⟩]
        (source := none)
    | none => hPing2
  let pingTcpPubFiltered := hPingTcpPub.ov.datagrams.isEmpty
  let lanNode0 : FakeNode :=
    let sec := mkSecret .node 170
    ⟨sec, ⟨v4 127 0 0 1 33445, sec.publicKey⟩⟩
  let hLan := (bootstrapUdp #[lanNode0] 27 (beyondLan := false)).clearOut
  let hLan := (hLan.call_ (.watch fSec.publicKey)).stepNext
  let qsLan := (udpAnnounces #[lanNode0] hLan.ov.datagrams).filter (·.query.search == fSec.publicKey)
  let hLanTcp := match qsLan[0]? with
    | some q =>
      deliverOld hLan.clearOut q (.absent (mkTag 11))
        #[⟨v4 0 0 0 0, (mkNode 66).info.key⟩, ⟨v4 127 0 0 1 33446, (mkNode 67).info.key⟩]
        (source := none)
    | none => hLan
  let pingTcpLanAccepts := hLanTcp.ov.datagrams.size == 1
  [ holds "applyNodeId rejects self nodePub without advancing lastNoReplay" selfNodeRejected
  , holds "applyNodeId filters non-routable .udp close nodes when beyondLan" onlyGoodAsked
  , equal "handleDhtRequest and handleDeliveryBytes ignore self idPub" hSelfChecked (true, true)
  , holds "pingNodes ignores unspecified/broadcast/link-local/port-0 candidates" pingFiltered
  , holds "pingNodes over TCP relay rejects LAN from public responder and allows LAN from LAN responder"
      (pingTcpPubFiltered && pingTcpLanAccepts) ]

/-- Open a packet for a relay. Get the next two nodes and the destination. -/
private def routeOf (nodes : Array FakeNode) (nonce : Nonce ByteArray) (hopBytes : ByteArray) :
    Option (List (PublicKey ByteArray .node)) := do
  let open' (hop : Hop ByteArray) : Option (FakeNode × Hop ByteArray) := do
    let inner ← Wire.decode (α := Inner ByteArray) hop.next
    let node ← findByAddr nodes hop.to
    return (node, ← inner.payload.open (← node.secret.shared inner.key) nonce)
  let (b, hop) ← open' (← Wire.decode (α := Hop ByteArray) hopBytes)
  let (c, hop) ← open' hop
  return [b.info.key, c.info.key, (← findByAddr nodes hop.to).info.key]

/-- Without UDP, we know some relays with their nodes, and six others that may be gone. -/
private def testLookForCircuit : List Check :=
  let others := (Array.range 6).map fun i => mkNode (10 + i)
  let isUnknown (key : PublicKey ByteArray .node) : Bool := others.any (·.info.key == key)
  let nodesWith (relays : Nat) : Array FakeNode := (Array.range relays).map (mkNode ·) ++ others
  let startWith (relays : Nat) : Harness :=
    let nodes := nodesWith relays
    let ov : FakeOverlay := { onionRelaysReply := (nodes.extract 0 relays).map (·.info) }
    nodes.foldl (fun h n => h.hear (.bootstrap n.info)) (mkHarness {} ov {} 31)
  let routes (relays : Nat) (h : Harness) :
      List (PublicKey ByteArray .node × List (PublicKey ByteArray .node)) :=
    h.ov.onionSends.toList.filterMap fun (relay, nonce, hop) =>
      (routeOf (nodesWith relays) nonce hop).map (relay, ·)
  let unknown (relays : Nat) : List (Bool × Nat) :=
    (routes relays (startWith relays).stepNext).map fun (_, route) =>
      (route.getLast?.any isUnknown, (route.eraseDups.filter isUnknown).length)
  let nodes := nodesWith 2
  let asked := (startWith 2).stepNext
  let first := routes 2 asked
  -- Nobody answers.
  let sentUntil (h : Harness) (seconds : Nat) : Harness :=
    h.stepUntil (Time.ofSeconds (1000 + seconds)) 1000
  let early := (sentUntil (startWith 2) 11).ov.onionSends.size
  let later := sentUntil (startWith 2) 500
  let late := (sentUntil later 560).ov.onionSends.size - later.ov.onionSends.size
  -- Only answer the third request.
  let answered := match asked.ov.onionSends[2]? with
    | none => asked
    | some (_, nonce, hop) =>
      match (unwrapTcp nodes nonce hop).bind fun (dest, q) => openAnnounceQuery nodes dest q with
      | none => asked
      | some oa => deliverOld asked.clearOut oa (.absent (mkTag 1)) (source := none)
  let more := (routes 2 (sentUntil answered 8)).filterMap (·.2.getLast?)
  let silent := sentUntil answered 60
  let circuitKeys (h : Harness) := h.state.core.circuitNodes.items.toList.map (·.key)
  [ equal "each request asks an unknown node, and needs as few of them as possible"
      ([1, 2, 4].map unknown) ([2, 1, 1].map fun count => List.replicate 6 (true, count))
  , equal "we try another one each time" (first.filterMap (·.2.getLast?)).eraseDups.length 6
  , equal "while nobody answers, we ask less and less often" (early, late) (54, 24)
  , equal "we use the circuit that works, and only nodes that work"
      ((routes 2 answered).head?, (circuitKeys answered).length,
        answered.state.core.search.isFound)
      (first[2]?, 2, true)
  , holds "we don't ask our relays later" (!more.isEmpty && more.all isUnknown)
  , equal "if nobody answers any more, all nodes have to answer again"
      (circuitKeys silent, silent.state.core.search.isFound, silent.state.core.oldNodes.size)
      ([], false, 2)
  , holds s!"look for circuit fire law: {silent.fireNote}" (silent.fireOk && later.fireOk) ]

/-- Nodes behind a router only answer nodes that they know. Our nodes tell us about 20 of them that
are close to our key. After some time, two of our nodes are gone. Get the number of outages that we
see in 20 minutes. -/
private def outagesWithSilentNodes (seed : Nat) : Nat × String :=
  let nodes := (Array.range 14).map (mkNode ·)
  let start := bootstrapUdp nodes seed
  let base := start.state.core.idPub
  let silent := ((Array.range 400).map fun i => mkNode (300 + i)).qsort fun x y =>
    base.compareDistance x.info.key y.info.key == .lt
  let (h, outages) := (List.range 1200).foldl (init := (start, 0)) fun (h, outages) k =>
    let wasFound := h.state.core.search.isFound
    let h := h.clearOut.stepUntil (h.now + Duration.seconds 1) 1000
    let outages := if wasFound && !h.state.core.search.isFound then outages + 1 else outages
    let alive := nodes.extract 0 (if k < 300 then 14 else 12)
    let h := (udpAnnounces alive h.ov.datagrams).zipIdx.foldl (init := h) fun h (oa, i) =>
      let first := (k + i) % 5 * 4
      deliverOld h oa (.announced (mkTag 0x42)) ((silent.extract first (first + 4)).map (·.info))
    (h, outages)
  (outages, h.fireNote)

private def testSilentNeighbours : List Check :=
  [ equal "silent nodes don't look like an outage"
      ((List.range 4).map fun k => outagesWithSilentNodes (33 + k)) (List.replicate 4 (0, "")) ]

/-- At the start, we only know one node, so all circuits start there. We replace two of our first
hops once we know more nodes. -/
private def testSecondRequest : List Check :=
  let nodes := (Array.range 8).map (mkNode ·)
  let all := nodes.map (·.info)
  let ov : FakeOverlay :=
    { reach := { connected := true, beyondLan := true }, randomNodes := all.extract 0 1 }
  let h := (all.foldl (fun h n => h.hear (.bootstrap n)) (mkHarness {} ov {} 32)).stepNext
  let first := udpAnnounces nodes h.ov.datagrams
  let h := { h with ov := { h.ov with randomNodes := all } }.clearOut.hear (.randomNodes 8)
  let h := first.foldl (init := h) fun h oa => deliverOld h oa (.absent (mkTag 1))
  let second := h.ov.datagrams.filter fun (to, data) =>
    (udpAnnounces nodes #[(to, data)]).any (·.query.cookie == mkTag 1)
  [ holds "we ask several nodes at the start" (first.size ≥ 4)
  , equal "a node only stores us if our second request comes the same way"
      (second.map (·.1)) (Array.replicate first.size (pubAddr 0)) ]

/-- With new first hops for every circuit, we would get a bad one sooner or later. -/
private def testFirstHops : List Check :=
  let cfg : Config := {}
  let nodes := (Array.range 12).map fun i => (mkNode i).info
  -- Use circuits for this contact at these times. Get their first hops.
  let use (circuits : Circuits) (contact : Nat) (times : List Nat) (isData := false) :
      Circuits × List (PublicKey ByteArray .node) :=
    let (circuits, hops) := times.zipIdx.foldl (init := (circuits, []))
      fun (circuits, hops) (t, i) =>
        let ((kept, table), circuit) := runSelect cfg circuits (near nodes) none
          (Time.ofSeconds t) (t + i) (use := .lookup contact)
        let request (c : Circuit ByteArray Sec) (hop : KeptHop ByteArray) :=
          if isData then hop else hop.expectAnswer cfg (Time.ofSeconds t) c.number
        let kept := circuit.elim kept fun c => kept.modify contact (request c)
        ((kept, table), hops ++ circuit.toList.map (·.firstKey))
    (circuits, hops.eraseDups)
  let empty : Circuits := (.empty, .empty)
  -- Circuits only last for 20 minutes.
  let hours := (List.range 40).map (1000 + 700 * ·)
  let answered := (List.range 3).map fun contact =>
    (hours.foldl (init := (empty, [])) fun ((hops, table), seen) t =>
      let ((hops, table), circuit) := runSelect cfg (hops, table) (near nodes) none
        (Time.ofSeconds t) t (use := .lookup contact)
      match circuit with
      | none => ((hops, table), seen)
      | some c =>
        let (hops, table, _) := markCircuitWorked cfg (Time.ofSeconds t) hops table {} {} c.number
        ((hops, table), seen ++ [c.firstKey])).2.eraseDups.length
  let all := (List.range 3).foldl (init := empty) fun circuits contact =>
    (use circuits contact [1000]).1
  let differ := (all.1.toList.map (·.2.node.key)).eraseDups.length
  -- Nobody answers.
  let often := (List.range 12).map (1000 + · % 2)
  let (silent, old) := use empty 0 often
  let (told, _) := use empty 0 often (isData := true)
  let numbers := silent.2.size
  let after (circuits : Circuits) (t : Nat) := (use circuits 0 [t]).2
  let worked := silent.2.toList.head?.map fun (_, c) =>
    let (hops, table, _) :=
      markCircuitWorked cfg (Time.ofSeconds 1002) silent.1 silent.2 {} {} c.number
    after (hops, table) 1006
  -- Only one of the circuits doesn't work.
  let oneSilent := silent.1.modify 0 fun hop =>
    let first := hop.unanswered[0]?.map (·.2)
    { hop with unanswered := hop.unanswered.filter fun (_, n) => some n == first }
  [ equal "we keep the first hop of a contact when circuits expire" answered [1, 1, 1]
  , equal "contacts can have different first hops" differ 3
  , equal "we tried two circuits" numbers 2
  , equal "a first hop has time to answer" (after silent 1003) old
  , holds "we replace a first hop that doesn't answer" (after silent 1006 != old)
  , equal "but not if we only sent data" (after told 1006) (use empty 0 [1000]).2
  , equal "but not if one circuit works" worked (some old)
  , equal "or if only one circuit doesn't work" (after (oneSilent, silent.2) 1006) old ]

/-- Let the time pass and answer our announcements with this status. Get the requests for
contacts. -/
private def answerSelf (nodes : Array FakeNode) (contacts : Array (PublicKey ByteArray .identity))
    (status : AnnounceStatus ByteArray) (h : Harness) (seconds : Nat) :
    Harness × Array (Time × OpenedAnnounce) :=
  (List.range (seconds / 5)).foldl (init := (h, #[])) fun (h, sought) _ =>
    let h := h.clearOut.stepUntil (h.now + Duration.seconds 5) 1000
    let sent := udpAnnounces nodes h.ov.datagrams
    let ours := sent.filter fun oa => !contacts.contains oa.query.search
    let sought := sought ++ (sent.filter fun oa => contacts.contains oa.query.search).map (h.now, ·)
    let answers := sent.filter fun oa => contacts.contains oa.query.search
    let h := answers.foldl (init := h) fun h oa => deliverOld h oa (.absent (mkTag 1))
    (ours.foldl (init := h) fun h oa => deliverOld h oa status, sought)

/-- The nodes near our key can't make us search for everybody at once. Somebody who watches the keys
of others would see who our contacts are. -/
private def testSearchPrivacy : List Check :=
  let nodes := (Array.range 12).map (mkNode ·)
  let contacts := (Array.range 3).map fun i => (mkSecret .identity (300 + i)).publicKey
  let start := contacts.foldl (fun h key => h.call_ (.watch key)) (bootstrapUdp nodes 8)
  let run := answerSelf nodes contacts
  let (h, _) := run (.announced (mkTag 0x42)) start 1800
  let (h, quiet) := run (.announced (mkTag 0x42)) h 1200
  let (lied, _) := run (.absent (mkTag 0x43)) h 120
  let (after, loud) := run (.announced (mkTag 0x44)) lied 600
  let (isAnnounced, _) := lied.call .isAnnounced
  let keys := (quiet.map (·.2.sender)).toList
  -- After we were offline, we search for everybody.
  let offline := (after.hear (.dhtReach {})).stepUntil (after.now + Duration.seconds 100) 1000
  let (_, back) := run (.announced (mkTag 0x45))
    (offline.hear (.dhtReach { connected := true, beyondLan := true })) 60
  [ holds s!"24 requests an hour for each contact (got {quiet.size} in 20 minutes)"
      (20 ≤ quiet.size && quiet.size ≤ 30)
  , equal "each with a new key" keys.eraseDups.length keys.length
  , holds s!"we don't search more because nodes forget us (got {loud.size} in 10 minutes)"
      (loud.size ≤ 20)
  , equal "we noticed that they forgot us" isAnnounced false
  , holds s!"we search more after we were offline (got {back.size} in a minute)" (back.size ≥ 60)
  , equal "nobody can recognise us by our first hops after we were offline"
      ([after, offline].map fun h => (h.state.core.firstHops.size, h.state.core.wasAnnounced))
      [(3, true), (0, false)]
  , equal "with many contacts, we ask less often for each"
      ([1, 100, 200, 5000].map longestContactInterval)
      ([600, 600, 1200, 3600].map Duration.seconds)
  , holds s!"search privacy fire law: {after.fireNote}" after.fireOk ]

/-- We have searched for one contact for an hour, so we don't send much. Then our first hop for it
moves to a new address. Get the seconds until we use another one, and until a node answers a
search. -/
private def secondsUntilNewHop (seed : Nat) : Option Nat × Option Nat :=
  let nodes := (Array.range 12).map (mkNode ·)
  let contact := (mkSecret .identity 90).publicKey
  let h := answerUntil nodes ((bootstrapUdp nodes seed).call_ (.watch contact))
    (Time.ofSeconds 4600) 20000
  let firstHop (h : Harness) : Option (NodeInfo ByteArray) := do
    let hop := (← h.state.core.contacts.get? contact).lookup.hop
    return (← h.state.core.firstHops.get? hop).node
  match firstHop h with
  | none => (none, none)
  | some old =>
    let moved := nodes.map fun n =>
      if n.info.key == old.key then { n with info := { n.info with addr := v4 99 1 1 1 } } else n
    let start := h.now
    let h := { h with ov := { h.ov with randomNodes := moved.map (·.info) } }
    let answered (h : Harness) : Bool :=
      (h.state.core.contacts.get? contact).any (·.lookup.nodes.any fun n =>
        n.pings == 0 && n.lastPinged.any (start < ·))
    let (_, noticed, found) := (List.range 600).foldl (init := (h, none, none))
      fun (h, noticed, found) _ =>
        if noticed.isSome && found.isSome then (h, noticed, found)
        else
          let h := answerUntil moved h (h.now + Duration.seconds 1) 100
          let seconds := (h.now.since start).toSeconds
          let isNew := firstHop h != some old
          (h, noticed <|> (if isNew then some seconds else none),
            found <|> (if isNew && answered h then some seconds else none))
    (noticed, found)

private def testMovedFirstHop : List Check :=
  -- The last two are the slowest of the first 20 seeds.
  let times := [2, 4, 7].map secondsUntilNewHop
  let within (limit : Nat) (t : Option Nat) : Bool := t.any (· ≤ limit)
  [ holds s!"we notice that our first hop has moved, and then search again (got {times})"
      (times.all fun (noticed, found) => within 300 noticed && within 360 found) ]

/-- We start with one node, so all our circuits start there. Then we find more nodes. The first one is
close to a contact. -/
private def testOneNodeAtStart : List Check :=
  let nodes := (Array.range 8).map (mkNode ·)
  let contact := (mkSecret .identity 90).publicKey
  let search (seed : Nat) : Nat × Nat :=
    let first := nodes.extract 0 1
    let h := (bootstrapUdp first seed).call_ (.watch contact)
    let h := answerUntil first h (h.now + Duration.seconds 30) 100
    let firstHops := (List.range firstHopCount).foldl (init := .empty) fun (hops : FirstHops ByteArray) i =>
      (hops.insert i { node := (mkNode 0).info, isRelay := false }).1
    let h := { h with
      state.core.firstHops := firstHops, ov := { h.ov with randomNodes := nodes.map (·.info) } }
    let h := answerUntil nodes h (h.now + Duration.seconds 60) 2000
    let asked := (h.state.core.contacts.get? contact).elim 0 fun c =>
      (c.lookup.nodes.filter fun n => n.lastPinged.any (h.now < · + Duration.seconds 30)).size
    ((h.state.core.firstHops.toList.map (·.2.node.key)).eraseDups.length, asked)
  let runs := (List.range 6).map search
  [ equal "our first hops are different nodes once we know enough" (runs.map (·.1))
      (List.replicate 6 3)
  , holds s!"we still ask the nodes near the contact (got {runs.map (·.2)})"
      (runs.all (4 ≤ ·.2)) ]

def main : IO UInt32 :=
  Test.run <|
    testWireAndBounds
      ++ testWantsAndLayerWoke
      ++ testNoIdlePolling
      ++ testAnnounceAndOffline
      ++ testForgedTransactionId
      ++ testDataReadyAndSendData
      ++ testDataReadyExpiry
      ++ testBootstrapUdpOffAndLanFilter
      ++ testSearchGroupAndIsolation
      ++ testNoReplayCloseNodesAndOnline
      ++ testNodeIdPackets
      ++ testSaveFallback
      ++ testAnsweringNodes
      ++ testManyContacts
      ++ testSmallNetworkAndFireLaw
      ++ testClearNodeIdAndUnwatch
      ++ testContactReturns
      ++ testCountsAndSizes
      ++ testCircuitSelection
      ++ testLookForCircuit
      ++ testSecondRequest
      ++ testSilentNeighbours
      ++ testFirstHops
      ++ testOneNodeAtStart
      ++ testMovedFirstHop
      ++ testSearchPrivacy
      ++ testInvalidGroupAnnounceFilter
      ++ testSecurityHardening
