import Std.Data.TreeMap
import Std.Data.TreeSet
import Test.Check
import Test.FakeCrypto
import Tox.Conference.Layer

/-!
Unit and multi-peer simulation tests for the `Conference` layer.
-/

namespace Test.ConferenceTest

open Tox Tox.Crypto Tox.Framework Tox.Conference
open scoped Test.FakeCrypto

local instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

abbrev ConferenceState := Conference.State ByteArray
abbrev ConferenceEvent := Conference.Event ByteArray
abbrev ConferenceBelow := Conference.Below ByteArray
abbrev IdKey := PublicKey ByteArray .identity
abbrev NodeId := PublicKey ByteArray .node

#guard_msgs (drop info) in
#check_failure (inferInstance : HasOp ConferenceBelow (Messaging.ClientOp ByteArray))

private def conferenceLayer :
    Layer ByteArray FakeCrypto.Secret (Conference.interface ByteArray) ConferenceBelow
      ConferenceState (Conference.Saved ByteArray) :=
  Conference.layer ByteArray FakeCrypto.Secret

private def mkBytes32 (tag : Nat) (salt : UInt8 := 0) : Bytes 32 :=
  let arr := Array.ofFn fun (i : Fin 32) =>
    if i.val == 0 then (tag >>> 8).toUInt8
    else if i.val == 1 then tag.toUInt8
    else if i.val == 2 then salt
    else (tag + i.val).toUInt8
  ⟨⟨arr⟩, by simp [ByteArray.size, arr]⟩

private def mkIdKey (tag : Nat) : IdKey :=
  ⟨Fixed.ofConcrete (mkBytes32 tag 1)⟩

private def mkNodeId (tag : Nat) : NodeId :=
  ⟨Fixed.ofConcrete (mkBytes32 tag 2)⟩

private def mkConferenceId (type : ConferenceType) (tag : Nat) : Conference.Id :=
  ⟨type, mkBytes32 0 tag.toUInt8⟩

private def utf8 (s : String) : ByteArray := s.toUTF8

private def mkCtx (nowSec : Nat) (unixSec : Nat := 1_700_000_000) (seed : Nat := 1) :
    StepCtx ByteArray FakeCrypto.Secret where
  clock := { now := .ofSeconds nowSec, unix := .ofSeconds unixSec }
  entropy := FakeCrypto.entropyOfNat seed
  keys := KeyRing.empty

private def defaultEpoch : Session.Epoch := ⟨1⟩

private def mkSession (node : NodeId) (epoch : Session.Epoch := defaultEpoch) :
    Session.SessionInfo ByteArray :=
  { epoch, handshake := .classic, node, lastRoute := .udp }

/-! ### Single-node fake lower layer -/

inductive Sent where
  | peerReliable (to : IdKey) (kind : UInt8) (payload : ByteArray)
  | peerUnreliable (to : IdKey) (kind : UInt8) (payload : ByteArray)
  | contactPacket (to : IdKey) (kind : Messaging.ContactPacketType) (payload : ByteArray)
  | use (key : IdKey) (node : Option NodeId)
  | release (key : IdKey)
  deriving DecidableEq

structure FakeLower where
  selfId : IdKey
  selfNode : NodeId
  /-- Known contacts mapped to whether they are currently online. -/
  contacts : Std.TreeMap IdKey Bool := {}
  /-- Established sessions and their DHT node IDs. -/
  sessions : Std.TreeMap IdKey (Session.SessionInfo ByteArray) := {}
  /-- Extra node IDs known by `Session.Op.nodeId` (when absent from `sessions`). -/
  nodeKeys : Std.TreeMap IdKey NodeId := {}
  /-- Keys for which `Session.Op.nodeId` must return `none`. -/
  hideNodeId : Std.TreeSet IdKey := {}
  /-- Active `Session.Op.use .conference` reference counts. -/
  conferenceRefs : Std.TreeMap IdKey Nat := {}
  /-- When true, `Session.Op.send` refuses with `.windowFull`. -/
  refuseSend : Bool := false
  /-- Peers for which `Session.Op.send` and `sendUnreliable` refuse with `.windowFull`. -/
  refusePeers : Std.TreeSet IdKey := {}
  /-- Optional remaining `Session.Op.send` slots before returning `.windowFull`. -/
  sendBudget : Option Nat := none
  /-- When true, `Session.Op.send` refuses `dataRejoin` with `.notEstablished`. -/
  refuseRejoin : Bool := false
  nextSeq : UInt32 := 1
  log : Array Sent := #[]

private def runFakeLower {γ : Type} (op : ConferenceBelow.Op γ) (w : FakeLower)
    (ctx : StepCtx ByteArray FakeCrypto.Secret) :
    γ × FakeLower × StepCtx ByteArray FakeCrypto.Secret :=
  match op with
  | .inl (.use _ key node) =>
    let refs := w.conferenceRefs[key]?.getD 0 + 1
    let sess := w.sessions[key]?
    let w := { w with
      conferenceRefs := w.conferenceRefs.insert key refs
      log := w.log.push (.use key node) }
    (⟨sess, true⟩, w, ctx)
  | .inl (.release _ key) =>
    let cur := w.conferenceRefs[key]?.getD 0
    let next := cur - 1
    let conferenceRefs := if next == 0 then w.conferenceRefs.erase key else w.conferenceRefs.insert key next
    let isContact := w.contacts.contains key
    let closed := next == 0 && !isContact
    let sessions := if closed then w.sessions.erase key else w.sessions
    let w := { w with conferenceRefs, sessions, log := w.log.push (.release key) }
    (closed, w, ctx)
  | .inl (.send key _ kind payload) =>
    if w.refuseSend || w.refusePeers.contains key || w.sendBudget == some 0 then
      (.error .windowFull, w, ctx)
    else if w.refuseRejoin && kind == dataRejoin then (.error .notEstablished, w, ctx)
    else if !w.sessions.contains key then (.error .notEstablished, w, ctx)
    else
      let seq := w.nextSeq
      let sendBudget := w.sendBudget.map (· - 1)
      let w := { w with
        nextSeq := seq + 1
        sendBudget
        log := w.log.push (.peerReliable key kind payload) }
      (.ok seq, w, ctx)
  | .inl (.sendUnreliable key kind payload) =>
    if w.refuseSend || w.refusePeers.contains key then (.error .windowFull, w, ctx)
    else if !w.sessions.contains key then (.error .notEstablished, w, ctx)
    else
      let w := { w with log := w.log.push (.peerUnreliable key kind payload) }
      (.ok (), w, ctx)
  | .inl (.window _) => (if w.refuseSend then 0 else 64, w, ctx)
  | .inl (.nodeId key) =>
    if w.hideNodeId.contains key then (none, w, ctx)
    else
      let k := (w.sessions[key]?.map (·.node)).orElse fun _ => w.nodeKeys[key]?
      (k, w, ctx)
  | .inl (.addr _) => (none, w, ctx)
  | .inl .selfKeys => ((w.selfId, w.selfNode), w, ctx)
  | .inl .selfConnection => (some .udp, w, ctx)
  | .inl (.sendData ..) => (.error .notReady, w, ctx)
  | .inr .selfId => (w.selfId, w, ctx)
  | .inr .onlineContacts =>
    let xs := w.contacts.foldl (init := #[]) fun acc k up => if up then acc.push k else acc
    (xs, w, ctx)
  | .inr (.isContactOnline key) =>
    (w.contacts[key]?.getD false, w, ctx)
  | .inr (.sendContactPacket key kind data) =>
    match w.contacts[key]? with
    | none => (.error .unknownContact, w, ctx)
    | some false => (.error .offline, w, ctx)
    | some true =>
      if w.refuseSend then (.error .full, w, ctx)
      else
        let w := { w with log := w.log.push (.contactPacket key kind data) }
        (.ok (), w, ctx)
  | .inr (.contactAddr _) => (none, w, ctx)

private def addOnlineContact (w : FakeLower) (key : IdKey) (node : NodeId) : FakeLower :=
  { w with
    contacts := w.contacts.insert key true
    sessions := w.sessions.insert key (mkSession node) }

private def addOfflineContact (w : FakeLower) (key : IdKey) : FakeLower :=
  { w with contacts := w.contacts.insert key false }

private def addOnlinePeer (w : FakeLower) (key : IdKey) (node : NodeId) : FakeLower :=
  { w with sessions := w.sessions.insert key (mkSession node) }

private def sizesOk (s : ConferenceState) : Bool :=
  s.chats.indexValid && (conferenceLayer.sizes s).all fun sz => sz.limit.all (sz.count ≤ ·)

private def decodeMessages (log : Array Sent) : Array (IdKey × UInt16 × Message ByteArray) :=
  log.filterMap fun
    | .peerReliable to kind payload =>
      if kind != dataMessage then none
      else do
        let frame ← Wire.decode (α := ChatFrame ByteArray) payload
        let msg ← Wire.decode (α := Message ByteArray) frame.body
        some (to, frame.chat, msg)
    | _ => none

private def doInit (selfId : IdKey) (selfNode : NodeId) (name : String)
    (w : FakeLower) (ctx : StepCtx ByteArray FakeCrypto.Secret)
    (saved : Conference.Saved ByteArray := {}) :
    ConferenceState × FakeLower × StepCtx ByteArray FakeCrypto.Secret :=
  let (s, _, w', ctx', _) :=
    Handler.run runFakeLower (Conference.init selfId selfNode (utf8 name) saved) () w ctx
  (s, w', ctx')

private def doCall (op : Conference.ClientOp ByteArray α) (s : ConferenceState) (w : FakeLower)
    (ctx : StepCtx ByteArray FakeCrypto.Secret) :
    α × ConferenceState × FakeLower × StepCtx ByteArray FakeCrypto.Secret :=
  let (a, s', w', ctx', _) := Handler.run runFakeLower (conferenceLayer.call (.inl op)) s w ctx
  (a, s', w', ctx')

private def doInternal (op : Conference.InternalOp ByteArray α) (s : ConferenceState) (w : FakeLower)
    (ctx : StepCtx ByteArray FakeCrypto.Secret) :
    α × ConferenceState × FakeLower × StepCtx ByteArray FakeCrypto.Secret :=
  let (a, s', w', ctx', _) := Handler.run runFakeLower (conferenceLayer.call (.inr op)) s w ctx
  (a, s', w', ctx')

private def doHandleEvent (ev : ConferenceBelow.Event) (s : ConferenceState) (w : FakeLower)
    (ctx : StepCtx ByteArray FakeCrypto.Secret) :
    ConferenceState × FakeLower × StepCtx ByteArray FakeCrypto.Secret × Array ConferenceEvent :=
  let (_, s', w', ctx', evs) := Handler.run runFakeLower (conferenceLayer.handleEvent ev) s w ctx
  (s', w', ctx', evs)

private def doHandleTimer (s : ConferenceState) (w : FakeLower)
    (ctx : StepCtx ByteArray FakeCrypto.Secret) :
    Array String × ConferenceState × FakeLower × StepCtx ByteArray FakeCrypto.Secret ×
      Array ConferenceEvent :=
  let ((), s, w, ctx, evs) :=
    Handler.run runFakeLower conferenceLayer.handleTimer s w { ctx with logs := #[] }
  (errors ctx, s, w, ctx, evs)

private def doStop (s : ConferenceState) (w : FakeLower)
    (ctx : StepCtx ByteArray FakeCrypto.Secret) :
    ConferenceState × FakeLower × StepCtx ByteArray FakeCrypto.Secret :=
  let (_, s', w', ctx', _) := Handler.run runFakeLower conferenceLayer.stop s w ctx
  (s', w', ctx')

private def atTime (ctx : StepCtx ByteArray FakeCrypto.Secret) (nowSec : Nat)
    (unixSec : Nat := 1_700_000_000 + nowSec) : StepCtx ByteArray FakeCrypto.Secret :=
  { ctx with clock := { now := .ofSeconds nowSec, unix := .ofSeconds unixSec } }

/-! ### Multi-peer simulated network -/

inductive WireMsg where
  | contact (src dst : IdKey) (kind : Messaging.ContactPacketType) (data : ByteArray)
  | reliable (src dst : IdKey) (kind : UInt8) (data : ByteArray)
  | unreliable (src dst : IdKey) (kind : UInt8) (data : ByteArray)
  | peerUp (dst : IdKey) (peer : IdKey) (node : NodeId)

structure SimNode where
  id : IdKey
  node : NodeId
  state : ConferenceState
  lower : FakeLower
  ctx : StepCtx ByteArray FakeCrypto.Secret
  events : Array ConferenceEvent := #[]

structure Sim where
  nodes : Array SimNode
  queue : Array WireMsg := #[]
  /-- Count of `0x63` packets sent directly from `src` to `dst` (for echo checks). -/
  reliableLog : Array (IdKey × IdKey × UInt8 × ByteArray) := #[]
  /-- Unreliable packets sent directly from `src` to `dst`. -/
  unreliableLog : Array (IdKey × IdKey × UInt8 × ByteArray) := #[]

private def Sim.findIdx? (sim : Sim) (key : IdKey) : Option Nat :=
  sim.nodes.findIdx? (·.id == key)

private def Sim.drainLog (sim : Sim) (idx : Nat) : Sim :=
  match sim.nodes[idx]? with
  | none => sim
  | some n =>
    let entries := n.lower.log
    let n := { n with lower := { n.lower with log := #[] } }
    let sim := { sim with nodes := sim.nodes.setIfInBounds idx n }
    entries.foldl (init := sim) fun sim entry =>
      match entry with
      | .contactPacket to kind data =>
        { sim with queue := sim.queue.push (.contact n.id to kind data) }
      | .peerReliable to kind data =>
        { sim with
          queue := sim.queue.push (.reliable n.id to kind data)
          reliableLog := sim.reliableLog.push (n.id, to, kind, data) }
      | .peerUnreliable to kind data =>
        { sim with
          queue := sim.queue.push (.unreliable n.id to kind data)
          unreliableLog := sim.unreliableLog.push (n.id, to, kind, data) }
      | .use key _ =>
        -- Bring up a mutual session once both nodes hold a reference to each other.
        match sim.findIdx? key, sim.nodes[idx]? with
        | some j, some a =>
          match sim.nodes[j]? with
          | none => sim
          | some b =>
            let aWants := a.lower.conferenceRefs.contains b.id || a.lower.contacts.contains b.id
            let bWants := b.lower.conferenceRefs.contains a.id || b.lower.contacts.contains a.id
            if aWants && bWants && (!a.lower.sessions.contains b.id || !b.lower.sessions.contains a.id) then
              let a' := { a with lower := addOnlinePeer a.lower b.id b.node }
              let b' := { b with lower := addOnlinePeer b.lower a.id a.node }
              let nodes := (sim.nodes.setIfInBounds idx a').setIfInBounds j b'
              let q := (sim.queue.push (.peerUp a.id b.id b.node)).push (.peerUp b.id a.id a.node)
              { sim with nodes, queue := q }
            else sim
        | _, _ => sim
      | .release _ => sim

private def Sim.call (sim : Sim) (idx : Nat) (op : Conference.ClientOp ByteArray α) :
    Option α × Sim :=
  match sim.nodes[idx]? with
  | none => (none, sim)
  | some n =>
    let (a, st, lw, ctx) := doCall op n.state n.lower n.ctx
    let sim := { sim with nodes := sim.nodes.setIfInBounds idx { n with state := st, lower := lw, ctx } }
    (some a, sim.drainLog idx)

private def Sim.pump (sim : Sim) (fuel : Nat := 200) : Sim :=
  go fuel sim
where
  go : Nat → Sim → Sim
    | 0, sim => sim
    | k + 1, sim =>
      match sim.queue[0]? with
      | none => sim
      | some msg =>
        let sim := { sim with queue := sim.queue.extract 1 sim.queue.size }
        let (dst, ev) : IdKey × ConferenceBelow.Event := match msg with
          | .contact src dst kind data => (dst, .inr (.internal (.contactPacket src kind data)))
          | .reliable src dst kind data => (dst, .inl (.reliable src defaultEpoch kind data))
          | .unreliable src dst kind data => (dst, .inl (.unreliable src defaultEpoch kind data))
          | .peerUp dst peer node => (dst, .inl (.up peer (mkSession node)))
        match sim.findIdx? dst with
        | none => go k sim
        | some j =>
          match sim.nodes[j]? with
          | none => go k sim
          | some n =>
            let (st, lw, ctx, evs) := doHandleEvent ev n.state n.lower n.ctx
            let n' := { n with state := st, lower := lw, ctx, events := n.events ++ evs }
            let sim := { sim with nodes := sim.nodes.setIfInBounds j n' }
            go k (sim.drainLog j)

private def Sim.clearEvents (sim : Sim) : Sim :=
  { sim with
    nodes := sim.nodes.map fun n => { n with events := #[] }
    reliableLog := #[]
    unreliableLog := #[] }

private def Sim.eventsOf (sim : Sim) (idx : Nat) : Array ConferenceEvent :=
  (sim.nodes[idx]?.map (·.events)).getD #[]

private def Sim.lastInviteCookie (sim : Sim) (idx : Nat) : Option (IdKey × ByteArray) :=
  (sim.eventsOf idx).foldl (init := none) fun acc ev =>
    match ev with
    | .invite f _ c => some (f, c)
    | _ => acc

private def mkThreePeerSim (type : ConferenceType := .text) : Sim × Option Conference.Id :=
  let aId := mkIdKey 10; let aNode := mkNodeId 10
  let bId := mkIdKey 20; let bNode := mkNodeId 20
  let cId := mkIdKey 30; let cNode := mkNodeId 30
  let aL := addOnlineContact { selfId := aId, selfNode := aNode } bId bNode
  let bL := addOnlineContact (addOnlineContact { selfId := bId, selfNode := bNode } aId aNode) cId cNode
  let cL := addOnlineContact { selfId := cId, selfNode := cNode } bId bNode
  let (aS, aL, aC) := doInit aId aNode "alice" aL (mkCtx 10 1_700_000_010 1)
  let (bS, bL, bC) := doInit bId bNode "bob" bL (mkCtx 10 1_700_000_010 2)
  let (cS, cL, cC) := doInit cId cNode "carol" cL (mkCtx 10 1_700_000_010 3)
  let sim : Sim :=
    { nodes :=
      #[ ⟨aId, aNode, aS, aL, aC, #[]⟩
       , ⟨bId, bNode, bS, bL, bC, #[]⟩
       , ⟨cId, cNode, cS, cL, cC, #[]⟩ ] }
  let (res, sim) := sim.call 0 (.create type)
  let id? := match res with | some (.ok id) => some id | _ => none
  (sim, id?)

/-! ### Test suites -/

private def testWire : List Check :=
  let id := mkConferenceId .text 7
  let cookie : Cookie := ⟨42, id⟩
  let rawCookie : ByteArray := Wire.encode cookie
  let invNew : ByteArray := Wire.encode (Invite.new cookie)
  let invAcc : ByteArray := Wire.encode (Invite.accept 3 cookie)
  let invMem : ByteArray := Wire.encode (Invite.member 3 cookie 99)
  let badTypeCookie : ByteArray := ⟨rawCookie.data.setIfInBounds 2 5⟩
  let rejoinRaw := (rejoinCodec (β := ByteArray)).encode id
  let rejoinTrailing := rejoinRaw ++ utf8 "extra-bytes"
  let emptyTitle : ByteArray := ByteArray.empty.push directTitle
  let longTitle : ByteArray := (ByteArray.empty.push directTitle) ++ ⟨Array.replicate 129 65⟩
  let okTitle : ByteArray := Wire.encode (Direct.title (β := ByteArray) (utf8 "hi"))
  let e1 : PeerEntry ByteArray := ⟨1, mkIdKey 1, mkNodeId 1, utf8 "one"⟩
  let e2BadHeader : ByteArray :=
    (Codec.u16 (β := ByteArray)).encode 2 ++ (mkIdKey 2).bytes.data ++ (mkNodeId 2).bytes.data
      ++ (ByteArray.empty.push 129) ++ ⟨Array.replicate 129 66⟩
  let e3Trunc : ByteArray :=
    (Codec.u16 (β := ByteArray)).encode 3 ++ (mkIdKey 3).bytes.data ++ (mkNodeId 3).bytes.data
      ++ (ByteArray.empty.push 10) ++ utf8 "abc"
  let decodedBad := decodePeerEntries (Wire.encode e1 ++ e2BadHeader)
  let decodedTrunc := decodePeerEntries (Wire.encode e1 ++ e3Trunc)
  let manyEntries := (Array.range 20).map fun i =>
    PeerEntry.mk i.toUInt16 (mkIdKey (100 + i)) (mkNodeId (100 + i)) ⟨Array.replicate 100 67⟩
  let chunks := packPeerEntries manyEntries
  let emptyText : ByteArray :=
    (Codec.u16 (β := ByteArray)).encode 1 ++ (Codec.u32 (β := ByteArray)).encode 1
      ++ ByteArray.empty.push messageText
  let emptyUnreliable : ByteArray :=
    (Codec.u16 (β := ByteArray)).encode 1 ++ (Codec.u16 (β := ByteArray)).encode 0
  let msg : Message ByteArray := ⟨5, 12, .newPeer ⟨6, mkIdKey 6, mkNodeId 6⟩⟩
  let msgRaw : ByteArray := Wire.encode msg
  [ equal "cookie is 35 bytes and round-trips"
      (rawCookie.size, Wire.decode (α := Cookie) rawCookie) (35, some cookie)
  , equal "cookie rejects invalid type byte"
      (Wire.decode (α := Cookie) badTypeCookie) none
  , equal "invite sizes and round-trips"
      (invNew.size, invAcc.size, invMem.size,
       Wire.decode (α := Invite) invNew == some (.new cookie),
       Wire.decode (α := Invite) invAcc == some (.accept 3 cookie),
       Wire.decode (α := Invite) invMem == some (.member 3 cookie 99),
       (Wire.decode (α := Invite) (invNew.push 0)).isNone)
      (36, 38, 40, true, true, true, true)
  , equal "rejoin allows trailing bytes and rejects short"
      (rejoinRaw.size,
       (rejoinCodec (β := ByteArray)).decode rejoinRaw,
       (rejoinCodec (β := ByteArray)).decode rejoinTrailing,
       (rejoinCodec (β := ByteArray)).decode (rejoinRaw.extract 0 32))
      (33, some id, some id, none)
  , equal "directTitle rejects empty and oversized"
      ((Wire.decode (α := Direct ByteArray) emptyTitle).isNone,
       (Wire.decode (α := Direct ByteArray) longTitle).isNone,
       Wire.decode (α := Direct ByteArray) okTitle == some (.title (utf8 "hi")))
      (true, true, true)
  , equal "decodePeerEntries stops before oversized or truncated name"
      (decodedBad.size, decodedTrunc.size) (1, 1)
  , holds "packPeerEntries splits within maxPeerResponse"
      (chunks.size > 1 && chunks.all (fun c => 1 + c.size ≤ maxPeerResponse))
  , equal "message and unreliable validation"
      ((Wire.decode (α := Message ByteArray) emptyText).isNone,
       (Wire.decode (α := UnreliableBody ByteArray) emptyUnreliable).isNone,
       Wire.decode (α := Message ByteArray) msgRaw == some msg,
       (Wire.decode (α := Message ByteArray) (msgRaw.push 0)).isNone)
      (true, true, true, true) ]

private def testIdleAndSetName : List Check :=
  let aId := mkIdKey 1; let aNode := mkNodeId 1
  let bId := mkIdKey 2; let bNode := mkNodeId 2
  let w0 : FakeLower := { selfId := aId, selfNode := aNode }
  let (s0, w0, ctx) := doInit aId aNode "alice" w0 (mkCtx 10)
  let (created, s1, w1, ctx) := doCall (.create .text) s0 w0 ctx
  let id := match created with | .ok i => i | .error _ => mkConferenceId .text 0
  let (titleRes, s2, w2, ctx) := doCall (.setTitle id (utf8 "solo")) s1 w1 ctx
  let (_, s3, w3, ctx) := doInternal (.setName (utf8 "alice2")) s2 w2 ctx
  let (peers3, s3, w3, ctx) := doCall (.peers id) s3 w3 ctx
  let selfName3 := (peers3.find? (·.isSelf)).map (·.name)
  let needName3 := ((s3.find? id).bind s3.chats.get?).map (·.needSendName)
  -- Connect Bob via inviteAccept, then test refused setName + retry on room.
  let w4 := addOnlineContact { w3 with log := #[] } bId bNode
  let accPayload : ByteArray := Wire.encode (Invite.accept 7 ⟨id.prefix16, id⟩)
  let (s4, w4, ctx, _) := doHandleEvent (.inr (.internal (.contactPacket bId .conferenceInvite accPayload))) s3 w4 ctx
  let needName4 := ((s4.find? id).bind s4.chats.get?).map (·.needSendName)
  let sentName2 := (decodeMessages w4.log).any fun (_, _, m) => m.body == .name (utf8 "alice2")
  let w5 := { w4 with refuseSend := true, log := #[] }
  let (_, s5, w5, ctx) := doInternal (.setName (utf8 "alice3")) s4 w5 ctx
  let (peers5, s5, w5, ctx) := doCall (.peers id) s5 w5 ctx
  let needName5 := ((s5.find? id).bind s5.chats.get?).map (·.needSendName)
  let selfName5 := (peers5.find? (·.isSelf)).map (·.name)
  let w6 := { w5 with refuseSend := false, log := #[] }
  let (s6, w6, ctx, _) := doHandleEvent (.inl (.window bId defaultEpoch)) s5 w6 ctx
  let needName6 := ((s6.find? id).bind s6.chats.get?).map (·.needSendName)
  let sentName3 := (decodeMessages w6.log).any fun (_, _, m) => m.body == .name (utf8 "alice3")
  -- Drop Bob's session. We look for Bob for a minute, and then sleep.
  let (s7, w7, _, _) := doHandleEvent (.inl (.down bId defaultEpoch)) s6 w6 ctx
  let (_, s8, _, _, _) := doHandleTimer s7 w7 (mkCtx 70)
  [ equal "no wake-up when empty or alone"
      (conferenceLayer.latest s0, conferenceLayer.earliest s0,
       conferenceLayer.latest s1, conferenceLayer.earliest s1,
       conferenceLayer.latest s2, conferenceLayer.latest s3)
      (none, none, none, none, none, none)
  , equal "setTitle and setName while alone update state"
      (titleRes, selfName3, needName3)
      (.ok (), some (utf8 "alice2"), some true)
  , equal "pending name flushes when session comes online"
      (sentName2, needName4) (true, some false)
  , equal "refused setName keeps needSendName and updates self"
      (selfName5, needName5) (some (utf8 "alice3"), some true)
  , equal "Session.Event.window retries and clears needSendName"
      (sentName3, needName6) (true, some false)
  , equal "one wake-up after last session disconnects"
      (conferenceLayer.latest s7, conferenceLayer.latest s8, conferenceLayer.earliest s8, sizesOk s8)
      (some (.ofSeconds 70), none, none, true) ]

private def testInviteGatingAndErrors : List Check :=
  let aId := mkIdKey 1; let aNode := mkNodeId 1
  let bId := mkIdKey 2; let bNode := mkNodeId 2
  let cId := mkIdKey 3; let cNode := mkNodeId 3
  let dId := mkIdKey 4
  let w := addOnlineContact { selfId := aId, selfNode := aNode } bId bNode
  let w := addOnlinePeer w cId cNode
  let w := addOfflineContact w dId
  let (s, w, ctx) := doInit aId aNode "alice" w (mkCtx 10)
  let (created, s, w, ctx) := doCall (.create .text) s w ctx
  let id := match created with | .ok i => i | .error _ => mkConferenceId .text 0
  let otherId := mkConferenceId .text 99
  let otherCookie : ByteArray := Wire.encode (Cookie.mk 5 otherId)
  -- Packet 96 on Session.Event.reliable must be ignored for all 3 sub-kinds.
  let (s, w, ctx, evNew) :=
    doHandleEvent (.inl (.reliable cId defaultEpoch dataInvite (Wire.encode (Invite.new ⟨5, otherId⟩)))) s w ctx
  let (s, w, ctx, evAcc) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataInvite (Wire.encode (Invite.accept 5 ⟨id.prefix16, id⟩)))) s w ctx
  let (s, w, ctx, evMem) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataInvite (Wire.encode (Invite.member 5 ⟨id.prefix16, id⟩ 12)))) s w ctx
  let (peersAfterRaw, s, w, ctx) := doCall (.peers id) s w ctx
  -- Invite routing: only via Messaging.
  let w := { w with log := #[] }
  let (invOk, s, w, ctx) := doCall (.invite id bId) s w ctx
  let (invStranger, s, w, ctx) := doCall (.invite id cId) s w ctx
  let (invOffline, s, w, ctx) := doCall (.invite id dId) s w ctx
  let (invUnknown, s, w, ctx) := doCall (.invite otherId bId) s w ctx
  let usedMessagingOnly :=
    w.log.any (fun | .contactPacket to .conferenceInvite _ => to == bId | _ => false) &&
    !w.log.any (fun | .peerReliable _ k _ => k == dataInvite | _ => false)
  -- Join errors and leave error.
  let (joinBad, s, w, ctx) := doCall (.join bId (utf8 "short")) s w ctx
  let (joinShort34, s, w, ctx) := doCall (.join bId (otherCookie.extract 0 34)) s w ctx
  let (joinLong36, s, w, ctx) := doCall (.join bId (otherCookie.push 0)) s w ctx
  let wrongTypeCookie : ByteArray := ⟨otherCookie.data.setIfInBounds 2 2⟩
  let (joinWrongType, s, w, ctx) := doCall (.join bId wrongTypeCookie) s w ctx
  let (joinDup, s, w, ctx) := doCall (.join bId (Wire.encode (Cookie.mk 0 id))) s w ctx
  let (joinOff, s, w, ctx) := doCall (.join dId otherCookie) s w ctx
  let (joinStranger, s, w, ctx) := doCall (.join cId otherCookie) s w ctx
  let (leaveUnknown, s, w, ctx) := doCall (.leave otherId true) s w ctx
  -- handleInvite requires Session.Op.nodeId (no dummy zero node ID).
  let wNoKey := { w with hideNodeId := w.hideNodeId.insert bId, log := #[] }
  let (sNoKey, wNoKey, _, evNoKey) :=
    doHandleEvent (.inr (.internal (.contactPacket bId .conferenceInvite (Wire.encode (Invite.accept 5 ⟨id.prefix16, id⟩))))) s wNoKey ctx
  let (peersNoKey, _, _, _) := doCall (.peers id) sNoKey wNoKey ctx
  [ equal "packet 96 on Session.Event.reliable is ignored"
      (evNew.isEmpty, evAcc.isEmpty, evMem.isEmpty, peersAfterRaw.size)
      (true, true, true, 1)
  , equal "invite checks friendship and routes only through Messaging"
      (invOk, invStranger, invOffline, invUnknown, usedMessagingOnly)
      (.ok (), .error .contactNotOnline, .error .contactNotOnline, .error .unknown, true)
  , equal "join and leave error codes"
      (joinBad, joinDup, joinOff, joinStranger, leaveUnknown)
      (.error .badCookie, .error .alreadyJoined, .error .contactNotOnline,
       .error .contactNotOnline, .error .unknown)
  , equal "join distinguishes wrongType from badCookie length"
      (joinShort34, joinLong36, joinWrongType)
      (.error .badCookie, .error .badCookie, .error .wrongType)
  , equal "inviteAccept without nodeId is rejected cleanly"
      (peersNoKey.size, evNoKey.isEmpty, wNoKey.log.isEmpty)
      (1, true, true) ]

private def testThreePeerFloodAndEcho : List Check :=
  let (sim, id?) := mkThreePeerSim .text
  let id := id?.getD (mkConferenceId .text 0)
  let aId := mkIdKey 10; let bId := mkIdKey 20; let cId := mkIdKey 30
  let (_, sim) := sim.call 0 (.setTitle id (utf8 "room"))
  let (_, sim) := sim.call 0 (.invite id bId)
  let sim := sim.pump
  let bobInvite := sim.lastInviteCookie 1
  let (bobJoin, sim) := match bobInvite with
    | some (f, cookie) => sim.call 1 (.join f cookie)
    | none => (none, sim)
  let sim := sim.pump
  let bobConnected := (sim.eventsOf 1).contains (.connected id)
  let bobTitle := (sim.eventsOf 1).contains (.title id none (utf8 "room"))
  let (aPeers2, sim) := sim.call 0 (.peers id)
  let (bPeers2, sim) := sim.call 1 (.peers id)
  let aSeesBob := (aPeers2.getD #[]).any fun p => p.key == bId && p.name == utf8 "bob"
  let bSeesAlice := (bPeers2.getD #[]).any fun p => p.key == aId && p.name == utf8 "alice"
  -- 2-peer message and self-echo (Bob echoes 0x63 back to Alice).
  let sim := sim.clearEvents
  let (sendRes, sim) := sim.call 0 (.sendMessage id false (utf8 "hello"))
  let sim := sim.pump
  let countMsg (s : Sim) (idx : Nat) (fromK : IdKey) (act : Bool) (txt : String) : Nat :=
    ((s.eventsOf idx).filter (· == .message id fromK act (utf8 txt))).size
  let bobEchoed := sim.reliableLog.any fun (src, dst, kind, payload) =>
    src == bId && dst == aId && kind == dataMessage &&
      ((Wire.decode (α := ChatFrame ByteArray) payload).bind fun f =>
        Wire.decode (α := Message ByteArray) f.body).any (·.body == .text (utf8 "hello"))
  let aHeardHello := countMsg sim 0 aId false "hello"
  let bHeardHello := countMsg sim 1 aId false "hello"
  -- Bob invites Carol (not a contact of Alice).
  let sim := sim.clearEvents
  let (_, sim) := sim.call 1 (.invite id cId)
  let sim := sim.pump
  let (carolJoin, sim) := match sim.lastInviteCookie 2 with
    | some (f, cookie) => sim.call 2 (.join f cookie)
    | none => (none, sim)
  let sim := sim.pump
  let (p0, sim) := sim.call 0 (.peers id)
  let (p1, sim) := sim.call 1 (.peers id)
  let (p2, sim) := sim.call 2 (.peers id)
  -- Send an action from Carol. Each peer should receive it once.
  let sim := sim.clearEvents
  let (_, sim) := sim.call 2 (.sendMessage id true (utf8 "waves"))
  let sim := sim.pump
  let wavesCounts :=
    (countMsg sim 0 cId true "waves",
     countMsg sim 1 cId true "waves",
     countMsg sim 2 cId true "waves")
  -- Bob leaves permanently (sends 17); Alice and Carol still talk directly.
  let sim := sim.clearEvents
  let (leaveRes, sim) := sim.call 1 (.leave id true)
  let sentKill := sim.reliableLog.any fun (src, _, kind, payload) =>
    src == bId && kind == dataMessage &&
      ((Wire.decode (α := ChatFrame ByteArray) payload).bind fun f =>
        Wire.decode (α := Message ByteArray) f.body).any (·.body.type == messagePeerLeave)
  let sim := sim.pump
  let (p0After, sim) := sim.call 0 (.peers id)
  let (p2After, sim) := sim.call 2 (.peers id)
  let sim := sim.clearEvents
  let (_, sim) := sim.call 2 (.sendMessage id false (utf8 "still here"))
  let sim := sim.pump
  let directHeard := countMsg sim 0 cId false "still here"
  let allValid := sim.nodes.all fun n => sizesOk n.state
  [ equal "two-peer join exchanges title and names"
      (bobJoin, bobConnected, bobTitle, aSeesBob, bSeesAlice)
      (some (.ok id), true, true, true, true)
  , equal "two-peer message echoes 0x63 back to sender once"
      (sendRes, bobEchoed, aHeardHello, bHeardHello)
      (some (.ok ()), true, 1, 1)
  , equal "three-peer join and flood delivers once to each"
      (carolJoin, (p0.getD #[]).size, (p1.getD #[]).size, (p2.getD #[]).size, wavesCounts)
      (some (.ok id), 3, 3, 3, (1, 1, 1))
  , equal "permanent leave sends 17 and non-contacts keep talking"
      (leaveRes, sentKill, (p0After.getD #[]).size, (p2After.getD #[]).size, directHeard, allValid)
      (some (.ok ()), true, 2, 2, 1, true) ]

private def mkMsgFrame (chat : UInt16) (peerNum : UInt16) (msgNum : UInt32)
    (body : MessageBody ByteArray) : ByteArray :=
  Wire.encode (ChatFrame.mk chat (Wire.encode (β := ByteArray) (Message.mk peerNum msgNum body)))

private def testOfflineOnlineAndAuditFixes : List Check :=
  let aId := mkIdKey 1; let aNode := mkNodeId 1
  let bId := mkIdKey 2; let bNode := mkNodeId 2  -- online contact
  let cId := mkIdKey 3; let cNode := mkNodeId 3  -- non-contact
  let dId := mkIdKey 4; let dNode := mkNodeId 4  -- non-contact
  let id := mkConferenceId .text 55
  -- Start with saved offline peer C (num 30) and online contact B (num 20).
  let saved : Conference.Saved ByteArray :=
    { chats := #[
        { id, messageSequence := 0xffffffff, unreliableSequence := 0, ownNumber := 0
          title := .empty
          peers :=
            #[ ⟨cId, cNode, 30, .ofSeconds 100, utf8 "carol"⟩ ] } ] }
  let w := addOnlineContact { selfId := aId, selfNode := aNode } bId bNode
  let (s, w, ctx) := doInit aId aNode "alice" w (mkCtx 10) saved
  -- We look for C for a minute. Then C comes online.
  let (_, s, w, _, _) := doHandleTimer s w (mkCtx 70)
  let w := addOnlinePeer w cId cNode
  -- 1. addPeer (fresh = true) via inviteMember with wrong key for offline number 30.
  let w := { w with log := #[] }
  let (s, w, ctx, evCollide) :=
    doHandleEvent (.inr (.internal (.contactPacket bId .conferenceInvite (Wire.encode (Invite.member 9 ⟨id.prefix16, id⟩ 30))))) s w ctx
  let g1 := s.chats.get? 0
  let collideOk := evCollide.isEmpty && w.log.isEmpty &&
    g1.any (fun g => g.peers.size == 1 && g.offline.size == 1 && g.sessions.isEmpty)
  -- 2. Join B cleanly at number 20; verify messageSequence wraps from 0xffffffff to 1 (skips 0).
  let (s, w, ctx, _) :=
    doHandleEvent (.inr (.internal (.contactPacket bId .conferenceInvite (Wire.encode (Invite.member 9 ⟨id.prefix16, id⟩ 20))))) s w ctx
  let firstMsgNum := ((decodeMessages w.log)[0]?).map (·.2.2.messageSequence)
  -- 3. handlePeers: still-offline C (with updated node ID), then new D, then bad nameSize=129.
  let cNewNode := mkNodeId 333
  let rawPeers : ByteArray :=
    Wire.encode (PeerEntry.mk 30 cId cNewNode (utf8 "carol"))
      ++ Wire.encode (PeerEntry.mk 40 dId dNode (utf8 "dave"))
      ++ (Codec.u16 (β := ByteArray)).encode 50 ++ (mkIdKey 5).bytes.data ++ (mkNodeId 5).bytes.data
      ++ ByteArray.empty.push 129 ++ ⟨Array.replicate 129 65⟩
  let peerResp : ByteArray :=
    Wire.encode (ChatFrame.mk 0 (Wire.encode (β := ByteArray) (Direct.peerResponse rawPeers)))
  let (s, w, ctx, _) := doHandleEvent (.inl (.reliable bId defaultEpoch dataDirect peerResp)) s w ctx
  let g3 := s.chats.get? 0
  let handlePeersOk := g3.any fun g =>
    g.offline.any (fun p => p.key == cId && p.nodeId == cNewNode) &&
    g.peers.any (fun p => p.key == dId && p.name == utf8 "dave") &&
    !g.peers.any (fun p => p.number == 50)
  -- 4. handleMessage: invalid body does NOT thaw offline C or bump active B's lastActive.
  let ctx20 := atTime ctx 20
  let badEmptyForC : ByteArray :=
    Wire.encode (ChatFrame.mk 0
      ((Codec.u16 (β := ByteArray)).encode 30 ++ (Codec.u32 (β := ByteArray)).encode 5
        ++ ByteArray.empty.push messageText))
  let badEmptyForB : ByteArray :=
    Wire.encode (ChatFrame.mk 0
      ((Codec.u16 (β := ByteArray)).encode 20 ++ (Codec.u32 (β := ByteArray)).encode 5
        ++ ByteArray.empty.push messageText))
  let (s, w, ctx20, _) := doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage badEmptyForC)) s w ctx20
  let (s, w, ctx20, _) := doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage badEmptyForB)) s w ctx20
  let badBodyOk := (s.chats.get? 0).any fun g =>
    g.offline.any (·.key == cId) &&
    g.peers.any (fun p => p.key == bId && p.lastActive == .ofSeconds 10)
  -- 5. peerLeave / setOffline against ownNumber (0) are ignored.
  let (s, w, ctx20, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 0 99 (.peerLeave 0)))) s w ctx20
  let (s, w, ctx20, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 0 100 (.peerOffline 0)))) s w ctx20
  let selfSafe := (s.chats.get? 0).any fun g => g.peers.any (·.key == aId)
  -- 6. Out-of-order older messageName is rejected.
  let (s, w, ctx20, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 20 10 (.name (utf8 "bob-new"))))) s w ctx20
  let (s, w, ctx20, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 20 9 (.name (utf8 "bob-old"))))) s w ctx20
  let nameOrderOk := (s.chats.get? 0).any fun g =>
    g.peers.any (fun p => p.key == bId && p.name == utf8 "bob-new")
  -- 7. handleRejoin with trailing bytes thaws C and sessions it.
  let w := { w with log := #[] }
  let rejoinPayload := (rejoinCodec (β := ByteArray)).encode id ++ utf8 "trail"
  let (s, w, ctx20, _) := doHandleEvent (.inl (.reliable cId defaultEpoch dataRejoin rejoinPayload)) s w ctx20
  let rejoinOk := (s.chats.get? 0).any (fun g => g.peers.any (·.key == cId) && g.offline.isEmpty) &&
    w.log.any (fun | .peerReliable to k _ => to == cId && k == dataOnline | _ => false)
  -- Record msg 7 from C, then take C offline via messageSetOffline 8.
  -- C is a non-contact so Session.Op.release closes the session: NO rejoin and NO re-session!
  let (s, w, ctx20, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 30 7 (.text (utf8 "hi"))))) s w ctx20
  let w := { w with log := #[] }
  let (s, w, ctx20, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 30 8 (.peerOffline 30)))) s w ctx20
  let noStaleRejoin :=
    !w.log.any (fun | .peerReliable to k _ => to == cId && k == dataRejoin | _ => false) &&
    !w.log.any (fun | .use k _ => k == cId | _ => false) &&
    (s.chats.get? 0).any (fun g => g.offline.any (·.key == cId) && (g.session? cId).isNone)
  -- 8. Duplicate msg 7 from offline C does NOT thaw C.
  let (s, w, ctx20, evDup) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 30 7 (.text (utf8 "hi"))))) s w ctx20
  let dupNoThaw := evDup.isEmpty && (s.chats.get? 0).any (fun g => g.offline.any (·.key == cId))
  -- 9. peerLeave for offline C removes it directly without thawing or emitting peersChanged.
  let (s, w, ctx20, evKillOffline) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 30 9 (.peerLeave 30)))) s w ctx20
  let killOfflineOk := evKillOffline.isEmpty &&
    (s.chats.get? 0).any (fun g => !g.offline.any (·.key == cId) && !g.peers.any (·.key == cId))
  -- 10. Online contact B freezes when release returns false: tryRejoin sends dataRejoin;
  --     when send is refused, no introducer session is added.
  let wRefuse := { w with refuseRejoin := true, log := #[] }
  let (sRefuse, wRefuse, _, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 20 11 (.peerOffline 20)))) s wRefuse ctx20
  let refusedNoSession :=
    !wRefuse.log.any (fun | .use k _ => k == bId | _ => false) &&
    (sRefuse.chats.get? 0).any (fun g => (g.session? bId).isNone)
  let wAllow := { w with log := #[] }
  let (sAllow, wAllow, _, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 20 11 (.peerOffline 20)))) s wAllow ctx20
  let contactRejoined :=
    wAllow.log.any (fun | .peerReliable to k _ => to == bId && k == dataRejoin | _ => false) &&
    (sAllow.chats.get? 0).any (fun g => g.sessions.any (fun l => l.peer == bId && l.introducer && !l.online))
  [ holds "inviteMember with wrong key does not thaw offline peer" collideOk
  , equal "messageSequence wraps from 0xffffffff to 1 (skips 0)" firstMsgNum (some 1)
  , holds "handlePeers updates offline, continues, and rejects bad nameSize" handlePeersOk
  , holds "invalid message body does not call noteActive" badBodyOk
  , holds "peerLeave and setOffline ignore ownNumber" selfSafe
  , holds "older out-of-order messageName is rejected" nameOrderOk
  , holds "handleRejoin accepts trailing bytes and thaws peer" rejoinOk
  , holds "setOffline does not tryRejoin after closing non-contact session" noStaleRejoin
  , holds "duplicate message does not thaw offline peer" dupNoThaw
  , holds "peerLeave removes offline peer directly without thawing" killOfflineOk
  , equal "contact going offline rejoins only when Session.Op.send accepts"
      (refusedNoSession, contactRejoined) (true, true) ]

private def testMaxPeersAndCleanSessions : List Check :=
  let aId := mkIdKey 1; let aNode := mkNodeId 1
  let bId := mkIdKey 2; let bNode := mkNodeId 2
  let offlineId := mkIdKey 5000; let offlineNode := mkNodeId 5000
  let extraId := mkIdKey 6000; let extraNode := mkNodeId 6000
  let id := mkConferenceId .text 77
  let now := Time.ofSeconds 10
  let unix := UnixTime.ofSeconds 1_700_000_010
  -- Build a chat with exactly maxPeers (1024) active peers (self, B, and 1022 others) + 1 offline.
  let selfM : Member ByteArray :=
    { number := 0, key := aId, nodeId := aNode, lastActive := now, lastActiveUnix := unix, nameFresh := true }
  let bobM : Member ByteArray :=
    { number := 1, key := bId, nodeId := bNode, lastActive := now, lastActiveUnix := unix }
  let others : Array (Member ByteArray) := (Array.range (maxPeers - 2)).map fun i =>
    { number := (i + 2).toUInt16
      key := mkIdKey (1000 + i)
      nodeId := mkNodeId (1000 + i)
      lastActive := now
      lastActiveUnix := unix }
  let offlineCore : OfflinePeer ByteArray :=
    { number := 5000, key := offlineId, nodeId := offlineNode, lastActiveUnix := unix }
  let bobSession : PeerSession ByteArray :=
    { peer := bId, state := .online defaultEpoch 0, closest := true }
  let chat : Chat ByteArray :=
    { id, selfId := aId, connected := true, ownNumber := 0
      peers := BoundedArray.truncate (#[selfM, bobM] ++ others)
      offline := BoundedArray.truncate #[offlineCore]
      sessions := BoundedArray.truncate #[bobSession]
      lastPing := some now }
  let s : ConferenceState :=
    { selfId := aId, selfNode := aNode, selfName := utf8 "alice"
      chats := TimerQueue.empty.insert 0 chat
      byId := ({} : Std.TreeMap Conference.Id UInt16).insert id 0 }
  let w := addOnlineContact { selfId := aId, selfNode := aNode } bId bNode
  let w := addOnlineContact w extraId extraNode
  let w := addOnlinePeer w offlineId offlineNode
  let w := { w with conferenceRefs := w.conferenceRefs.insert bId 1 }
  let ctx := mkCtx 10
  -- Message from offline peer must NOT thaw when at maxPeers.
  let (s, w, ctx, evMsg) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 5000 1 (.text (utf8 "hi"))))) s w ctx
  -- Rejoin from offline peer must NOT thaw, session, or send online.
  let (s, w, ctx, evRej) :=
    doHandleEvent (.inl (.reliable offlineId defaultEpoch dataRejoin ((rejoinCodec (β := ByteArray)).encode id))) s w ctx
  -- inviteAccept from extraId must NOT add, session, or broadcast newPeer.
  let (s, w, ctx, evInv) :=
    doHandleEvent (.inr (.internal (.contactPacket extraId .conferenceInvite (Wire.encode (Invite.accept 3 ⟨id.prefix16, id⟩))))) s w ctx
  let blockedOk :=
    evMsg.isEmpty && evRej.isEmpty && evInv.isEmpty && w.log.isEmpty &&
    (s.chats.get? 0).any (fun g => g.peers.size == maxPeers && g.offline.size == 1)
  -- Kill one active peer (number 2), then offline peer CAN thaw on msg 1.
  let (s, w, ctx, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 2 1 (.peerLeave 2)))) s w ctx
  let (s, _, _, evThaw) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 5000 1 (.text (utf8 "hi"))))) s w ctx
  let thawedOk :=
    evThaw.contains (.message id offlineId false (utf8 "hi")) &&
    (s.chats.get? 0).any (fun g => g.peers.size == maxPeers && g.offline.isEmpty) &&
    sizesOk s
  -- cleanSessions: accept 18 distinct contacts via inviteAccept; sessions stay <= maxSessions -
  -- freeSessions (14).
  let wC0 : FakeLower := (Array.range 18).foldl
    (init := { selfId := aId, selfNode := aNode })
    fun acc i => addOnlineContact acc (mkIdKey (200 + i)) (mkNodeId (200 + i))
  let (sC, wC, ctxC) := doInit aId aNode "alice" wC0 (mkCtx 10)
  let (cRes, sC, wC, ctxC) := doCall (.create .text) sC wC ctxC
  let cId := match cRes with | .ok i => i | .error _ => mkConferenceId .text 0
  let (sC, wC, _) := (Array.range 18).foldl (init := (sC, wC, ctxC)) fun (sC, wC, ctxC) i =>
    let k := mkIdKey (200 + i)
    let (sC, wC, ctxC, _) :=
      doHandleEvent (.inr (.internal (.contactPacket k .conferenceInvite (Wire.encode (Invite.accept 0 ⟨cId.prefix16, cId⟩))))) sC wC ctxC
    (sC, wC, ctxC)
  let lastKey := mkIdKey 217
  let cleanOk := (sC.getChat? cId).any (fun g =>
    g.sessions.size == maxSessions - freeSessions &&
    (g.session? lastKey).isSome &&
    g.closest.all (fun k => (g.session? k).isSome) &&
    wC.conferenceRefs.size == g.sessions.size)
  [ holds "maxPeers blocks thaw, rejoin, and inviteAccept without side effects" blockedOk
  , holds "offline peer thaws once a slot opens" thawedOk
  , holds "cleanSessions keeps freeSessions slots open and matches Session references" cleanOk ]

private def testStop : List Check :=
  let aId := mkIdKey 1; let aNode := mkNodeId 1
  let bId := mkIdKey 2; let bNode := mkNodeId 2
  let cId := mkIdKey 3; let cNode := mkNodeId 3
  let w := addOnlineContact (addOnlineContact { selfId := aId, selfNode := aNode } bId bNode) cId cNode
  let (s, w, ctx) := doInit aId aNode "alice" w (mkCtx 10)
  let (r1, s, w, ctx) := doCall (.create .text) s w ctx
  let id1 := match r1 with | .ok i => i | .error _ => mkConferenceId .text 0
  let (s, w, ctx, _) :=
    doHandleEvent (.inr (.internal (.contactPacket bId .conferenceInvite (Wire.encode (Invite.member 11 ⟨id1.prefix16, id1⟩ 2))))) s w ctx
  let (s, w, ctx, _) :=
    doHandleEvent (.inr (.internal (.contactPacket cId .conferenceInvite (Wire.encode (Invite.member 12 ⟨id1.prefix16, id1⟩ 3))))) s w ctx
  -- Also join a second conference (stays unconnected).
  let id2 := mkConferenceId .text 88
  let (_, s, w, ctx) := doCall (.join bId (Wire.encode (Cookie.mk 99 id2))) s w ctx
  let w := { w with log := #[] }
  let (sStop, wStop, ctx) := doStop s w ctx
  let allReleased := wStop.conferenceRefs.isEmpty &&
    sStop.chats.values.all (·.sessions.isEmpty)
  let (listed, sStop, wStop, ctx) := doCall .list sStop wStop ctx
  let (connAfterStop, sStop, _, _) := doCall (.isConnected id1) sStop wStop ctx
  let saved := conferenceLayer.save sStop (.ofSeconds 1_700_000_050)
  [ equal "stop doesn't tell the members" (decodeMessages wStop.log).size 0
  , equal "stop releases all sessions, clears timers, and keeps chats for save"
      (allReleased, conferenceLayer.latest sStop, conferenceLayer.earliest sStop, connAfterStop,
       listed.size, saved.chats.size, saved.chats[0]?.map (·.peers.size), sizesOk sStop)
      (true, none, none, false, 2, 1, some 2, true) ]

private def testUnreliable : List Check :=
  let (sim, id?) := mkThreePeerSim .av
  let avId := id?.getD (mkConferenceId .av 0)
  let aId := mkIdKey 10; let bId := mkIdKey 20
  let (textRes, sim) := sim.call 0 (.create .text)
  let textId := match textRes with | some (.ok i) => i | _ => mkConferenceId .text 0
  let (errWrong, sim) := sim.call 0 (.sendUnreliable textId (utf8 "x"))
  let (errEmpty, sim) := sim.call 0 (.sendUnreliable avId .empty)
  let (errLong, sim) := sim.call 0 (.sendUnreliable avId ⟨Array.replicate (maxUnreliableLength + 1) 1⟩)
  let (errNoSession, sim) := sim.call 0 (.sendUnreliable avId (utf8 "x"))
  let (errUnknown, sim) := sim.call 0 (.sendUnreliable (mkConferenceId .av 999) (utf8 "x"))
  let (_, sim) := sim.call 0 (.invite avId bId)
  let sim := sim.pump
  let (_, sim) := match sim.lastInviteCookie 1 with
    | some (f, c) => sim.call 1 (.join f c)
    | none => (none, sim)
  -- Before pumping, Bob is not connected yet.
  let (errNotConn, sim) := sim.call 1 (.sendUnreliable avId (utf8 "x"))
  let sim := sim.pump
  let sim := sim.clearEvents
  let (okSend, sim) := sim.call 0 (.sendUnreliable avId (utf8 "pcm"))
  let sim := sim.pump
  let bobGot := (sim.eventsOf 1).contains (.unreliable avId aId (utf8 "pcm"))
  -- Sliding window checks on PeerCore.isNewUnreliable (no set!).
  let p0 : PeerCore ByteArray :=
    { number := 1, key := aId, nodeId := mkNodeId 10, lastActiveUnix := .ofSeconds 0 }
  let winOk := (do
    let (p1, _) ← p0.isNewUnreliable 10
    guard (p1.isNewUnreliable 10).isNone
    let (p2, _) ← p1.isNewUnreliable 9
    let (p3, _) ← p2.isNewUnreliable 12
    let (p4, _) ← p3.isNewUnreliable 11
    guard (p4.isNewUnreliable 11).isNone
    guard (p4.isNewUnreliable (12 - 300)).isNone
    let (p5, _) ← p4.isNewUnreliable 400
    guard (p5.isNewUnreliable 400).isNone
    some true).getD false
  [ equal "sendUnreliable validates state, type, and length"
      (errWrong, errEmpty, errLong, errNoSession, errUnknown, errNotConn)
      (some (.error .wrongType), some (.error .empty), some (.error .tooLong),
       some (.error .noOnlineSessions), some (.error .unknown), some (.error .notConnected))
  , equal "AV unreliable delivery and sliding window deduplication"
      (okSend, bobGot, winOk) (some (.ok ()), true, true)
  -- Numbers only count upwards.
  , equal "a reliable message is new only if its number is really greater"
      ((do
        let p0 : PeerCore ByteArray :=
          { number := 1, key := mkIdKey 10, nodeId := mkNodeId 10, lastActiveUnix := .ofSeconds 0 }
        let p1 ← p0.isNew 0 messageText
        let p2 ← p1.isNew 0x80000000 messageText
        guard (p2.isNew 0 messageText).isNone
        guard (p2.isNew 0x80000000 messageText).isNone
        guard (p2.isNew 0x80000005 messageText).isSome
        some true).getD false)
      true ]

private def testSaveInitRoundTrip : List Check :=
  let aId := mkIdKey 1; let aNode := mkNodeId 1
  let onlineKey := mkIdKey 1000
  let onlineNode := mkNodeId 1000
  let id := mkConferenceId .text 42
  let mkSavedPeers (count : Nat) : Array (SavedPeer ByteArray) := (Array.range count).map fun i =>
    { key := mkIdKey (1000 + i)
      nodeId := mkNodeId (1000 + i)
      number := (100 + i).toUInt16
      lastActive := .ofSeconds (if i == 0 then 5000 else 1000 + i)
      name := utf8 s!"p{i}" }
  let extras : Array (SavedPeer ByteArray) :=
    #[ { key := aId, nodeId := aNode, number := 7, lastActive := .ofSeconds 9999, name := utf8 "old-self" }
     , { key := mkIdKey 9999, nodeId := mkNodeId 9999, number := 7, lastActive := .ofSeconds 9999, name := utf8 "collide" }
     , { key := onlineKey, nodeId := onlineNode, number := 100, lastActive := .ofSeconds 10, name := utf8 "stale-dup" } ]
  -- If a save has 140 peers, init should raise offlineLimit from 128 to 140.
  let savedIn : Conference.Saved ByteArray :=
    { chats := #[
        { id, messageSequence := 100, unreliableSequence := 50, ownNumber := 7
          title := .empty
          peers := mkSavedPeers 140 ++ extras } ]
      unread := some (utf8 "raw-unread") }
  let w := addOnlineContact { selfId := aId, selfNode := aNode } onlineKey onlineNode
  let (s, w, ctx) := doInit aId aNode "alice" w (mkCtx 10 1_700_000_000) savedIn
  let g? := s.chats.get? 0
  let initOk := g?.any (fun g =>
    g.connected && g.ownNumber == 7 && g.title.isEmpty &&
    g.messageSequence == 100 && g.unreliableSequence == 50 &&
    g.peers.size == 1 &&
    g.peers.any (fun p => p.key == aId && p.nodeId == aNode && p.number == 7 && p.name == utf8 "alice") &&
    g.offline.size == 140 && g.offlineLimit == 140 &&
    !g.offline.any (fun p => p.key == aId || p.number == 7) &&
    g.offline.any (fun p => p.key == onlineKey && p.lastActiveUnix == .ofSeconds 5000 && p.name == utf8 "p0")) &&
    sizesOk s
  -- If a save has more than maxOfflineCap peers, we keep only the newest 1024.
  let overSaved : Conference.Saved ByteArray :=
    { chats := #[
        { id, messageSequence := 0, unreliableSequence := 0, ownNumber := 7
          title := .empty
          peers := mkSavedPeers (maxOfflineCap + 12) ++ extras } ] }
  let (sOver, _, _) := doInit aId aNode "alice" { selfId := aId, selfNode := aNode }
    (mkCtx 10 1_700_000_000) overSaved
  let overOk := (sOver.chats.get? 0).any (fun g =>
    g.offline.size == maxOfflineCap && g.offlineLimit == maxOfflineCap &&
    !g.offline.any (fun p => p.key == mkIdKey 1001) &&
    !g.offline.any (fun p => p.key == mkIdKey 1012) &&
    g.offline.any (fun p => p.key == mkIdKey 1013) &&
    g.offline.any (fun p => p.key == onlineKey)) && sizesOk sOver
  -- A small save should keep the default limit of 128.
  let smallSaved : Conference.Saved ByteArray :=
    { chats := #[
        { id, messageSequence := 0, unreliableSequence := 0, ownNumber := 7
          title := .empty, peers := mkSavedPeers 5 } ] }
  let (sSmall, _, _) := doInit aId aNode "alice" { selfId := aId, selfNode := aNode }
    (mkCtx 10 1_700_000_000) smallSaved
  let smallLimitOk := (sSmall.chats.get? 0).any fun g =>
    g.offline.size == 5 && g.offlineLimit == maxOffline
  -- toSaved and restoreOffline share the same maxOfflineCap bound and ordering.
  let now := Time.ofSeconds 10
  let selfM := mkSelfMember 0 aId aNode (utf8 "alice") ⟨now, .ofSeconds 10⟩
  let active1000 : Array (Member ByteArray) := (Array.range 1000).map fun i =>
    { number := (i + 1).toUInt16, key := mkIdKey (2000 + i), nodeId := mkNodeId (2000 + i)
      lastActive := now, lastActiveUnix := .ofSeconds (5000 + i) }
  let offline100 : Array (OfflinePeer ByteArray) := (Array.range 100).map fun i =>
    { number := (2000 + i).toUInt16, key := mkIdKey (4000 + i), nodeId := mkNodeId (4000 + i)
      lastActiveUnix := .ofSeconds (100 + i) }
  let bigChat : Chat ByteArray :=
    { id, selfId := aId, connected := true, ownNumber := 0
      peers := BoundedArray.truncate (#[selfM] ++ active1000)
      offline := BoundedArray.truncate offline100 }
  let bigSaved := bigChat.toSaved
  let bigRestored := restoreOffline aId 0 bigSaved.peers
  let saveAlignOk := bigSaved.peers.size == maxOfflineCap &&
    bigRestored.items.map (·.toPeerCore.toSavedPeer) == bigSaved.peers
  let szs := conferenceLayer.sizes s
  let unreadSz := szs.find? (·.name == "conference.unread")
  let sizesBytesOk :=
    unreadSz == some { name := "conference.unread", count := 1, limit := some 1, bytes := some 10 } &&
    szs.all (fun sz => sz.count == 0 || sz.bytes.any (· > 0))
  let rejoinSentOnlyToOnline :=
    let rejoins := w.log.filterMap fun
      | .peerReliable to k _ => if k == dataRejoin then some to else none
      | _ => none
    rejoins == #[onlineKey]
  let wakeAfterInit := conferenceLayer.latest s
  -- Add an unconnected chat, then save and verify offsets, unread, and filtering.
  let pendingId := mkConferenceId .text 43
  let (_, s2, w2, ctx) := doCall (.join onlineKey (Wire.encode (Cookie.mk 3 pendingId))) s w ctx
  let savedOut := conferenceLayer.save s2 (.ofSeconds 1_700_000_100)
  let (oneConn, s2, w2, ctx) := doCall (.saveOne id) s2 w2 ctx
  let (onePend, _, _, _) := doCall (.saveOne pendingId) s2 w2 ctx
  let out0 := savedOut.chats[0]?
  [ holds "init restores self, dedups, excludes selfId, raises offlineLimit for 140 peers" initOk
  , equal "init caps at maxOfflineCap, keeps default 128, and aligns with toSaved"
      (overOk, smallLimitOk, saveAlignOk, sizesBytesOk) (true, true, true, true)
  , equal "init calls tryRejoin only for online contact and looks for old neighbours for a minute"
      (rejoinSentOnlyToOnline, wakeAfterInit) (true, some (.ofSeconds 70))
  , equal "save adds offsets once, keeps unread, skips unconnected"
      (savedOut.chats.size, savedOut.unread,
       out0.map (·.peers.size), out0.map (·.messageSequence), out0.map (·.unreliableSequence),
       out0.map (·.title), oneConn.isSome, onePend.isNone)
      (1, some (utf8 "raw-unread"), some 140, some (100 + 65536), some (50 + 8192),
       some .empty, true, true) ]

private def testFireLaw : List Check :=
  let aId := mkIdKey 1; let aNode := mkNodeId 1
  let bId := mkIdKey 2; let bNode := mkNodeId 2
  let cId := mkIdKey 3; let cNode := mkNodeId 3
  let w := addOnlineContact { selfId := aId, selfNode := aNode } bId bNode
  let w := addOnlinePeer w cId cNode
  let (s, w, ctx) := doInit aId aNode "alice" w (mkCtx 10)
  let (r, s, w, ctx) := doCall (.create .text) s w ctx
  let id := match r with | .ok i => i | .error _ => mkConferenceId .text 0
  let (s, w, ctx, _) :=
    doHandleEvent (.inr (.internal (.contactPacket bId .conferenceInvite (Wire.encode (Invite.member 1 ⟨id.prefix16, id⟩ 2))))) s w ctx
  -- Ping fired at t=10. The next interval is earliest = 28 and latest = 30.
  let early10 := conferenceLayer.earliest s
  let wake10 := conferenceLayer.latest s
  -- Fire at earliest = 28 (normal ping).
  let (bad28, s, w, ctx, _) := doHandleTimer s w (atTime ctx 28)
  let after28Ok := (conferenceLayer.earliest s).all (· > .ofSeconds 28) && conferenceLayer.latest s == some (.ofSeconds 48)
  -- Fire at t=48 with refused send: no 1 s retry timer is armed, only the offline timeout at t=70.
  let wRef := { w with refuseSend := true, log := #[] }
  let (bad48, s, wRef, ctx, _) := doHandleTimer s wRef (atTime ctx 48)
  let pingDue48 := (s.getChat? id).bind ((chatDeadlines ByteArray).due .ping)
  let after48Ok :=
    pingDue48.isNone &&
    conferenceLayer.latest s != some (.ofSeconds 49) &&
    conferenceLayer.earliest s == some (.ofSeconds 70) &&
    conferenceLayer.latest s == some (.ofSeconds 70) &&
    (s.getChat? id).any (fun g => g.pingWaitingWindow && g.lastPing == some (.ofSeconds 28)) &&
    sizesOk s
  -- Room while still refused keeps pingWaitingWindow set and leaves ping due as none.
  let (sStill, wRef, ctx, _) := doHandleEvent (.inl (.window bId defaultEpoch)) s wRef (atTime ctx 49)
  let stillWaitingOk :=
    ((sStill.getChat? id).bind ((chatDeadlines ByteArray).due .ping)).isNone &&
    (sStill.getChat? id).any (·.pingWaitingWindow)
  -- A newly online session also retries a waiting ping while B remains full.
  let wNewSession := addOnlineContact
    { wRef with refuseSend := false, refusePeers := ({} : Std.TreeSet IdKey).insert bId, log := #[] }
    cId cNode
  let (sNewSession, wNewSession, _, _) :=
    doHandleEvent (.inr (.internal (.contactPacket cId .conferenceInvite (Wire.encode (Invite.member 2 ⟨id.prefix16, id⟩ 3)))))
      sStill wNewSession (atTime ctx 49)
  let newSessionPingOk :=
    (decodeMessages wNewSession.log).any (fun (to, _, m) => to == cId && m.body == .name (utf8 "alice")) &&
    (sNewSession.getChat? id).any (fun g => !g.pingWaitingWindow && g.lastPing == some (.ofSeconds 49))
  -- Session.Event.up on an already-online session also retries a waiting ping.
  let wUp := { wRef with refuseSend := false, log := #[] }
  let (sUp, wUp, _, _) :=
    doHandleEvent (.inl (.up bId (mkSession bNode))) sStill wUp (atTime ctx 49)
  let upPingOk :=
    (decodeMessages wUp.log).any (fun (to, _, m) => to == bId && m.body == .name (utf8 "alice")) &&
    (sUp.getChat? id).any (fun g => !g.pingWaitingWindow && g.lastPing == some (.ofSeconds 49))
  -- Room on B once open sends the waiting ping and arms the next 18..20 s window.
  let wOk := { wRef with refuseSend := false, log := #[] }
  let (s, wOk, ctx, _) := doHandleEvent (.inl (.window bId defaultEpoch)) sStill wOk (atTime ctx 49)
  let roomPingOk :=
    (decodeMessages wOk.log).any (fun (to, _, m) => to == bId && m.body == .name (utf8 "alice")) &&
    (s.getChat? id).any (fun g => !g.pingWaitingWindow && g.lastPing == some (.ofSeconds 49)) &&
    conferenceLayer.earliest s == some (.ofSeconds 67) &&
    conferenceLayer.latest s == some (.ofSeconds 69) &&
    sizesOk s
  -- Add non-contact C at t=49 via newPeer, then jump clock to t=1000 (both the offline timeout and
  -- a ping due).
  let (s, wOk, ctx, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage
      (mkMsgFrame id.prefix16 2 50 (.newPeer ⟨3, cId, cNode⟩)))) s wOk (atTime ctx 49)
  let (bad1000, s, _, _, _) := doHandleTimer s wOk (atTime ctx 1000)
  let after1000Ok :=
    (conferenceLayer.earliest s).all (· > .ofSeconds 1000) &&
    conferenceLayer.latest s == none &&
    (s.getChat? id).any (fun g => g.peers.size == 1 && g.offline.size == 2) &&
    sizesOk s
  -- Also test a simultaneous offline timeout (of C) and ping (to still-active B) at t=100.
  let w2Init := addOnlinePeer (addOnlineContact { selfId := aId, selfNode := aNode } bId bNode) cId cNode
  let (s2, w2, ctx2) := doInit aId aNode "alice" w2Init (mkCtx 10)
  let (r2, s2, w2, ctx2) := doCall (.create .text) s2 w2 ctx2
  let id2 := match r2 with | .ok i => i | .error _ => mkConferenceId .text 0
  let (s2, w2, ctx2, _) :=
    doHandleEvent (.inr (.internal (.contactPacket bId .conferenceInvite (Wire.encode (Invite.member 1 ⟨id2.prefix16, id2⟩ 2))))) s2 w2 ctx2
  let (s2, w2, ctx2, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage
      (mkMsgFrame id2.prefix16 2 1 (.newPeer ⟨3, cId, cNode⟩)))) s2 w2 ctx2
  -- Keep B active at t=60; C stays at t=10 (expires at t=70).
  let (s2, w2, ctx2, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame id2.prefix16 2 2 .ping))) s2 w2 (atTime ctx2 60)
  -- Jump to t=100: C expires (70 <= 100), B stays (120 > 100), ping is also due (80 <= 100).
  let w2 := { w2 with log := #[] }
  let (bad100, s2, w2, _, _) := doHandleTimer s2 w2 (atTime ctx2 100)
  let cNoRejoinOnTimeout :=
    !w2.log.any (fun | .peerReliable to k _ => to == cId && k == dataRejoin | _ => false) &&
    !w2.log.any (fun | .use k _ => k == cId | _ => false)
  let after100Ok :=
    cNoRejoinOnTimeout &&
    (conferenceLayer.earliest s2).all (· > .ofSeconds 100) &&
    (s2.getChat? id2).any (fun g => g.peers.size == 2 && g.offline.any (·.key == cId)) &&
    sizesOk s2
  [ equal "initial ping window has 2 s slack"
      (early10, wake10) (some (.ofSeconds 28), some (.ofSeconds 30))
  , equal "fire law holds on normal and refused ping without 1 s poll"
      (bad28.isEmpty, after28Ok, bad48.isEmpty, after48Ok)
      (true, true, true, true)
  , equal "refused ping retries on room, peer up, or new online session"
      (stillWaitingOk, roomPingOk, newSessionPingOk, upPingOk)
      (true, true, true, true)
  , equal "fire law holds on clock jump freezing all peers"
      (bad1000.isEmpty, after1000Ok) (true, true)
  , equal "fire law holds on simultaneous offline timeout and ping"
      (bad100.isEmpty, after100Ok) (true, true) ]

private def decodeDirects (log : Array Sent) : Array (IdKey × UInt16 × Direct ByteArray) :=
  log.filterMap fun
    | .peerReliable to kind payload =>
      if kind != dataDirect then none
      else do
        let frame ← Wire.decode (α := ChatFrame ByteArray) payload
        let msg ← Wire.decode (α := Direct ByteArray) frame.body
        some (to, frame.chat, msg)
    | _ => none

private def testWants : List Check :=
  let k := mkIdKey 1
  let n := mkNodeId 1
  let accepted : List ConferenceBelow.Event :=
    [ .inl (.up k (mkSession n))
    , .inl (.down k defaultEpoch)
    , .inl (.window k defaultEpoch)
    , .inl (.reliable k defaultEpoch dataOnline .empty)
    , .inl (.reliable k defaultEpoch dataDirect .empty)
    , .inl (.reliable k defaultEpoch dataMessage .empty)
    , .inl (.reliable k defaultEpoch dataRejoin .empty)
    , .inl (.unreliable k defaultEpoch dataUnreliable .empty)
    , .inr (.client (.contactConnection k (some .udp)))
    , .inr (.internal (.contactPacket k .conferenceInvite .empty)) ]
  let rejected : List ConferenceBelow.Event :=
    [ .inl (.reliable k defaultEpoch dataInvite .empty)
    , .inl (.reliable k defaultEpoch 95 .empty)
    , .inl (.reliable k defaultEpoch 101 .empty)
    , .inl (.unreliable k defaultEpoch 198 .empty)
    , .inl (.unreliable k defaultEpoch 200 .empty)
    , .inl (.delivered k defaultEpoch 1)
    , .inl (.route k (some .udp))
    , .inl (.addr k none)
    , .inl (.data k 0 .empty)
    , .inl (.dataReady k)
    , .inl (.selfConnection (some .udp))
    , .inr (.client (.contactConnection k none))
    , .inr (.internal (.contactPacket k .group .empty))
    , .inr (.internal (.contactRemoved k))
    , .inr (.client (.contactWindow k))
    , .inr (.client (.contactMessage k false .empty)) ]
  [ equal "filter accepts handled events and rejects all others"
      (accepted.all conferenceLayer.filter, rejected.all (!conferenceLayer.filter ·))
      (true, true) ]

private def testPendingSends : List Check :=
  let aId := mkIdKey 1; let aNode := mkNodeId 1
  let bId := mkIdKey 2; let bNode := mkNodeId 2
  let cId := mkIdKey 3; let cNode := mkNodeId 3
  let only (k : IdKey) : Std.TreeSet IdKey := ({} : Std.TreeSet IdKey).insert k
  -- 1. Client-initiated sendMessage, sendUnreliable, and setTitle return .sendFailed
  --    when every online session refuses, without mutating counters or title.
  let w := addOnlineContact (addOnlineContact { selfId := aId, selfNode := aNode } bId bNode) cId cNode
  let (s, w, ctx) := doInit aId aNode "alice" w (mkCtx 10)
  let (r, s, w, ctx) := doCall (.create .av) s w ctx
  let id := match r with | .ok i => i | .error _ => mkConferenceId .av 0
  let (s, w, ctx, _) :=
    doHandleEvent (.inr (.internal (.contactPacket bId .conferenceInvite (Wire.encode (Invite.member 1 ⟨id.prefix16, id⟩ 2))))) s w ctx
  let (s, w, ctx, _) :=
    doHandleEvent (.inr (.internal (.contactPacket cId .conferenceInvite (Wire.encode (Invite.member 2 ⟨id.prefix16, id⟩ 3))))) s w ctx
  let beforeNums := (s.getChat? id).map fun g => (g.messageSequence, g.unreliableSequence, g.title)
  let wFull := { w with refuseSend := true, log := #[] }
  let (msgErr, s, wFull, ctx) := doCall (.sendMessage id false (utf8 "hi")) s wFull ctx
  let (unreliableErr, s, wFull, ctx) := doCall (.sendUnreliable id (utf8 "pcm")) s wFull ctx
  let (titleErr, s, wFull, ctx) := doCall (.setTitle id (utf8 "nope")) s wFull ctx
  let afterNums := (s.getChat? id).map fun g => (g.messageSequence, g.unreliableSequence, g.title)
  -- 2. Partial refusal on setName and setTitle: B accepts, C refuses, then C flushes on room.
  let wPart := { wFull with refuseSend := false, refusePeers := only cId, log := #[] }
  let (_, s, wPart, ctx) := doInternal (.setName (utf8 "alice-new")) s wPart ctx
  let (titleOk, s, wPart, ctx) := doCall (.setTitle id (utf8 "topic-2")) s wPart ctx
  let partFlagsOk := (s.getChat? id).any fun g =>
    !g.needSendName &&
    ((g.session? bId)).any (fun l => !l.pending.name && !l.pending.title) &&
    ((g.session? cId)).any (fun l => l.pending.name && l.pending.title)
  let wOpen := { wPart with refusePeers := {}, log := #[] }
  let (s, wOpen, ctx, _) := doHandleEvent (.inl (.window cId defaultEpoch)) s wOpen ctx
  let partMsgs := decodeMessages wOpen.log
  let partFlushOk :=
    partMsgs.any (fun (to, _, m) => to == cId && m.body == .name (utf8 "alice-new")) &&
    partMsgs.any (fun (to, _, m) => to == cId && m.body == .title (utf8 "topic-2")) &&
    !partMsgs.any (fun (to, _, _) => to == bId) &&
    (s.getChat? id).any (fun g =>
      ((g.session? cId)).any (fun l => !l.pending.any))
  -- 3. dataOnline refused on Session.Event.up while session is not yet online, retried on room.
  let dId := mkIdKey 4; let dNode := mkNodeId 4
  let (s, wOpen, ctx, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage
      (mkMsgFrame id.prefix16 2 1 (.newPeer ⟨4, dId, dNode⟩)))) s wOpen ctx
  let wD := { addOnlinePeer wOpen dId dNode with refusePeers := only dId, log := #[] }
  let (s, wD, ctx, _) := doHandleEvent (.inl (.up dId (mkSession dNode))) s wD ctx
  let onlinePending :=
    !wD.log.any (fun | .peerReliable to k _ => to == dId && k == dataOnline | _ => false) &&
    (s.getChat? id).any (fun g =>
      (g.session? dId).any (fun l => !l.online && l.pending.online))
  let wD := { wD with refusePeers := {}, log := #[] }
  let (s, wD, ctx, _) := doHandleEvent (.inl (.window dId defaultEpoch)) s wD ctx
  let onlineFlushed :=
    wD.log.any (fun | .peerReliable to k _ => to == dId && k == dataOnline | _ => false) &&
    (s.getChat? id).any (fun g =>
      (g.session? dId).any (fun l => !l.pending.online))
  -- 4. directPeerQuery refused during join (while unconnected), retried on room.
  let joinId := mkConferenceId .text 61
  let wJ := { wD with refusePeers := only bId, log := #[] }
  let (joinRes, s, wJ, ctx) := doCall (.join bId (Wire.encode (Cookie.mk 7 joinId))) s wJ ctx
  let joinChat := (s.find? joinId).bind s.chats.get?
  let queryPending := joinRes == .ok joinId &&
    (decodeDirects wJ.log).isEmpty &&
    joinChat.any (fun g => !g.connected &&
      ((g.session? bId)).any (·.pending.peerQuery))
  let wJ := { wJ with refusePeers := {}, log := #[] }
  let (s, wJ, _, _) := doHandleEvent (.inl (.window bId defaultEpoch)) s wJ ctx
  let queryFlushed :=
    (decodeDirects wJ.log).any (fun (to, ch, m) => to == bId && ch == 7 && m == .peerQuery) &&
    ((s.find? joinId).bind s.chats.get?).any (fun g =>
      ((g.session? bId)).any (fun l => !l.pending.peerQuery))
  -- 5. Multi-chunk directPeerResponse + directTitle resume from the blocked chunk.
  let now := Time.ofSeconds 10
  let unix := UnixTime.ofSeconds 1_700_000_010
  let manyPeers : Array (Member ByteArray) := (Array.range 20).map fun i =>
    { number := i.toUInt16
      key := if i == 0 then aId else if i == 1 then bId else mkIdKey (500 + i)
      nodeId := if i == 0 then aNode else if i == 1 then bNode else mkNodeId (500 + i)
      lastActive := now
      lastActiveUnix := unix
      name := ⟨Array.replicate 100 65⟩ }
  let expectedChunks :=
    (packPeerEntries (manyPeers.map fun p => PeerEntry.mk p.number p.key p.nodeId p.name)).size
  let pChat : Chat ByteArray :=
    { id := mkConferenceId .text 62, selfId := aId, connected := true, ownNumber := 0
      peers := BoundedArray.truncate manyPeers
      sessions := BoundedArray.truncate #[{ peer := bId, state := .online defaultEpoch 5, closest := true }]
      title := utf8 "room", titleFresh := true
      lastPing := some now }
  let sP : ConferenceState :=
    { selfId := aId, selfNode := aNode, selfName := utf8 "alice"
      chats := TimerQueue.empty.insert 0 pChat
      byId := ({} : Std.TreeMap Conference.Id UInt16).insert pChat.id 0 }
  let wP := { addOnlineContact { selfId := aId, selfNode := aNode } bId bNode with
    conferenceRefs := ({} : Std.TreeMap IdKey Nat).insert bId 1
    sendBudget := some 1 }
  let qFrame : ByteArray :=
    Wire.encode (ChatFrame.mk 0 (Wire.encode (β := ByteArray) (Direct.peerQuery (β := ByteArray))))
  -- The same with a title that can be old. We don't tell it.
  let sOld := { sP with chats := sP.chats.modify 0 ({ · with titleFresh := false }) }
  let (sOld, wOld, ctxOld, _) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataDirect qFrame)) sOld wP (mkCtx 10)
  let (_, wOld, _, _) := doHandleEvent (.inl (.window bId defaultEpoch)) sOld
    { wOld with sendBudget := none, log := #[] } ctxOld
  let oldAnswer := (decodeDirects wOld.log).map fun (_, _, m) => m.type
  let (sP, wP, ctxP, _) := doHandleEvent (.inl (.reliable bId defaultEpoch dataDirect qFrame)) sP wP (mkCtx 10)
  let firstDirects := decodeDirects wP.log
  let peersPaused := expectedChunks > 1 && firstDirects.size == 1 &&
    (sP.chats.get? 0).any (fun g =>
      ((g.session? bId)).any
        (fun l => l.pending.peersFrom == some 1 && l.pending.directTitle))
  let wP := { wP with sendBudget := none, log := #[] }
  let (sP, wP, _, _) := doHandleEvent (.inl (.window bId defaultEpoch)) sP wP ctxP
  let restDirects := decodeDirects wP.log
  let restResponses := (restDirects.filter fun (_, _, m) => m.type == directPeerResponse).size
  let gotTitle := restDirects.any fun (_, _, m) => m == .title (utf8 "room")
  let peersResumed := restResponses == expectedChunks - 1 && gotTitle &&
    (sP.chats.get? 0).any (fun g =>
      ((g.session? bId)).any (fun l => !l.pending.any))
  let answersAt (sec : Nat) : Nat :=
    let (_, w, _, _) := doHandleEvent (.inl (.reliable bId defaultEpoch dataDirect qFrame)) sP
      { wP with log := #[] } (mkCtx sec)
    (decodeDirects w.log).size
  let oncePerSecond := (answersAt 10, answersAt 11) == (0, expectedChunks + 1)
  -- 6. dataRejoin refused with .windowFull is retried on room, and cleared on down.
  let rId := mkConferenceId .text 63
  let rSaved : Conference.Saved ByteArray :=
    { chats := #[{ id := rId, messageSequence := 0, unreliableSequence := 0, ownNumber := 0
                   title := .empty, peers := #[⟨bId, bNode, 2, .ofSeconds 10, utf8 "bob"⟩] }] }
  let wR := { addOnlineContact { selfId := aId, selfNode := aNode } bId bNode with refuseSend := true }
  let (sR, wR, ctxR) := doInit aId aNode "alice" wR (mkCtx 10) rSaved
  let rejoinPending := (sR.chats.get? 0).any fun g =>
    !g.sessions.any (·.online) && g.offline.any (fun p => p.key == bId && p.queueRejoin)
  let (sRDown, _, _, _) := doHandleEvent (.inl (.down bId defaultEpoch)) sR wR ctxR
  let rejoinClearedOnDown := (sRDown.chats.get? 0).any fun g =>
    g.offline.any (fun p => p.key == bId && !p.queueRejoin)
  let wROpen := { wR with refuseSend := false, log := #[] }
  let (sR, wROpen, _, _) := doHandleEvent (.inl (.window bId defaultEpoch)) sR wROpen ctxR
  let rejoinFlushed :=
    wROpen.log.any (fun | .peerReliable to k _ => to == bId && k == dataRejoin | _ => false) &&
    (sR.chats.get? 0).any (fun g =>
      g.offline.any (fun p => p.key == bId && !p.queueRejoin) &&
      g.sessions.any (fun l => l.peer == bId && l.introducer))
  -- 7. directIntroduced refused keeps the session until room (then sends and releases),
  --    or drops the session cleanly on Session.Event.down.
  let iPeers : Array (Member ByteArray) :=
    #[ { number := 0, key := aId, nodeId := aNode, lastActive := now, lastActiveUnix := unix }
     , { number := 1, key := mkIdKey 11, nodeId := mkNodeId 11, lastActive := now, lastActiveUnix := unix }
     , { number := 2, key := mkIdKey 12, nodeId := mkNodeId 12, lastActive := now, lastActiveUnix := unix }
     , { number := 3, key := mkIdKey 13, nodeId := mkNodeId 13, lastActive := now, lastActiveUnix := unix }
     , { number := 4, key := mkIdKey 14, nodeId := mkNodeId 14, lastActive := now, lastActiveUnix := unix }
     , { number := 5, key := mkIdKey 15, nodeId := mkNodeId 15, lastActive := now, lastActiveUnix := unix } ]
  let introKey := mkIdKey 15
  let relayKey := mkIdKey 11
  let iSessions : Array (PeerSession ByteArray) :=
    #[ { peer := mkIdKey 11, state := .online defaultEpoch 1, closest := true }
     , { peer := mkIdKey 12, state := .online defaultEpoch 2, closest := true }
     , { peer := mkIdKey 13, state := .online defaultEpoch 3, closest := true }
     , { peer := mkIdKey 14, state := .online defaultEpoch 4, closest := true }
     , { peer := introKey, state := .online defaultEpoch 5, introducer := true } ]
  let iChat : Chat ByteArray :=
    { id := mkConferenceId .text 64, selfId := aId, connected := true, ownNumber := 0
      peers := BoundedArray.truncate iPeers, sessions := BoundedArray.truncate iSessions, lastPing := some now }
  let sI : ConferenceState :=
    { selfId := aId, selfNode := aNode, selfName := utf8 "alice"
      chats := TimerQueue.empty.insert 0 iChat
      byId := ({} : Std.TreeMap Conference.Id UInt16).insert iChat.id 0 }
  let wI := ([11, 12, 13, 14, 15] : List Nat).foldl
    (init := { selfId := aId, selfNode := aNode : FakeLower })
    fun acc t =>
      let k := mkIdKey t
      { addOnlinePeer acc k (mkNodeId t) with conferenceRefs := acc.conferenceRefs.insert k 1 }
  let wI := { wI with refusePeers := only introKey }
  let (sI, wI, ctxI, _) :=
    doHandleEvent (.inl (.reliable relayKey defaultEpoch dataMessage (mkMsgFrame 0 5 1 .ping))) sI wI (mkCtx 10)
  let introHeld := (sI.chats.get? 0).any (fun g =>
    ((g.session? introKey)).any (fun l => !l.introducer && l.pending.introduced)) &&
    wI.conferenceRefs.contains introKey
  let (sIDown, wIDown, _, _) := doHandleEvent (.inl (.down introKey defaultEpoch)) sI wI ctxI
  let introDroppedOnDown :=
    (sIDown.chats.get? 0).any (fun g => (g.session? introKey).isNone) &&
    !wIDown.conferenceRefs.contains introKey
  let wIOpen := { wI with refusePeers := {}, log := #[] }
  let (sI, wIOpen, _, _) := doHandleEvent (.inl (.window introKey defaultEpoch)) sI wIOpen ctxI
  let introFlushed :=
    (decodeDirects wIOpen.log).any (fun (to, ch, m) => to == introKey && ch == 5 && m == .introduced) &&
    (sI.chats.get? 0).any (fun g => (g.session? introKey).isNone) &&
    !wIOpen.conferenceRefs.contains introKey
  -- 8. messageNewPeer refused on inviteMember is retried on room.
  let wA := { addOnlineContact { selfId := aId, selfNode := aNode } bId bNode with refusePeers := only bId }
  let (sA, wA, ctxA) := doInit aId aNode "alice" wA (mkCtx 10)
  let (rA, sA, wA, ctxA) := doCall (.create .text) sA wA ctxA
  let idA := match rA with | .ok i => i | .error _ => mkConferenceId .text 0
  let (sA, wA, ctxA, _) :=
    doHandleEvent (.inr (.internal (.contactPacket bId .conferenceInvite (Wire.encode (Invite.member 1 ⟨idA.prefix16, idA⟩ 2))))) sA wA ctxA
  let announcePending := (sA.getChat? idA).any fun g =>
    g.peers.any (fun p => p.key == bId && p.queueAnnounce) && g.pingWaitingWindow
  let wA := { wA with refusePeers := {}, log := #[] }
  let (sA, wA, _, _) := doHandleEvent (.inl (.window bId defaultEpoch)) sA wA ctxA
  let announceFlushed :=
    (decodeMessages wA.log).any (fun (_, _, m) => m.body == .newPeer ⟨2, bId, bNode⟩) &&
    (sA.getChat? idA).any (fun g =>
      !g.peers.any (·.queueAnnounce) && !g.pingWaitingWindow)
  [ equal "client sends return sendFailed when every session refuses"
      (msgErr, unreliableErr, titleErr, beforeNums == afterNums)
      (.error .sendFailed, .error .sendFailed, .error .sendFailed, true)
  , equal "partial refusal on setName and setTitle flushes only to refusing session"
      (titleOk, partFlagsOk, partFlushOk) (.ok (), true, true)
  , equal "refused dataOnline and directPeerQuery retry on room"
      (onlinePending, onlineFlushed, queryPending, queryFlushed) (true, true, true, true)
  , equal "refused peerResponse resumes from blocked chunk and sends title"
      (peersPaused, peersResumed) (true, true)
  , holds "we answer a peer query once a second" oncePerSecond
  , equal "an answer that had to wait doesn't tell an old title"
      oldAnswer (Array.replicate (expectedChunks - 1) directPeerResponse)
  , equal "refused dataRejoin retries on room and clears on down"
      (rejoinPending, rejoinClearedOnDown, rejoinFlushed) (true, true, true)
  , equal "refused directIntroduced holds session until room or down"
      (introHeld, introDroppedOnDown, introFlushed) (true, true, true)
  , equal "refused messageNewPeer retries on room"
      (announcePending, announceFlushed) (true, true) ]

private def mkSingleState (aId : IdKey) (aNode : NodeId) (chat : Chat ByteArray) : ConferenceState :=
  { selfId := aId, selfNode := aNode, selfName := utf8 "alice"
    chats := TimerQueue.empty.insert 0 chat
    byId := ({} : Std.TreeMap Conference.Id UInt16).insert chat.id 0 }

private def mkDirectFrame (chat : UInt16) (msg : Direct ByteArray) : ByteArray :=
  Wire.encode (ChatFrame.mk chat (Wire.encode (β := ByteArray) msg))

private def mkUnreliableFrame (chat : UInt16) (peerNum msgNum : UInt16) (data : ByteArray) : ByteArray :=
  Wire.encode (ChatFrame.mk chat (Wire.encode (β := ByteArray) (UnreliableBody.mk peerNum msgNum data)))

private def testEpochAndSessionState : List Check :=
  let aId := mkIdKey 1; let aNode := mkNodeId 1
  let bId := mkIdKey 2; let bNode := mkNodeId 2
  let cId := mkIdKey 3; let cNode := mkNodeId 3
  let e1 : Session.Epoch := ⟨1⟩
  let e2 : Session.Epoch := ⟨2⟩
  let now := Time.ofSeconds 10
  let unix := UnixTime.ofSeconds 1_700_000_010
  let id := mkConferenceId .av 201
  let selfM := mkSelfMember 0 aId aNode (utf8 "alice") ⟨now, unix⟩
  let bobM : Member ByteArray :=
    { number := 2, key := bId, nodeId := bNode, lastActive := now, lastActiveUnix := unix }
  let carolF : OfflinePeer ByteArray :=
    { number := 3, key := cId, nodeId := cNode, lastActiveUnix := unix, queueRejoin := true }
  let onlinePkt : ByteArray := Wire.encode (Online.mk 7 id)
  let titlePkt := mkDirectFrame 0 (.title (utf8 "hijack"))
  let queryPkt := mkDirectFrame 0 .peerQuery
  let introPkt := mkDirectFrame 0 .introduced
  let respPkt := mkDirectFrame 0 (.peerResponse (Wire.encode (PeerEntry.mk 9 (mkIdKey 9) (mkNodeId 9) (utf8 "x"))))
  let msgPkt := mkMsgFrame 0 2 1 (.text (utf8 "hi"))
  let unreliablePkt := mkUnreliableFrame 0 2 1 (utf8 "pcm")
  let rejoinPkt := (rejoinCodec (β := ByteArray)).encode id
  let wBase := addOnlineContact (addOnlineContact { selfId := aId, selfNode := aNode } bId bNode) cId cNode
  let wBase := { wBase with conferenceRefs := (wBase.conferenceRefs.insert bId 1).insert cId 1 }
  let ctx := mkCtx 10
  -- A connecting session has epoch == none and must reject all epoch-tagged events.
  let cChat : Chat ByteArray :=
    { id, selfId := aId, connected := true, ownNumber := 0
      peers := BoundedArray.truncate #[selfM, bobM]
      offline := BoundedArray.truncate #[carolF]
      sessions := BoundedArray.truncate
        #[ { peer := bId, state := .connecting, introducing := true, pending := { online := true } }
         , { peer := cId, state := .connecting, introducer := true } ] }
  let sC := mkSingleState aId aNode cChat
  let connectingEvs : List ConferenceBelow.Event :=
    [ .inl (.reliable bId e1 dataOnline onlinePkt)
    , .inl (.reliable bId e1 dataDirect titlePkt)
    , .inl (.reliable bId e1 dataDirect queryPkt)
    , .inl (.reliable bId e1 dataDirect introPkt)
    , .inl (.reliable bId e1 dataDirect respPkt)
    , .inl (.reliable bId e1 dataMessage msgPkt)
    , .inl (.unreliable bId e1 dataUnreliable unreliablePkt)
    , .inl (.down bId e1)
    , .inl (.window bId e1)
    , .inl (.down cId e1)
    , .inl (.window cId e1)
    , .inl (.reliable cId e1 dataRejoin rejoinPkt) ]
  let (sC', wC', _, evC) := connectingEvs.foldl
    (init := (sC, wBase, ctx, (#[] : Array ConferenceEvent)))
    fun (s, w, c, acc) ev =>
      let (s, w, c, es) := doHandleEvent ev s w c
      (s, w, c, acc ++ es)
  let connectingOk := evC.isEmpty && wC'.log.isEmpty && (sC'.chats.get? 0).any fun g =>
    g.title.isEmpty && g.peers.size == 2 &&
    (g.session? bId).any (fun l => l.epoch.isNone && l.introducing && l.pending.online) &&
    (g.session? cId).any (fun l => l.epoch.isNone && l.introducer) &&
    g.offline.any (fun p => p.key == cId && p.queueRejoin)
  -- If there is no live session, invite setup should keep the session connecting.
  let wNoSess : FakeLower :=
    { selfId := aId, selfNode := aNode
      contacts := ({} : Std.TreeMap IdKey Bool).insert bId true
      nodeKeys := ({} : Std.TreeMap IdKey NodeId).insert bId bNode }
  let (sNS, wNS, ctxNS) := doInit aId aNode "alice" wNoSess (mkCtx 10)
  let (crNS, sNS, wNS, ctxNS) := doCall (.create .text) sNS wNS ctxNS
  let idNS := match crNS with | .ok i => i | .error _ => mkConferenceId .text 0
  let (sNS, wNS, ctxNS, _) := doHandleEvent
    (.inr (.internal (.contactPacket bId .conferenceInvite (Wire.encode (Invite.accept 3 ⟨idNS.prefix16, idNS⟩)))))
    sNS wNS ctxNS
  let joinNSId := mkConferenceId .text 202
  let (_, sNS, _, _) := doCall (.join bId (Wire.encode (Cookie.mk 4 joinNSId))) sNS wNS ctxNS
  let noSessOk :=
    ((sNS.getChat? idNS).bind (·.session? bId)).any (fun l => l.state == .connecting) &&
    ((sNS.getChat? joinNSId).bind (·.session? bId)).any (fun l => l.state == .connecting)
  -- A sessionUp session rejects direct, message, unreliable, and stale-epoch online.
  let uChat : Chat ByteArray :=
    { id, selfId := aId, connected := true, ownNumber := 0
      peers := BoundedArray.truncate #[selfM, bobM]
      sessions := BoundedArray.truncate #[{ peer := bId, state := .sessionUp e1, introducing := true }] }
  let sU := mkSingleState aId aNode uChat
  let wU := { addOnlineContact { selfId := aId, selfNode := aNode } bId bNode with
    conferenceRefs := ({} : Std.TreeMap IdKey Nat).insert bId 1 }
  let upRejectEvs : List ConferenceBelow.Event :=
    [ .inl (.reliable bId e1 dataDirect titlePkt)
    , .inl (.reliable bId e1 dataDirect queryPkt)
    , .inl (.reliable bId e1 dataDirect introPkt)
    , .inl (.reliable bId e1 dataDirect respPkt)
    , .inl (.reliable bId e1 dataMessage msgPkt)
    , .inl (.unreliable bId e1 dataUnreliable unreliablePkt)
    , .inl (.reliable bId e2 dataOnline onlinePkt) ]
  let (sU', wU', ctxU, evU) := upRejectEvs.foldl
    (init := (sU, wU, ctx, (#[] : Array ConferenceEvent)))
    fun (s, w, c, acc) ev =>
      let (s, w, c, es) := doHandleEvent ev s w c
      (s, w, c, acc ++ es)
  let upRejectOk := evU.isEmpty && wU'.log.isEmpty && (sU'.chats.get? 0).any fun g =>
    g.title.isEmpty && g.peers.size == 2 &&
    (g.session? bId).any (fun l => l.state == .sessionUp e1 && l.introducing)
  -- Matching-epoch dataOnline transitions to online and sends dataOnline before peerQuery.
  let (sOn, wOn, ctxOn, _) := doHandleEvent (.inl (.reliable bId e1 dataOnline onlinePkt)) sU' wU' ctxU
  let kindsToB := wOn.log.filterMap fun
    | .peerReliable to k _ => if to == bId then some k else none
    | _ => none
  let onlineIdx := kindsToB.findIdx? (· == dataOnline)
  let directIdx := kindsToB.findIdx? (· == dataDirect)
  let upAcceptOk :=
    ((sOn.chats.get? 0).bind (·.session? bId)).any (fun l => l.state == .online e1 7) &&
    match onlineIdx, directIdx with
    | some oi, some di => oi < di
    | _, _ => false
  -- An online session rejects events carrying a stale epoch.
  let staleEvs : List ConferenceBelow.Event :=
    [ .inl (.reliable bId e2 dataDirect titlePkt)
    , .inl (.reliable bId e2 dataMessage msgPkt)
    , .inl (.unreliable bId e2 dataUnreliable unreliablePkt)
    , .inl (.down bId e2)
    , .inl (.window bId e2) ]
  let (sStale, wStale, _, evStale) := staleEvs.foldl
    (init := (sOn, { wOn with log := #[] }, ctxOn, (#[] : Array ConferenceEvent)))
    fun (s, w, c, acc) ev =>
      let (s, w, c, es) := doHandleEvent ev s w c
      (s, w, c, acc ++ es)
  let staleOk := evStale.isEmpty && wStale.log.isEmpty &&
    ((sStale.chats.get? 0).bind (·.session? bId)).any (fun l => l.state == .online e1 7)
  -- handleRejoin checks connected state and epoch (with and without a session).
  let unconnChat : Chat ByteArray :=
    { id, selfId := aId, connected := false, ownNumber := 0
      offline := BoundedArray.truncate #[{ carolF with queueRejoin := false }] }
  let wR := addOnlineContact { selfId := aId, selfNode := aNode } cId cNode
  let (sUnc, wUnc, _, evUnc) :=
    doHandleEvent (.inl (.reliable cId e1 dataRejoin rejoinPkt)) (mkSingleState aId aNode unconnChat) wR ctx
  let rejoinUnconnOk := evUnc.isEmpty && wUnc.log.isEmpty &&
    (sUnc.chats.get? 0).any (fun g => g.offline.size == 1 && g.sessions.isEmpty)
  let linkedChat : Chat ByteArray :=
    { id, selfId := aId, connected := true, ownNumber := 0
      peers := BoundedArray.truncate #[selfM]
      offline := BoundedArray.truncate #[{ carolF with queueRejoin := false }]
      sessions := BoundedArray.truncate #[{ peer := cId, state := .sessionUp e1, introducer := true }] }
  let wRL := { wR with conferenceRefs := wR.conferenceRefs.insert cId 1 }
  let (sRL, wRL', _, evRL) :=
    doHandleEvent (.inl (.reliable cId e2 dataRejoin rejoinPkt)) (mkSingleState aId aNode linkedChat) wRL ctx
  let rejoinLinkedStaleOk := evRL.isEmpty && wRL'.log.isEmpty &&
    (sRL.chats.get? 0).any (fun g => g.offline.size == 1 && g.peers.size == 1)
  let unlinkedChat : Chat ByteArray := { linkedChat with sessions := .empty }
  let wR2 := { wR with sessions := wR.sessions.insert cId (mkSession cNode e2) }
  let (sRU, wRU, _, evRU) :=
    doHandleEvent (.inl (.reliable cId e1 dataRejoin rejoinPkt)) (mkSingleState aId aNode unlinkedChat) wR2 ctx
  let wRAbs := { wR with sessions := {} }
  let (sRA, wRA, _, evRA) :=
    doHandleEvent (.inl (.reliable cId e1 dataRejoin rejoinPkt)) (mkSingleState aId aNode unlinkedChat) wRAbs ctx
  let rejoinUnlinkedStaleOk :=
    evRU.isEmpty && wRU.conferenceRefs.isEmpty &&
    !wRU.log.any (fun | .peerReliable .. => true | _ => false) &&
    (sRU.chats.get? 0).any (fun g => g.offline.size == 1 && g.sessions.isEmpty) &&
    evRA.isEmpty && wRA.conferenceRefs.isEmpty &&
    (sRA.chats.get? 0).any (fun g => g.offline.size == 1 && g.sessions.isEmpty)
  let (sROk, wROk, _, _) :=
    doHandleEvent (.inl (.reliable cId e2 dataRejoin rejoinPkt)) (mkSingleState aId aNode unlinkedChat) wR2 ctx
  let rejoinMatchOk :=
    (sROk.chats.get? 0).any (fun g => g.offline.isEmpty && g.peers.any (·.key == cId)) &&
    wROk.conferenceRefs[cId]? == some 1 &&
    wROk.log.any (fun | .peerReliable to k _ => to == cId && k == dataOnline | _ => false)
  [ holds "connecting session (epoch == none) rejects all epoch-tagged events" connectingOk
  , holds "invite without live session stays connecting" noSessOk
  , equal "sessionUp rejects traffic until matching dataOnline"
      (upRejectOk, upAcceptOk, staleOk) (true, true, true)
  , equal "handleRejoin enforces connected and matching epoch"
      (rejoinUnconnOk, rejoinLinkedStaleOk, rejoinUnlinkedStaleOk, rejoinMatchOk)
      (true, true, true, true) ]

private def testInviteOrdering : List Check :=
  let aId := mkIdKey 10; let aNode := mkNodeId 10
  let bId := mkIdKey 20; let bNode := mkNodeId 20
  let cId := mkIdKey 30; let cNode := mkNodeId 30
  let dId := mkIdKey 40; let dNode := mkNodeId 40
  let peerBeforeContact (q : Array WireMsg) : Array WireMsg :=
    let isContact : WireMsg → Bool | .contact .. => true | _ => false
    q.filter (!isContact ·) ++ q.filter isContact
  -- Case 1: peerQuery arrives before Invite.accept (new joiner).
  let (sim, id?) := mkThreePeerSim .text
  let id := id?.getD (mkConferenceId .text 0)
  let (_, sim) := sim.call 0 (.setTitle id (utf8 "room"))
  let (_, sim) := sim.call 0 (.invite id bId)
  let sim := sim.pump
  let (_, sim) := match sim.lastInviteCookie 1 with
    | some (f, cookie) => sim.call 1 (.join f cookie)
    | none => (none, sim)
  let reordered := peerBeforeContact sim.queue
  let queryFirst := match reordered[0]? with
    | some (.reliable _ _ k _) => k == dataDirect
    | _ => false
  -- Deliver only the reordered peerQuery and Invite.accept to Alice first.
  let simStep := ({ sim with queue := reordered }).pump 2
  let aliceSentPeers := simStep.reliableLog.any fun (src, dst, k, payload) =>
    src == aId && dst == bId && k == dataDirect &&
      ((Wire.decode (α := ChatFrame ByteArray) payload).bind fun f =>
        Wire.decode (α := Direct ByteArray) f.body).any (·.type == directPeerResponse)
  let simDone := simStep.pump
  let (bConn, simDone) := simDone.call 1 (.isConnected id)
  let (bTitle, simDone) := simDone.call 1 (.title id)
  let (bPeers, _) := simDone.call 1 (.peers id)
  let acceptOk := queryFirst && aliceSentPeers && bConn == some true &&
    bTitle == some (some (utf8 "room")) && (bPeers.getD #[]).size == 2
  -- Case 2: Bob already knows Alice and sends peerQuery ahead of Invite.member.
  let now := Time.ofSeconds 10
  let unix := UnixTime.ofSeconds 1_700_000_010
  let mId := mkConferenceId .text 210
  let aChat : Chat ByteArray :=
    { id := mId, selfId := aId, connected := true, ownNumber := 0
      title := utf8 "merged", titleFresh := true
      peers := BoundedArray.truncate
        #[ mkSelfMember 0 aId aNode (utf8 "alice") ⟨now, unix⟩
         , { number := 3, key := cId, nodeId := cNode, lastActive := now, lastActiveUnix := unix
             name := utf8 "carol" } ]
      offline := BoundedArray.truncate
        #[ { number := 2, key := bId, nodeId := bNode, lastActiveUnix := unix, name := utf8 "bob" } ] }
  let bChat : Chat ByteArray :=
    { id := mId, selfId := bId, connected := true, ownNumber := 2
      peers := BoundedArray.truncate
        #[ mkSelfMember 2 bId bNode (utf8 "bob") ⟨now, unix⟩
         , { number := 0, key := aId, nodeId := aNode, lastActive := now, lastActiveUnix := unix
             name := utf8 "alice" }
         , { number := 4, key := dId, nodeId := dNode, lastActive := now, lastActiveUnix := unix
             name := utf8 "dave" } ] }
  let aL := addOnlineContact { selfId := aId, selfNode := aNode } bId bNode
  let bL := addOnlineContact { selfId := bId, selfNode := bNode } aId aNode
  let mSim : Sim :=
    { nodes :=
      #[ ⟨aId, aNode, mkSingleState aId aNode aChat, aL, mkCtx 10 1_700_000_010 1, #[]⟩
       , ⟨bId, bNode, { mkSingleState bId bNode bChat with selfName := utf8 "bob" },
          bL, mkCtx 10 1_700_000_010 2, #[]⟩ ] }
  let (_, mSim) := mSim.call 0 (.invite mId bId)
  -- Deliver the invite to Bob. Then move the queued Session packets ahead of packet 96.
  let mSim := mSim.pump 1
  let mSim := ({ mSim with queue := peerBeforeContact mSim.queue }).pump
  let (aMPeers, mSim) := mSim.call 0 (.peers mId)
  let (bMPeers, mSim) := mSim.call 1 (.peers mId)
  let (bMTitle, _) := mSim.call 1 (.title mId)
  let memberOk :=
    (aMPeers.getD #[]).any (·.key == dId) &&
    (bMPeers.getD #[]).any (·.key == cId) &&
    bMTitle == some (some (utf8 "merged"))
  [ holds "same-step peerQuery before Invite.accept still sends peers and connects" acceptOk
  , holds "same-step peerQuery before Invite.member exchanges both peer lists and title" memberOk ]

private def testReturn : List Check :=
  let aId := mkIdKey 1; let aNode := mkNodeId 1
  let bId := mkIdKey 2; let bNode := mkNodeId 2
  let cId := mkIdKey 3; let cNode := mkNodeId 3
  let id := mkConferenceId .text 501
  let deliver (events : List ConferenceBelow.Event) (s : ConferenceState) (w : FakeLower) :
      ConferenceState × FakeLower :=
    events.foldl (init := (s, { w with log := #[] })) fun (s, w) event =>
      let (s, w, _, _) := doHandleEvent event s w (mkCtx 20)
      (s, w)
  let rejoin (key : IdKey) : ConferenceBelow.Event :=
    .inl (.reliable key defaultEpoch dataRejoin ((rejoinCodec (β := ByteArray)).encode id))
  let online : ConferenceBelow.Event :=
    .inl (.reliable bId defaultEpoch dataOnline (Wire.encode (Online.mk 7 id)))
  let direct (msg : Direct ByteArray) : ConferenceBelow.Event :=
    .inl (.reliable bId defaultEpoch dataDirect (mkDirectFrame 0 msg))
  -- We come back from our save file. B knows a newer title.
  let saved : Conference.Saved ByteArray :=
    { chats := #[
        { id, messageSequence := 0, unreliableSequence := 0, ownNumber := 0, title := utf8 "old"
          peers := #[⟨bId, bNode, 2, .ofSeconds 100, utf8 "bob"⟩] } ] }
  let w := addOnlineContact { selfId := aId, selfNode := aNode } bId bNode
  let (s, w, _) := doInit aId aNode "alice" w (mkCtx 10) saved
  let answers (w : FakeLower) : List String := (decodeDirects w.log).toList.filterMap fun
    | (_, _, .peerResponse _) => some "peers"
    | (_, _, .title title) => String.fromUTF8? title
    | _ => none
  -- Send the query before `dataOnline`, like c-toxcore.
  let (s, w1) := deliver [rejoin bId, direct .peerQuery] s w
  let (s, w2) := deliver [online] s w1
  let (_, w3) := deliver [direct (.title (utf8 "new")), direct .peerQuery] s w2
  -- Three strangers want to rejoin: an online contact, an offline contact, and a peer that isn't a
  -- contact.
  let dId := mkIdKey 4; let eId := mkIdKey 5
  let wS := addOnlinePeer (addOfflineContact w dId) dId (mkNodeId 4)
  let wS := addOnlinePeer (addOnlineContact wS cId cNode) eId (mkNodeId 5)
  let invited (w : FakeLower) : List IdKey := w.log.toList.filterMap fun
    | .contactPacket to .conferenceInvite data =>
      if (Wire.decode (α := Invite) data).any (· == .new ⟨0, id⟩) then some to else none
    | _ => none
  let (sS, wS1) := deliver [rejoin cId, rejoin dId, rejoin eId] s wS
  let (_, wS2) := deliver [.inr (.client (.contactConnection dId (some .udp)))] sS
    { wS1 with contacts := wS1.contacts.insert dId true }
  let members := (sS.chats.get? 0).map fun g => (g.peers.size, g.offline.size)
  -- Let D leave. Then receive an old peer list, an old message and an old announcement with the
  -- number of D. Later, D enters again. It gets a new number then.
  let list := direct (.peerResponse (Wire.encode (PeerEntry.mk 9 dId (mkNodeId 4) (utf8 "dave"))))
  let message (number : UInt16) (sequence : UInt32) (body : MessageBody ByteArray) :
      ConferenceBelow.Event :=
    .inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 number sequence body))
  let size (s : ConferenceState) : Option Nat := (s.chats.get? 0).map (·.peers.size)
  let (s1, wL) := deliver [list] s w2
  let (s2, wL) := deliver [message 9 7 (.peerLeave 9)] s1 wL
  let (s3, w4) := deliver
    [list, message 9 6 (.text (utf8 "old")), message 2 1 (.newPeer ⟨9, dId, mkNodeId 4⟩)] s2 wL
  let (s4, wL) := deliver [message 2 2 (.newPeer ⟨10, dId, mkNodeId 4⟩)] s3 w4
  -- Two members relay the leave message of D. Then E gets the number.
  let (sE, _) := deliver
    [message 9 7 (.peerLeave 9), message 2 1 (.newPeer ⟨9, eId, mkNodeId 5⟩)] s2 wL
  -- Invite D twice. Our random numbers are the same each time.
  let numberOfD (s : ConferenceState) : Option UInt16 := do
    let g ← s.chats.get? 0
    (g.peers.find? (·.key == dId)).map (·.number)
  let accept : ConferenceBelow.Event := .inr (.internal
    (.contactPacket dId .conferenceInvite (Wire.encode (Invite.accept 3 ⟨0, id⟩))))
  let (sD, wD) := deliver [accept] s (addOnlineContact w2 dId (mkNodeId 4))
  let number := (numberOfD sD).getD 0
  let (sG, wG) := deliver [message number 1 (.peerLeave number)] sD wD
  let (sB, _) := deliver [accept] sG wG
  -- Somebody whom we don't know yet sets a title. When B introduces that member, we send the title
  -- to all, because B can have told it an old one.
  let (s5, w5) := deliver [message 77 1 (.title (utf8 "news"))] s4 wL
  let title := (s5.chats.get? 0).map (·.title)
  let (s6, w6) := deliver [message 2 3 (.newPeer ⟨77, cId, cNode⟩)] s5 w5
  let (_, _, w7, _, _) := doHandleTimer s6 { w6 with log := #[] } (mkCtx 40)
  let told := (decodeMessages w7.log).any fun (to, _, m) => to == bId && m.body == .title (utf8 "news")
  -- B sends our own messages back. They are older than its title.
  let (sO, _) := deliver
    [ message 2 4 (.title (utf8 "newer")), message 0 1 (.title (utf8 "ours")), message 0 2 (.name (utf8 "al"))
    , message 0 3 (.newPeer ⟨8, bId, bNode⟩) ] s2 w2
  let own := (sO.chats.get? 0).map fun g =>
    (g.title, g.peers.toList.map fun p => (p.number, p.name))
  [ equal "a query that comes too early is answered later" (answers w1, answers w2) ([], ["peers"])
  , equal "we don't tell a title from our save file before we have heard the newest one"
      (answers w3) ["peers", "new"]
  , equal "we invite contacts who want to rejoin once they are online, and nobody else"
      (invited wS1, invited wS2, members) ([cId], [dId], some (2, 0))
  , equal "a member that left only comes back if somebody introduces it again"
      ([s1, s2, s3, s4].map size, decodeDirects w4.log |>.size) ([some 3, some 2, some 2, some 3], 0)
  , equal "somebody else can get the number of a member that left" (size sE) (some 3)
  , equal "we give a member that comes back a new number"
      ([sD, sG, sB].map size, numberOfD sB == some number) ([some 3, some 2, some 3], false)
  , equal "a title counts whoever sets it, and newcomers get it from all" (title, told)
      (some (utf8 "news"), true)
  , equal "our own messages that come back change nothing" own
      (some (utf8 "newer", [(0, utf8 "alice"), (2, utf8 "bob")])) ]

private def testPartialAnnounceAndSessionLifecycle : List Check :=
  let aId := mkIdKey 1; let aNode := mkNodeId 1
  let bId := mkIdKey 2; let bNode := mkNodeId 2
  let cId := mkIdKey 3; let cNode := mkNodeId 3
  let dId := mkIdKey 4; let dNode := mkNodeId 4
  let eId := mkIdKey 5; let eNode := mkNodeId 5
  let only (k : IdKey) : Std.TreeSet IdKey := ({} : Std.TreeSet IdKey).insert k
  let w := addOnlineContact { selfId := aId, selfNode := aNode } bId bNode
  let w := addOnlineContact (addOnlineContact (addOnlineContact w cId cNode) dId dNode) eId eNode
  let (s, w, ctx) := doInit aId aNode "alice" w (mkCtx 10)
  let (r, s, w, ctx) := doCall (.create .text) s w ctx
  let id := match r with | .ok i => i | .error _ => mkConferenceId .text 0
  let (s, w, ctx, _) := doHandleEvent
    (.inr (.internal (.contactPacket bId .conferenceInvite (Wire.encode (Invite.member 1 ⟨id.prefix16, id⟩ 2))))) s w ctx
  let (s, w, ctx, _) := doHandleEvent
    (.inr (.internal (.contactPacket cId .conferenceInvite (Wire.encode (Invite.member 2 ⟨id.prefix16, id⟩ 3))))) s w ctx
  -- D joins while C refuses. B receives newPeer and C records it as pending.
  let w := { w with refusePeers := only cId, log := #[] }
  let (s, w, ctx, _) := doHandleEvent
    (.inr (.internal (.contactPacket dId .conferenceInvite (Wire.encode (Invite.member 3 ⟨id.prefix16, id⟩ 4))))) s w ctx
  let joinMsgs := decodeMessages w.log
  let isNewD (m : Message ByteArray) : Bool := m.body == .newPeer ⟨4, dId, dNode⟩
  let partialRecorded :=
    joinMsgs.any (fun (to, _, m) => to == bId && isNewD m) &&
    !joinMsgs.any (fun (to, _, m) => to == cId && isNewD m) &&
    (s.getChat? id).any fun g =>
      !g.peers.any (·.queueAnnounce) &&
      (g.session? bId).any (fun l => l.pending.announces.isEmpty) &&
      (g.session? cId).any (fun l => l.pending.announces.contains 4)
  -- Room on B while C is still full does not re-send newPeer to B.
  let (s, wB, ctx, _) := doHandleEvent (.inl (.window bId defaultEpoch)) s { w with log := #[] } ctx
  let bNoResend := (decodeMessages wB.log).isEmpty
  -- Room on C sends newPeer only to C and clears pending state.
  let (s, wC, ctx, _) :=
    doHandleEvent (.inl (.window cId defaultEpoch)) s { wB with refusePeers := {}, log := #[] } ctx
  let cMsgs := decodeMessages wC.log
  let cFlushed :=
    cMsgs.any (fun (to, _, m) => to == cId && isNewD m) &&
    !cMsgs.any (fun (to, _, _) => to == bId) &&
    ((s.getChat? id).bind (·.session? cId)).any (fun l => !l.pending.any)
  -- Removing a peer prunes its number from pending announcements.
  let (s, wE, ctx, _) := doHandleEvent
    (.inr (.internal (.contactPacket eId .conferenceInvite (Wire.encode (Invite.member 4 ⟨id.prefix16, id⟩ 5)))))
    s { wC with refusePeers := only cId, log := #[] } ctx
  let (s, _, _, _) := doHandleEvent
    (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame id.prefix16 5 1 (.peerLeave 5)))) s wE ctx
  let prunedOk := ((s.getChat? id).bind (·.session? cId)).any (fun l => !l.pending.announces.contains 5)
  -- addSession forwards a new or changed node ID on a connecting session without leaking refs.
  let now := Time.ofSeconds 10
  let unix := UnixTime.ofSeconds 1_700_000_010
  let fId := mkIdKey 6; let fNode1 := mkNodeId 61; let fNode2 := mkNodeId 62
  let kChat : Chat ByteArray :=
    { id, selfId := aId, connected := true, ownNumber := 0
      peers := BoundedArray.truncate
        #[ mkSelfMember 0 aId aNode (utf8 "alice") ⟨now, unix⟩
         , { number := 2, key := bId, nodeId := bNode, lastActive := now, lastActiveUnix := unix } ]
      sessions := BoundedArray.truncate
        #[ { peer := bId, nodeId := some bNode, state := .online defaultEpoch 1, closest := true }
         , { peer := fId, nodeId := none, state := .connecting, closest := true } ]
      lastPing := some now }
  let wK := { addOnlineContact { selfId := aId, selfNode := aNode } bId bNode with
    conferenceRefs := (({} : Std.TreeMap IdKey Nat).insert bId 1).insert fId 1 }
  let (sK, wK, ctxK, _) := doHandleEvent
    (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 2 1 (.newPeer ⟨6, fId, fNode1⟩))))
    (mkSingleState aId aNode kChat) wK (mkCtx 10)
  let fwd1Ok :=
    wK.log.contains (.use fId (some fNode1)) && wK.log.contains (.release fId) &&
    wK.conferenceRefs[fId]? == some 1 &&
    ((sK.chats.get? 0).bind (·.session? fId)).any (·.nodeId == some fNode1)
  let (sK, wK2, _, _) := doHandleEvent
    (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame 0 2 2 (.newPeer ⟨6, fId, fNode2⟩))))
    sK { wK with log := #[] } ctxK
  let fwd2Ok :=
    wK2.log.contains (.use fId (some fNode2)) && wK2.log.contains (.release fId) &&
    wK2.conferenceRefs[fId]? == some 1 &&
    ((sK.chats.get? 0).bind (·.session? fId)).any (·.nodeId == some fNode2)
  -- handlePeerDown drops dead introducer and introducing sessions, but keeps closest sessions.
  let dChat : Chat ByteArray :=
    { id, selfId := aId, connected := true, ownNumber := 0
      peers := BoundedArray.truncate
        #[ mkSelfMember 0 aId aNode (utf8 "alice") ⟨now, unix⟩
         , { number := 2, key := bId, nodeId := bNode, lastActive := now, lastActiveUnix := unix }
         , { number := 3, key := cId, nodeId := cNode, lastActive := now, lastActiveUnix := unix }
         , { number := 4, key := dId, nodeId := dNode, lastActive := now, lastActiveUnix := unix } ]
      offline := BoundedArray.truncate
        #[ { number := 5, key := eId, nodeId := eNode, lastActiveUnix := unix } ]
      sessions := BoundedArray.truncate
        #[ { peer := bId, state := .online defaultEpoch 1, closest := true }
         , { peer := cId, state := .online defaultEpoch 2, closest := true, introducing := true }
         , { peer := dId, state := .online defaultEpoch 3, introducing := true }
         , { peer := eId, state := .sessionUp defaultEpoch, introducer := true } ]
      lastPing := some now }
  let wD := ([bId, cId, dId, eId] : List IdKey).foldl
    (init := { selfId := aId, selfNode := aNode : FakeLower })
    fun acc k => { addOnlinePeer acc k bNode with conferenceRefs := acc.conferenceRefs.insert k 1 }
  let sD := mkSingleState aId aNode dChat
  let (sD, wD, ctxD, _) := doHandleEvent (.inl (.down cId defaultEpoch)) sD wD (mkCtx 10)
  let (sD, wD, ctxD, _) := doHandleEvent (.inl (.down dId defaultEpoch)) sD wD ctxD
  let (sD, wD, _, _) := doHandleEvent (.inl (.down eId defaultEpoch)) sD wD ctxD
  let downOk := (sD.chats.get? 0).any (fun g =>
    (g.session? cId).any (fun l => l.state == .connecting && l.closest && !l.introducing) &&
    (g.session? dId).isNone && (g.session? eId).isNone) &&
    wD.conferenceRefs[cId]? == some 1 && !wD.conferenceRefs.contains dId && !wD.conferenceRefs.contains eId
  [ equal "partial queueAnnounce refusal retries only on refusing session and prunes on kill"
      (partialRecorded, bNoResend, cFlushed, prunedOk) (true, true, true, true)
  , equal "addSession forwards new and changed nodeId without leaking Session references"
      (fwd1Ok, fwd2Ok) (true, true)
  , holds "handlePeerDown drops dead introducer and introducing sessions and keeps closest" downOk ]

private def testOfflineOpsAndConnected : List Check :=
  let aId := mkIdKey 1; let aNode := mkNodeId 1
  let bId := mkIdKey 2; let bNode := mkNodeId 2
  let cId := mkIdKey 3; let cNode := mkNodeId 3
  let dId := mkIdKey 4; let dNode := mkNodeId 4
  let id := mkConferenceId .text 301
  let unknownId := mkConferenceId .text 302
  let pendingId := mkConferenceId .text 303
  let saved : Conference.Saved ByteArray :=
    { chats := #[
        { id, messageSequence := 0, unreliableSequence := 0, ownNumber := 0, title := .empty
          peers :=
            #[ ⟨bId, bNode, 2, .ofSeconds 100, utf8 "bob"⟩
             , ⟨cId, cNode, 3, .ofSeconds 300, utf8 "carol"⟩
             , ⟨dId, dNode, 4, .ofSeconds 200, utf8 "dave"⟩ ] } ] }
  let w := addOnlineContact { selfId := aId, selfNode := aNode } bId bNode
  let (s, w, ctx) := doInit aId aNode "alice" w (mkCtx 10) saved
  let (_, s, w, ctx) := doCall (.join bId (Wire.encode (Cookie.mk 9 pendingId))) s w ctx
  let (connKnown, s, w, ctx) := doCall (.isConnected id) s w ctx
  let (connPend, s, w, ctx) := doCall (.isConnected pendingId) s w ctx
  let (connUnk, s, w, ctx) := doCall (.isConnected unknownId) s w ctx
  let (offAll, s, w, ctx) := doCall (.offlinePeers id) s w ctx
  let (offUnk, s, w, ctx) := doCall (.offlinePeers unknownId) s w ctx
  let expectedAll : Array (OfflinePeerInfo ByteArray) :=
    #[ ⟨cId, utf8 "carol", .ofSeconds 300⟩
     , ⟨dId, utf8 "dave", .ofSeconds 200⟩
     , ⟨bId, utf8 "bob", .ofSeconds 100⟩ ]
  let (setUnk, s, w, ctx) := doCall (.setMaxOffline unknownId 10) s w ctx
  let (setPend, s, w, ctx) := doCall (.setMaxOffline pendingId 5) s w ctx
  let (setTwo, s, w, ctx) := doCall (.setMaxOffline id 2) s w ctx
  let (offTwo, s, w, ctx) := doCall (.offlinePeers id) s w ctx
  let (setClamp, s, w, ctx) := doCall (.setMaxOffline id 5000) s w ctx
  let clampedLimit := (s.getChat? id).map (·.offlineLimit)
  let (setZero, s, w, ctx) := doCall (.setMaxOffline id 0) s w ctx
  let (offZero, s, _, _) := doCall (.offlinePeers id) s w ctx
  -- Freezing 140 active peers respects the default limit of 128, and 200 after setMaxOffline.
  let now := Time.ofSeconds 10
  let mk140 : Array (Member ByteArray) := (Array.range 140).map fun i =>
    { number := (i + 1).toUInt16
      key := if i == 0 then bId else mkIdKey (1000 + i)
      nodeId := if i == 0 then bNode else mkNodeId (1000 + i)
      lastActive := now
      lastActiveUnix := .ofSeconds (1000 + i) }
  let fChat : Chat ByteArray :=
    { id, selfId := aId, connected := true, ownNumber := 0
      peers := BoundedArray.truncate (#[mkSelfMember 0 aId aNode (utf8 "alice") ⟨now, .ofSeconds 10⟩] ++ mk140)
      sessions := BoundedArray.truncate #[{ peer := bId, state := .online defaultEpoch 1, closest := true }]
      lastPing := some now }
  let wF := { addOnlinePeer { selfId := aId, selfNode := aNode } bId bNode with
    conferenceRefs := ({} : Std.TreeMap IdKey Nat).insert bId 1 }
  let sF := mkSingleState aId aNode fChat
  let (sF128, _, _, _) := doHandleEvent (.inl (.down bId defaultEpoch)) sF wF (mkCtx 10)
  let defaultCapOk := (sF128.chats.get? 0).any (fun g =>
    g.offlineLimit == maxOffline && g.offline.size == maxOffline &&
    !g.offline.any (·.key == bId) &&
    !g.offline.any (·.key == mkIdKey 1011) &&
    g.offline.any (·.key == mkIdKey 1012)) && sizesOk sF128
  let (_, sF200, wF200, ctxF) := doCall (.setMaxOffline id 200) sF wF (mkCtx 10)
  let (sF200, _, _, _) := doHandleEvent (.inl (.down bId defaultEpoch)) sF200 wF200 ctxF
  let raisedCapOk := (sF200.chats.get? 0).any (fun g =>
    g.offlineLimit == 200 && g.offline.size == 140) && sizesOk sF200
  let disabledOk :=
    (Conference.Op.disabled (β := ByteArray) (.inl (.offlinePeers id))).isEmpty &&
    Conference.Op.disabled (β := ByteArray) (.inl (.setMaxOffline id 10)) == .error .unknown &&
    Conference.Op.disabled (β := ByteArray) (.inl (.isConnected id)) == false
  [ equal "isConnected and offlinePeers report current chat state"
      (connKnown, connPend, connUnk, offAll == expectedAll, offUnk.isEmpty)
      (true, false, false, true, true)
  , equal "setMaxOffline trims oldest, clamps to maxOfflineCap, and handles unknown"
      (setUnk, setPend, setTwo, offTwo.map (·.key) == #[cId, dId],
       setClamp, clampedLimit, setZero, offZero.isEmpty, sizesOk s)
      (.error .unknown, .ok (), .ok (), true, .ok (), some maxOfflineCap, .ok (), true, true)
  , equal "offline list respects default 128 and raised limit, and disabled stubs match"
      (defaultCapOk, raisedCapOk, disabledOk) (true, true, true) ]

private def testSecurityAudit : List Check :=
  -- B2: 3-peer (and 4-peer) AV unreliable relay never echoes back to sender at session index 0.
  let aId := mkIdKey 10; let aNode := mkNodeId 10
  let bId := mkIdKey 20; let bNode := mkNodeId 20
  let cId := mkIdKey 30; let cNode := mkNodeId 30
  let dId := mkIdKey 40; let dNode := mkNodeId 40
  let now := Time.ofSeconds 10
  let unix := UnixTime.ofSeconds 1_700_000_010
  let avId := mkConferenceId .av 401
  let bChat3 : Chat ByteArray :=
    { id := avId, selfId := bId, connected := true, ownNumber := 1
      peers := BoundedArray.truncate
        #[ mkSelfMember 1 bId bNode (utf8 "bob") ⟨now, unix⟩
         , { number := 0, key := aId, nodeId := aNode, lastActive := now, lastActiveUnix := unix }
         , { number := 2, key := cId, nodeId := cNode, lastActive := now, lastActiveUnix := unix } ]
      sessions := BoundedArray.truncate
        #[ { peer := aId, state := .online defaultEpoch 0, closest := true }
         , { peer := cId, state := .online defaultEpoch 2, closest := true } ]
      lastPing := some now }
  let wB := addOnlinePeer (addOnlinePeer (addOnlinePeer { selfId := bId, selfNode := bNode }
    aId aNode) cId cNode) dId dNode
  let unreliableIn := mkUnreliableFrame 0 0 1 (utf8 "audio")
  let (_, wB3, _, evB3) :=
    doHandleEvent (.inl (.unreliable aId defaultEpoch dataUnreliable unreliableIn)) (mkSingleState bId bNode bChat3) wB (mkCtx 10)
  let dsts3 := wB3.log.filterMap fun | .peerUnreliable to _ _ => some to | _ => none
  let bChat4 : Chat ByteArray :=
    { bChat3 with
      sessions := BoundedArray.truncate (bChat3.sessions.items.push
        { peer := dId, state := .online defaultEpoch 3, closest := true }) }
  let (_, wB4, _, _) :=
    doHandleEvent (.inl (.unreliable aId defaultEpoch dataUnreliable unreliableIn)) (mkSingleState bId bNode bChat4) wB (mkCtx 10)
  let dsts4 := wB4.log.filterMap fun | .peerUnreliable to _ _ => some to | _ => none
  let (sim, simId?) := mkThreePeerSim .av
  let sId := simId?.getD avId
  let (_, sim) := sim.call 0 (.invite sId bId)
  let sim := sim.pump
  let (_, sim) := match sim.lastInviteCookie 1 with
    | some (f, c) => sim.call 1 (.join f c)
    | none => (none, sim)
  let sim := sim.pump
  let (_, sim) := sim.call 1 (.invite sId cId)
  let sim := sim.pump
  let (_, sim) := match sim.lastInviteCookie 2 with
    | some (f, c) => sim.call 2 (.join f c)
    | none => (none, sim)
  let sim := sim.pump.clearEvents
  let (sendAv, sim) := sim.call 0 (.sendUnreliable sId (utf8 "pcm3"))
  let sim := sim.pump
  let unreliableCount (idx : Nat) : Nat :=
    ((sim.eventsOf idx).filter (· == .unreliable sId aId (utf8 "pcm3"))).size
  let echoedToA := sim.unreliableLog.any fun (_, dst, _, _) => dst == aId
  let b2Ok :=
    dsts3 == #[cId] && evB3.contains (.unreliable avId aId (utf8 "audio")) &&
    !dsts4.contains aId && dsts4.contains cId && dsts4.contains dId && dsts4.size == 2 &&
    sendAv == some (.ok ()) && !echoedToA &&
    unreliableCount 0 == 0 && unreliableCount 1 == 1 && unreliableCount 2 == 1
  -- B7: deleted conference slot does not match an all-zero conference ID.
  let zeroId : Conference.Id := ⟨.text, Bytes.zero 32⟩
  let wZ := addOnlineContact { selfId := aId, selfNode := aNode } bId bNode
  let (sZ, wZ, ctxZ) := doInit aId aNode "alice" wZ (mkCtx 10)
  let (r1, sZ, wZ, ctxZ) := doCall (.create .text) sZ wZ ctxZ
  let (r2, sZ, wZ, ctxZ) := doCall (.create .text) sZ wZ ctxZ
  let id1 := match r1 with | .ok i => i | .error _ => mkConferenceId .text 1
  let id2 := match r2 with | .ok i => i | .error _ => mkConferenceId .text 2
  let (lv1, sZ, wZ, ctxZ) := doCall (.leave id1 true) sZ wZ ctxZ
  let (zTitle, sZ, wZ, ctxZ) := doCall (.title zeroId) sZ wZ ctxZ
  let (zConn, sZ, wZ, ctxZ) := doCall (.isConnected zeroId) sZ wZ ctxZ
  let (zPeers, sZ, wZ, ctxZ) := doCall (.peers zeroId) sZ wZ ctxZ
  let (zLeave, sZ, wZ, ctxZ) := doCall (.leave zeroId true) sZ wZ ctxZ
  let (zInvErr, sZ, wZ, ctxZ) := doCall (.invite zeroId bId) sZ wZ ctxZ
  let (zMaxErr, sZ, wZ, ctxZ) := doCall (.setMaxOffline zeroId 10) sZ wZ ctxZ
  let wZ := { wZ with log := #[] }
  let (sZ, wZ, ctxZ, evZOn) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataOnline (Wire.encode (Online.mk 5 zeroId)))) sZ wZ ctxZ
  let (sZ, wZ, ctxZ, evZRej) :=
    doHandleEvent (.inl (.reliable bId defaultEpoch dataRejoin ((rejoinCodec (β := ByteArray)).encode zeroId))) sZ wZ ctxZ
  let zeroCookie : Cookie := ⟨5, zeroId⟩
  let (sZ, wZ, ctxZ, evZInv) := doHandleEvent
    (.inr (.internal (.contactPacket bId .conferenceInvite (Wire.encode (Invite.new zeroCookie))))) sZ wZ ctxZ
  let noAutoReply := wZ.log.isEmpty
  let (zJoin, _, _, _) := doCall (.join bId (Wire.encode zeroCookie)) sZ wZ ctxZ
  let b7Ok :=
    lv1 == .ok () && (sZ.find? id1).isNone && (sZ.find? id2).isSome && (sZ.find? zeroId).isNone &&
    zTitle.isNone && !zConn && zPeers.isEmpty &&
    zLeave == .error .unknown && zInvErr == .error .unknown && zMaxErr == .error .unknown &&
    evZOn.isEmpty && evZRej.isEmpty && noAutoReply &&
    evZInv == #[.invite bId .text (Wire.encode zeroCookie)] &&
    zJoin == .ok zeroId
  -- B9: reject 260-byte titles instead of truncating them mod 256.
  let title260 : ByteArray := ⟨Array.replicate 260 0x41⟩
  let rawDirect260 : ByteArray := (ByteArray.empty.push directTitle) ++ title260
  let encDirect260 : ByteArray := Wire.encode (Direct.title (β := ByteArray) title260)
  let rawBody260 : ByteArray := (ByteArray.empty.push messageTitle) ++ title260
  let encBody260 : ByteArray := Wire.encode (MessageBody.title (β := ByteArray) title260)
  let rawMsg260 : ByteArray :=
    (Codec.u16 (β := ByteArray)).encode 0 ++ (Codec.u32 (β := ByteArray)).encode 5 ++ rawBody260
  let decRejectOk :=
    (Wire.decode (α := Direct ByteArray) rawDirect260).isNone &&
    (Wire.decode (α := Direct ByteArray) encDirect260).isNone &&
    (Wire.decode (α := MessageBody ByteArray) rawBody260).isNone &&
    (Wire.decode (α := MessageBody ByteArray) encBody260).isNone &&
    (Wire.decode (α := Message ByteArray) rawMsg260).isNone
  let sT := mkSingleState bId bNode bChat3
  let ctx20 := mkCtx 20
  let (sT, wT, ctx20, evTD) := doHandleEvent
    (.inl (.reliable aId defaultEpoch dataDirect (Wire.encode (ChatFrame.mk 0 rawDirect260)))) sT wB ctx20
  let (sT, wT, ctx20, evTM) := doHandleEvent
    (.inl (.reliable aId defaultEpoch dataMessage (Wire.encode (ChatFrame.mk 0 rawMsg260)))) sT wT ctx20
  let (setErr, sT, _, _) := doCall (.setTitle avId title260) sT wT ctx20
  let b9Ok := decRejectOk && evTD.isEmpty && evTM.isEmpty && wT.log.isEmpty &&
    setErr == .error .tooLong &&
    (sT.chats.get? 0).any fun g =>
      g.title.isEmpty && g.peers.any (fun p => p.key == aId && p.lastActive == now)
  -- B8: rejoined conference starts with empty offline list and default offlineLimit (128).
  let b8Ok :=
    let w8 := addOnlineContact { selfId := aId, selfNode := aNode } bId bNode
    let (s8, w8, ctx8) := doInit aId aNode "alice" w8 (mkCtx 10)
    let (rc0, s8, w8, ctx8) := doCall (.create .text) s8 w8 ctx8
    let cid0 := match rc0 with | .ok i => i | .error _ => mkConferenceId .text 80
    let (_, s8, w8, ctx8) := doCall (.setMaxOffline cid0 50) s8 w8 ctx8
    let (s8, w8, ctx8, _) :=
      doHandleEvent (.inr (.internal (.contactPacket bId .conferenceInvite (Wire.encode (Invite.accept 7 ⟨cid0.prefix16, cid0⟩))))) s8 w8 ctx8
    let (s8, w8, ctx8, _) :=
      doHandleEvent (.inl (.reliable bId defaultEpoch dataMessage (mkMsgFrame cid0.prefix16 1 1 (.peerOffline 1)))) s8 w8 ctx8
    let (_, s8, w8, ctx8) := doCall (.leave cid0 true) s8 w8 ctx8
    let (_, s8, _, _) := doCall (.join bId (Wire.encode (Cookie.mk 5 cid0))) s8 w8 ctx8
    (s8.getChat? cid0).any fun g => g.offline.isEmpty && g.offlineLimit == maxOffline
  -- The window of seen numbers only moves ahead so fast. A stream that resumes after a gap
  -- still gets through.
  let heard (seconds : List (Nat × Nat)) : Nat :=
    let (_, _, n) := seconds.foldl (init := (mkSingleState bId bNode bChat3, wB, (0 : Nat)))
      fun (s, w, n) (at_, number) =>
        let frame := mkUnreliableFrame 0 0 number.toUInt16 (utf8 "audio")
        let (s, w, _, evs) :=
          doHandleEvent (.inl (.unreliable aId defaultEpoch dataUnreliable frame)) s w (mkCtx at_)
        (s, w, n + (evs.filter fun | .unreliable .. => true | _ => false).size)
    n
  let burst := (List.replicate 9 [0, 0x5555, 0xaaaa]).flatten.map (10, ·)
  let stream := (List.range 60).map (10, · + 1) ++ [(40, 1560)]
  [ equal "unreliable numbers move the window ahead only so fast"
      (heard burst, heard stream) (2, 61)
  , holds "B2: 3-peer AV unreliable relay does not echo back to sender" b2Ok
  , holds "B7: deleted conference does not match all-zero ID" b7Ok
  , holds "B8: rejoined conference resets offline list and default limit" b8Ok
  , holds "B9: 260-byte Direct.title and MessageBody.title are rejected" b9Ok ]

def allChecks : List Check :=
  testWire
    ++ testIdleAndSetName
    ++ testInviteGatingAndErrors
    ++ testThreePeerFloodAndEcho
    ++ testOfflineOnlineAndAuditFixes
    ++ testMaxPeersAndCleanSessions
    ++ testStop
    ++ testUnreliable
    ++ testSaveInitRoundTrip
    ++ testFireLaw
    ++ testWants
    ++ testPendingSends
    ++ testEpochAndSessionState
    ++ testInviteOrdering
    ++ testReturn
    ++ testPartialAnnounceAndSessionLifecycle
    ++ testOfflineOpsAndConnected
    ++ testSecurityAudit

end Test.ConferenceTest

def main : IO UInt32 :=
  Test.run Test.ConferenceTest.allChecks
