import Test.Check
import Test.Network
import Tox.Save.Group
import Tox.Save.Save

/-!
End-to-end integration tests for the full `Node` over a deterministic simulated
network driven by `latest` deadlines. Covers friendships, conferences, private and
public groups, TCP-only relaying, connection transport reporting, idle wake-up
counts, `Metrics` and `sizes`, `Node.stop`, `Save` round-trips, and
`clientWindow` backpressure.
-/

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Test
open scoped Test.FakeCrypto

local instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

private abbrev NodeId := PublicKey ByteArray .node

private def secretCodec : Save.SecretCodec Sec :=
  ⟨fun b => ⟨Fixed.ofConcrete b⟩, fun s => s.bytes.toConcrete⟩

private def mkBytes (n : Nat) (b : UInt8) : Bytes n :=
  ⟨⟨Array.replicate n b⟩, by simp [ByteArray.size]⟩

private def mkId (b : UInt8) : IdKey := ⟨Fixed.ofConcrete (mkBytes 32 b)⟩
private def mkDht (b : UInt8) : NodeId := ⟨Fixed.ofConcrete (mkBytes 32 b)⟩

private def flipByte (b : ByteArray) (i : Nat) : ByteArray :=
  if h : i < b.size then b.set i (b[i] ^^^ 1) h else b

/-- Join the conference from the latest invite received by peer `i`. -/
private def joinInvite (n : Network) (i : Nat) : Network :=
  match (n.invites.filter (·.1 == i)).back? with
  | some (_, sender, cookie) => n.conference_ i (.join sender cookie)
  | none => n

private def conferenceEvents (n : Network) (i : Nat) : List String :=
  (n.eventsOf i).filter (·.startsWith "conference")

private def otherNames (n : Network) (i : Nat) : List String :=
  match n.queryConference i (.peers (room n i)) with
  | some peers => (peers.filter (!·.isSelf)).toList.map (render ·.name)
  | none => []

private def peerCount (n : Network) (i : Nat) : Nat :=
  ((n.queryConference i (.peers (room n i))).map (·.size)).getD 0

/-- Accept the latest group invite received by peer `i` using `nick`. -/
private def acceptGroup (n : Network) (i : Nat) (nick : String) : Network :=
  match (n.groupInvites.filter (·.1 == i)).back? with
  | some (_, sender, data) => n.group_ i (.accept sender data (text nick) .empty)
  | none => n

private def groupEvents (n : Network) (i : Nat) : List String :=
  (n.eventsOf i).filter (·.startsWith "group")

/-- Number of confirmed members in peer `i`'s group, including self. -/
private def groupSize (n : Network) (i : Nat) : Nat :=
  let id := club n i
  match (n.queryGroup i (.info id)).join with
  | none => 0
  | some _ => 1 + ((n.queryGroup i (.members id)).map (·.size)).getD 0

/-- List peers that still have `latest <= now` after `handleTimer` plus at most one
follow-up `handleTimer` (allowing an upper-layer call during `handleTimer` to schedule a lower
layer at `now`). -/
private def restless (n : Network) : List String :=
  (List.range n.peers.size).filterMap fun i =>
    let e1 := FakeCrypto.entropyOfNat (n.steps + 100000 + i)
    let e2 := FakeCrypto.entropyOfNat (n.steps + 200000 + i)
    match n.peers[i]? with
    | none => none
    | some (_, .plain b _) =>
      let b1 := (b.step n.clock e1 .wakeUp).1
      let b2 := if b1.latest.any (· ≤ n.now) then (b1.step n.clock e2 .wakeUp).1 else b1
      if b2.latest.any (· ≤ n.now) then some s!"bootstrap {i}" else none
    | some (_, .user node) =>
      let u1 := (node.step n.clock e1 .wakeUp).1
      let u2 := if u1.latest.any (· ≤ n.now) then (u1.step n.clock e2 .wakeUp).1 else u1
      if u2.latest.any (· ≤ n.now) then some s!"user {i}" else none

/-- List any `Size` entries across all peers that exceed a declared limit. -/
private def oversized (n : Network) : List String :=
  (List.range n.peers.size).flatMap fun i =>
    let items := match n.peers[i]? with
      | some (_, .plain b _) => b.sizes
      | some (_, .user node) => node.sizes
      | none => []
    items.filterMap fun s =>
      if s.limit.all (s.count ≤ ·) then none
      else some s!"peer {i} {s.name}: {s.count} > {repr s.limit}"

/-- Export a `Node` into a `Save.Profile` using `secretCodec`. -/
private def toProfile? (node : FullNode) (unix : UnixTime) : Option Save.Profile := do
  let idSec ← node.exportIdentitySecret
  let saved := node.save unix
  let messaging ← saved.messaging
  let group := Save.Group.exportSaved secretCodec node.keys saved.group saved.unreadGroupSection
  some
    { identitySecret := secretCodec.toBytes idSec.secret
      overlay := saved.overlay
      rendezvous := saved.rendezvous
      messaging
      conference := saved.conference
      group
      others := saved.others }

/-- Start a `Node` from a decoded `Save.Profile`, importing group keys into a
fresh `KeyRing`. -/
private def startFromProfile (opts : Node.Options) (clock : Clock) (seed : Nat)
    (prof : Save.Profile) : FullNode × Array (Io.Out ByteArray) :=
  let (group, keys) := Save.Group.importSaved secretCodec KeyRing.empty prof.group
  let saved : Node.Saved ByteArray :=
    { overlay := prof.overlay
      rendezvous := prof.rendezvous
      messaging := some prof.messaging
      conference := prof.conference
      group
      others := prof.others
      unreadGroupSection := prof.group.unreadSection }
  let idSec : SecretKey Sec .identity := ⟨secretCodec.ofBytes prof.identitySecret⟩
  let (node, out, _) := Node.start opts clock (FakeCrypto.entropyOfNat seed)
    (identityKey := some idSec) (saved := saved) (keys := keys)
  (node, out)

private def contactTuple (f : Messaging.SavedContact ByteArray) :=
  (f.status, f.key, f.request, f.name, f.statusMessage, f.userStatus, f.nospam, f.lastSeen)

private def sortContacts (fs : Array (Messaging.SavedContact ByteArray)) :=
  (fs.toList.mergeSort fun a b => compare a.key b.key != .gt).map contactTuple

/-- Save, restore, and `Node.stop` checks, including the 8 `Node`-level restore
checks migrated from the old `SaveTest`. -/
private def saveAndStopChecks (settled both : Network) : List Check :=
  let clk : Clock := { now := Time.ofSeconds 1700000000, unix := UnixTime.ofSeconds 1700000000 }
  let idSeed := mkBytes 32 21
  let wantPub : IdKey := (⟨secretCodec.ofBytes idSeed⟩ : SecretKey Sec .identity).publicKey
  let ns := mkBytes 4 0x33
  let fConf : Messaging.SavedContact ByteArray :=
    { status := .confirmed, key := mkId 31, name := text "bob"
      statusMessage := text "ok", userStatus := .busy
      lastSeen := some (UnixTime.ofSeconds 1699999999) }
  let fAdd : Messaging.SavedContact ByteArray :=
    { status := .added, key := mkId 32, request := text "hello", nospam := mkBytes 4 0x44 }
  let fReq : Messaging.SavedContact ByteArray :=
    { status := .requested, key := mkId 33, request := text "retry", nospam := mkBytes 4 0x55 }
  let mkInfo (i : Nat) (b : UInt8) : NodeInfo ByteArray := ⟨host i, mkDht b⟩
  let savedNodes := #[mkInfo 101 41, mkInfo 102 42, mkInfo 103 43]
  let savedRelays := #[mkInfo 111 51, mkInfo 112 52]
  let savedCircuits := #[mkInfo 121 61, mkInfo 122 62]
  let badGroupSection : ByteArray := .mk #[0xc1, 0xde, 0xad]
  let others : Array (UInt16 × ByteArray) := #[(8, .mk #[1, 2]), (30, .mk #[9, 8, 7])]
  let fullProfile : Save.Profile :=
    { identitySecret := idSeed
      overlay := { nodes := BoundedArray.truncate savedNodes, relays := BoundedArray.truncate savedRelays }
      rendezvous := { circuitNodes := BoundedArray.truncate savedCircuits }
      messaging :=
        { nospam := ns
          name := text "alice"
          statusMessage := text "testing"
          userStatus := .away
          contacts := #[fConf, fAdd, fReq] }
      group := { unreadSection := some badGroupSection }
      others }
  let decoded := Save.decode? secretCodec (Save.encode secretCodec fullProfile)
  let restored := decoded.map (startFromProfile {} clk 9001)
  let qMsg {α : Type} (node : FullNode) (op : Messaging.ClientOp ByteArray α) : α :=
    (node.callMessaging clk (FakeCrypto.entropyOfNat 9002) op).1
  let qConf {α : Type} (node : FullNode) (op : Conference.ClientOp ByteArray α) : α :=
    (node.callConference clk (FakeCrypto.entropyOfNat 9002) op).1
  let connects := restored.map fun (_, out) =>
    out.filterMap fun | .connect _ addr => some addr | _ => none
  let restoredContacts := restored.map fun (node, _) =>
    [fConf.key, fAdd.key, fReq.key].map fun k =>
      (qMsg node (.contactInfo k)).map fun info => (info.state, info.name, info.lastSeen)
  let resaved := restored.bind fun (node, _) =>
    let s := node.save clk.unix
    s.messaging.map fun ms =>
      ( ms.nospam, ms.name, ms.statusMessage, ms.userStatus
      , sortContacts ms.contacts, s.others, s.overlay.nodes.size, s.rendezvous.circuitNodes.size )
  -- Pending `.requested` contacts reset to `.added` until the resend succeeds.
  let wantResavedContacts := sortContacts #[fConf, fAdd, { fReq with status := .added }]
  -- Check 7: create a conference on the restored node, set title "room", save and reload.
  let confCycle := restored.bind fun (node, _) => do
    let (.ok cid, node, _) :=
      node.callConference clk (FakeCrypto.entropyOfNat 9010) (.create .text)
      | none
    let (.ok (), node, _) :=
      node.callConference clk (FakeCrypto.entropyOfNat 9011) (.setTitle cid (text "room"))
      | none
    let prof1 ← toProfile? node clk.unix
    let c1 ← prof1.conference.chats[0]?
    let dec1 ← Save.decode? secretCodec (Save.encode secretCodec prof1)
    let cd ← dec1.conference.chats[0]?
    let (node2, _) := startFromProfile {} clk 9012 dec1
    let c2 ← (node2.save clk.unix).conference.chats[0]?
    let prof2 ← toProfile? node2 clk.unix
    let dec2 ← Save.decode? secretCodec (Save.encode secretCodec prof2)
    let peers := qConf node2 (.peers cid)
    some
      ( (qConf node2 .list).size
      , qConf node2 (.title cid)
      , peers.toList.map (·.isSelf)
      , (c1.messageSequence, c1.unreliableSequence)
      , (cd.messageSequence, cd.unreliableSequence)
      , (c2.messageSequence, c2.unreliableSequence)
      , dec2.others
      , dec2.group.unreadSection )
  -- Live resend of restored `.added` and `.requested` contact requests.
  let bob := address settled 2
  let carol := address settled 3
  let resentNet :=
    match (settled.user? 1).bind (toProfile? · settled.clock.unix), settled.firstInfo? with
    | some p, some info =>
      let pending : Array (Messaging.SavedContact ByteArray) :=
        #[ { status := .requested, key := bob.key, request := text "resent", nospam := bob.nospam }
         , { status := .added, key := carol.key, request := text "added-req", nospam := carol.nospam } ]
      let p' := { p with messaging := { p.messaging with contacts := pending } }
      match Save.decode? secretCodec (Save.encode secretCodec p') with
      | some dp =>
        let (node1, out1) := startFromProfile {} settled.clock 9020 dp
        ((settled.replaceUser 1 node1 out1).feedIo 1 (.bootstrap info)).run 30000
      | none => settled
    | _, _ => settled
  -- Full round-trip (contacts + 2-peer conference + 2-member group), disabled layers, and stop.
  let bClk := both.clock
  let bothCheck := (both.user? 1).bind fun node1 => do
    let savedBefore := node1.save bClk.unix
    let (stopped, stopOut) := node1.stop bClk (FakeCrypto.entropyOfNat 9030)
    let savedAfter := stopped.save bClk.unix
    let stoppedRawGrp := Save.Group.exportSaved secretCodec stopped.keys savedAfter.group
    let prof1 ← toProfile? node1 bClk.unix
    let c1 ← prof1.conference.chats[0]?
    let g1 ← prof1.group.chats[0]?
    let dec1 ← Save.decode? secretCodec (Save.encode secretCodec prof1)
    let cd ← dec1.conference.chats[0]?
    let (reloaded, _) := startFromProfile {} bClk 9031 dec1
    let c2 ← (reloaded.save bClk.unix).conference.chats[0]?
    let relPeers := (reloaded.callConference bClk (FakeCrypto.entropyOfNat 9032)
      (.peers c1.id)).1
    let relGrpInfo := (reloaded.callGroup bClk (FakeCrypto.entropyOfNat 9033)
      (.info g1.chatKey.signing)).1
    let relContacts := (reloaded.callMessaging bClk (FakeCrypto.entropyOfNat 9034) .contacts).1
    -- Reload with conferences and groups disabled.
    let (dis, _) := startFromProfile { conferences := false, groups := false } bClk 9035 dec1
    let eConf := (dis.callConference bClk (FakeCrypto.entropyOfNat 9036) (.create .text)).1
    let eConfSend := (dis.callConference bClk (FakeCrypto.entropyOfNat 9037)
      (.sendMessage c1.id false (text "x"))).1
    let disConfs := (dis.callConference bClk (FakeCrypto.entropyOfNat 9038) .list).1
    let disTitle := (dis.callConference bClk (FakeCrypto.entropyOfNat 9039) (.title c1.id)).1
    let eGrp := (dis.callGroup bClk (FakeCrypto.entropyOfNat 9040)
      (.create .closed (text "g") (text "n"))).1
    let disGrps := (dis.callGroup bClk (FakeCrypto.entropyOfNat 9041) .list).1
    let disGrpInfo := (dis.callGroup bClk (FakeCrypto.entropyOfNat 9042)
      (.info g1.chatKey.signing)).1
    let profDis ← toProfile? dis bClk.unix
    let decDis ← Save.decode? secretCodec (Save.encode secretCodec profDis)
    let cDis ← decDis.conference.chats[0]?
    let (reEnabled, _) := startFromProfile {} bClk 9043 decDis
    let reConfs := (reEnabled.callConference bClk (FakeCrypto.entropyOfNat 9044) .list).1
    let reGrps := (reEnabled.callGroup bClk (FakeCrypto.entropyOfNat 9045) .list).1
    some
      ( !stopOut.io.isEmpty
      , (savedBefore.conference.chats.map (·.id) == savedAfter.conference.chats.map (·.id))
          && (savedBefore.group.chats.map (·.chatKey.signing) == savedAfter.group.chats.map (·.chatKey.signing))
          && savedAfter.conference.chats.size == 1
          && savedAfter.group.chats.size == 1
          && stoppedRawGrp.chats.size == 1
      , reloaded.identityPublic == node1.identityPublic
          && relContacts.size == 1
          && c1.peers.size == 1
          && c2.peers.size == 1
          && relPeers.toList.map (·.isSelf) == [true]
          && (cd.messageSequence, cd.unreliableSequence) == (c1.messageSequence, c1.unreliableSequence)
          && (c2.messageSequence, c2.unreliableSequence) == (c1.messageSequence + 65536, c1.unreliableSequence + 8192)
          && relGrpInfo.map (fun i => (i.name, i.role)) == some (text "club", .founder)
      , eConf == .error .unknown
          && eConfSend == .error .unknown
          && disConfs.isEmpty
          && disTitle.isNone
          && eGrp == .error .unknownGroup
          && disGrps.isEmpty
          && disGrpInfo.isNone
      , (cDis.messageSequence, cDis.unreliableSequence) == (c1.messageSequence, c1.unreliableSequence)
          && reConfs == #[c1.id]
          && reGrps == #[g1.chatKey.signing] )
  [ equal "restored: identityPublic and nospam"
      (restored.map fun (node, _) => (node.identityPublic, qMsg node .nospam))
      (some (wantPub, ns))
  , equal "restored: name, statusMessage, and userStatus"
      (restored.map fun (node, _) =>
        (qMsg node .name, qMsg node .statusMessage, qMsg node .userStatus))
      (some (text "alice", text "testing", .away))
  , equal "restored: confirmed, added, and requested contacts"
      restoredContacts
      (some
        [ some (.offline, text "bob", some (UnixTime.ofSeconds 1699999999))
        , some (.added, .empty, none)
        , some (.added, .empty, none) ])
  , equal "restored: pending contact requests are resent"
      ((resentNet.eventsOf 2).contains "request resent",
       (resentNet.eventsOf 3).contains "request added-req",
       resentNet.exhausted)
      (true, true, false)
  , equal "restored: startup connects to saved relays"
      connects (some (savedRelays.map (·.addr)))
  , equal "restored: overlay keeps saved nodes"
      (restored.map fun (node, _) => (node.save clk.unix).overlay.nodes.size)
      (some savedNodes.size)
  , equal "restored: rendezvous keeps saved circuit nodes"
      (restored.map fun (node, _) => (node.save clk.unix).rendezvous.circuitNodes.size)
      (some savedCircuits.size)
  , equal "restored: conference cycle, single offset, others, and unreadSection"
      confCycle
      (some (1, some (text "room"), [true], (65536, 8192), (65536, 8192),
        (131072, 16384), others, some badGroupSection))
  , equal "restored: re-save preserves profile fields and counts"
      resaved
      (some (ns, text "alice", text "testing", .away, wantResavedContacts, others, 3, 2))
  , equal "stop and full round-trip with disabled layers"
      bothCheck (some (true, true, true, true, true)) ]

/-- Verify `clientWindow` backpressure holds back reliable packets in order and
keeps the underlying session alive past the 32-second ping timeout. -/
private def backpressureScenario : Network × List Check :=
  let bp0 := (networkWith #[] (fun i => if i == 2 then 0 else 1_000_000) (count := 8)).run 30000
  let p1 := address bp0 1
  let p2 := address bp0 2
  let bpPair := ((bp0.msg_ 1 (.addContactNoRequest p2.key)).msg_ 2
    (.addContactNoRequest p1.key)).run 30000
  let bpSent := bpPair
    |>.msg_ 1 (.sendMessage p2.key false (text "m1"))
    |>.msg_ 1 (.sendMessage p2.key false (text "m2"))
    |>.msg_ 1 (.sendMessage p2.key false (text "m3"))
    |>.run 40000
  let msgsOf (n : Network) := (n.eventsOf 2).filter (·.startsWith "message ")
  let totalEvs (n : Network) := (n.events.filter (·.1 == 2)).size
  let debt := ((bpSent.user? 2).map fun u => (-u.clientWindow).toNat).getD 0
  let bpRepaid := (bpSent.stepUser 2 (.clientTook debt)).deliver 50
  let bpOne := (bpRepaid.stepUser 2 (.clientTook 1)).deliver 50
  let bpDrained := ((List.range 20).foldl (init := bpOne) fun n _ =>
    (n.stepUser 2 (.clientTook 1)).deliver 50).run 1000
  let totalCredits := debt + 1 + 20
  let checks :=
    [ equal "backpressure holds messages and sets waiting"
        ((bpSent.user? 2).map (fun u => (u.buffered, u.clientWindow)), msgsOf bpSent)
        (some (true, -((totalEvs bpSent : Nat) : Int)), [])
    , equal "backpressure keeps session alive past ping timeout"
        (contactState bpSent 1 p2.key, (bpSent.eventsOf 1).contains "conn none")
        (some (.online .udp), false)
    , equal "clientTook fills the negative window before draining"
        ((bpRepaid.user? 2).map (fun u => (u.buffered, u.clientWindow)),
         bpRepaid.eventsOf 2)
        (some (true, 0), [])
    , equal "clientTook 1 drains incrementally"
        ((bpOne.user? 2).map (fun u => (u.buffered, u.clientWindow)),
         bpOne.eventsOf 2, msgsOf bpOne)
        (some (true, 0), ["conn udp"], [])
    , equal "clientTook drains held messages in order"
        ((bpDrained.user? 2).map (fun u => (u.buffered, u.clientWindow + ((totalEvs bpDrained : Nat) : Int))),
         msgsOf bpDrained, contactState bpDrained 2 p1.key)
        (some (false, (totalCredits : Int)), ["message m1", "message m2", "message m3"],
         some (.online .udp)) ]
  (bpDrained, checks)

def main : IO UInt32 :=
  let fresh := networkWith #[] (count := 8)
  let settled := fresh.run 30000
  -- Contact pairs (1, 2) and (2, 3), then a conference on peer 1.
  let named := (settled.msg_ 1 (.setName (text "alice"))).msg_ 2 (.setName (text "bob"))
  let known := befriendPair (befriendPair named 1 2) 2 3
  let started0 := known.conference_ 1 (.create .text)
  let started := started0.conference_ 1 (.setTitle (room started0 1) (text "room"))
  let alone := started.run 1000
  let aloneLater := alone.run 10000
  let aloneConfWakes :=
    match alone.user? 1, aloneLater.user? 1 with
    | some a, some b => b.metrics.wakeupCount .conference - a.metrics.wakeupCount .conference
    | _, _ => 999
  let invited := (started.conference_ 1 (.invite (room started 1) (address known 2).key)).run 2000
  let joined := (joinInvite invited 2).run 3000
  let talked := (joined.conference_ 1 (.sendMessage (room joined 1) false (text "hello all"))).run 1000
  -- Invite peer 3 through peer 2; peer 3 is not a contact of peer 1.
  let invited3 := (talked.conference_ 2 (.invite (room talked 2) (address known 3).key)).run 2000
  let three := (joinInvite invited3 3).run 30000
  let heard := (three.conference_ 3 (.sendMessage (room three 3) true (text "waves"))).run 2000
  let left := (heard.conference_ 2 (.leave (room heard 2) true)).run 5000
  let direct := (left.conference_ 3 (.sendMessage (room left 3) false (text "still here"))).run 2000
  let (strangerRes, stranger0) :=
    started.callConference 1 (.invite (room started 1) (address known 3).key)
  let strangerInvite := stranger0.run 2000
  -- Combined conference and group node for stop and save round-trip checks.
  let both0 := joined.group_ 1 (.create .closed (text "club") (text "alice"))
  let bothInv := (both0.group_ 1 (.invite (club both0 1) (address known 2).key)).run 2000
  let both := (acceptGroup bothInv 2 "bob").run 5000
  -- Private group: peer 1 invites peer 2, then peer 2 invites peer 3.
  let founded := known.group_ 1 (.create .closed (text "club") (text "alice"))
  let (privSame, _) := founded.callGroup 1 (.setPrivacy (club founded 1) .closed)
  let (privChanged, _) := founded.callGroup 1 (.setPrivacy (club founded 1) .open_)
  let (soloLeave, _) := founded.callGroup 1 (.leave (club founded 1) .empty)
  let groupInvited := (founded.group_ 1 (.invite (club founded 1) (address known 2).key)).run 2000
  let inGroup := (acceptGroup groupInvited 2 "bob").run 5000
  let groupThree := (acceptGroup
    ((inGroup.group_ 2 (.invite (club inGroup 2) (address known 3).key)).run 2000) 3
    "carol").run 8000
  let groupTalk := (groupThree.group_ 3 (.sendMessage (club groupThree 3) false (text "hi club"))).run 2000
  let (leaveRes, groupLeft0) := groupTalk.callGroup 2 (.leave (club groupTalk 2) (text "bye"))
  let groupLeft := groupLeft0.run 3000
  let leftRemoved :=
    match leaveRes with
    | some (.ok r) => r.removed || (groupEvents groupLeft 2).contains "group removed"
    | _ => false
  -- Public group discovery: peer 4 has no contacts and joins using only the key.
  let openFounded := (settled.group_ 1 (.create .open_ (text "open") (text "alice"))).run 20000
  let openKey := (openFounded.queryGroup 1 .list).bind (·[0]?)
  -- Direct 0x87 query to peer 1 returns its local GroupAnnounce while open and
  -- clears it after switching to closed.
  let queryOwnAnnounce (net : Network) (chatId : Group.GroupId ByteArray) : Option (Array (GroupAnnounce ByteArray)) := do
    let node1 ← net.user? 1
    let (askerId, e) := (FakeCrypto.entropyOfNat 8801).secretKey (role := .identity)
    let (askerData, e) := e.secretKey (role := .data)
    let (askerMem, e) := e.secretKey (role := .member)
    let shared ← askerId.shared node1.nodePublic
    let askerAnn : PublicAnnounce ByteArray :=
      ⟨chatId, { key := askerMem.publicKey, addr := some (host 99) }⟩
    let query : AnnounceQuery ByteArray :=
      ⟨Tag32.zero, askerId.publicKey, askerData.publicKey, 777, Wire.encode askerAnn⟩
    let (nonce, sealed, _) := shared.sealFresh query e
    let req : AnnounceRequest ByteArray := ⟨nonce, askerId.publicKey, sealed⟩
    let retPath : Return ByteArray 3 :=
      ⟨⟨Array.replicate (returnSize * 3) 5⟩, by simp [WireBytes.size, ByteArray.size, returnSize, macSize]⟩
    let wire : ByteArray := Wire.encode (OnionArrival.mk (.announce .current req) retPath)
    let (_, out) := node1.step net.clock (FakeCrypto.entropyOfNat 8802)
      (.io (.datagram (host 98) wire))
    let raw ← out.io.findSome? fun | .send _ d => some d | _ => none
    let pkt : OnionPacket ByteArray ← Wire.decode raw
    match pkt with
    | .response3 resp =>
      match (Wire.decode resp.data : Option (OnionDelivery ByteArray)) with
      | some (.announce r) =>
        let ans ← r.payload.open shared r.nonce
        (GroupAnnounce.listCodec.decode ans.extra).map (·.items)
      | _ => none
    | _ => none
  let ownAnnWhenOpen := openKey.bind (queryOwnAnnounce openFounded)
  let openClosed := match openKey with
    | some k => openFounded.group_ 1 (.setPrivacy k .closed)
    | none => openFounded
  let ownAnnWhenClosed := openKey.bind (queryOwnAnnounce openClosed)
  let openJoined := match openKey with
    | some key => (openFounded.group_ 4 (.join key (text "dave") .empty)).run 60000
    | none => openFounded
  -- TCP-only and mixed UDP/TCP connections via peer 0's relay server.
  let relayed := befriend (networkWith #[3, 4] (count := 8)) 3 4
  let mixed := befriend (networkWith #[3] (count := 8)) 3 1
  let mixedBack := befriend (networkWith #[3] (count := 8)) 1 3
  -- Direct friendship, profile, messages, receipts, and deletion.
  let alice := address settled 1
  let bob := address settled 2
  let requested := (settled.msg_ 1 (.addContact bob (text "hi, it's alice"))).run 30000
  let paired := (requested.msg_ 2 (.addContactNoRequest alice.key)).run 30000
  let renamed := (paired.msg_ 1 (.setName (text "alice"))).run 1000
  let chatting := (renamed.msg_ 1 (.sendMessage bob.key false (text "hello"))).run 1000
  -- Idle wake-up count over 10 seconds with one online UDP contact.
  let idleStart := chatting.run 2000
  let idleEnd := idleStart.run 10000
  let (idlePeerWakes, idleMsgWakes) :=
    match idleStart.user? 1, idleEnd.user? 1 with
    | some a, some b =>
      ( b.metrics.wakeupCount .session - a.metrics.wakeupCount .session
      , b.metrics.wakeupCount .messaging - a.metrics.wakeupCount .messaging )
    | _, _ => (999, 999)
  -- A single 0x1b contact message must not trigger an overlay-to-group event.
  let ovGrpBefore := ((idleStart.user? 2).map (·.metrics.eventCount .overlay .group)).getD 0
  let in1bBefore := ((idleStart.user? 2).bind fun u =>
    u.metrics.datagramsIn[(0x1b : UInt8)]?.map (·.packets)).getD 0
  let msgOnly := (idleStart.msg_ 1 (.sendMessage bob.key false (text "ping-1b"))).deliver 50
  let ovGrpAfter := ((msgOnly.user? 2).map (·.metrics.eventCount .overlay .group)).getD 0
  let in1bAfter := ((msgOnly.user? 2).bind fun u =>
    u.metrics.datagramsIn[(0x1b : UInt8)]?.map (·.packets)).getD 0
  let metricsOk := match chatting.user? 1 with
    | some u =>
      let m := u.metrics
      !m.calls.isEmpty && !m.events.isEmpty && !m.wakeups.isEmpty
        && !m.datagramsIn.isEmpty && !m.datagramsOut.isEmpty
        && m.callCount .client .api > 0
        && m.callCount .messaging .session > 0
        && m.eventCount .session .messaging > 0
    | none => false
  let more := chatting
    |>.msg_ 2 (.sendMessage alice.key true (text "waves"))
    |>.msg_ 2 (.setUserStatus .busy)
    |>.msg_ 2 (.setTyping alice.key true)
    |>.run 1000
  let deleted := (more.msg_ 1 (.deleteContact bob.key)).run 2000
  let wrong := (settled.msg_ 1 (.addContact { bob with nospam := Bytes.zero 4 } (text "spam"))).run 30000
  let id := alice.toBytes
  let addErrors :=
    ( paired.queryMessaging 1 (.addContact bob (text "again"))
    , paired.queryMessaging 1 (.addContact alice (text "me"))
    , paired.queryMessaging 1 (.addContact ⟨⟨default⟩, default⟩ .empty) )
  let (bpDrained, bpChecks) := backpressureScenario
  let snapshots : List (String × Network) :=
    [ ("settled", settled), ("contacts", known), ("conference of one", alone)
    , ("conference", joined), ("conference of three", three), ("conference left", direct)
    , ("both", both), ("group invited", groupInvited), ("group", inGroup)
    , ("group of three", groupThree), ("group left", groupLeft), ("open group", openJoined)
    , ("relayed", relayed), ("mixed", mixed), ("mixedBack", mixedBack)
    , ("idle", idleEnd), ("deleted", deleted), ("backpressure", bpDrained) ]
  let coreChecks : List Check :=
    [ holds "network has at least 5 peers" (settled.peers.size ≥ 5)
    , equal "no simulation exhausted wake or delivery fuel"
        (snapshots.filterMap fun (name, n) => if n.exhausted then some name else none) []
    , equal "Tox ID size" id.size 38
    , equal "Tox ID round trip" (Messaging.Address.ofBytes? id) (some alice)
    , equal "Tox ID with a wrong checksum" (Messaging.Address.ofBytes? (flipByte id 37)) none
    , equal "Tox ID with a wrong byte" (Messaging.Address.ofBytes? (flipByte id 3)) none
    , equal "Tox ID too short" (Messaging.Address.ofBytes? (id.extract 0 37)) none
    , equal "selfConnection starts none and reports udp"
        (selfConnectionOf fresh 1, settled.selfEventsOf 1, selfConnectionOf settled 1)
        (none, ["self udp"], some .udp)
    , holds "a conference of one does not spin"
        (((alone.user? 1).bind (·.latest)).all (alone.now < ·) && aloneConfWakes == 0)
    , equal "no peer spins on immediate re-wake"
        (snapshots.flatMap fun (name, n) => (restless n).map (s!"{name}: " ++ ·)) []
    , holds s!"idle peer wake-ups stay low over 10 s (got {idlePeerWakes})"
        (idlePeerWakes ≤ 15 && idleMsgWakes == 0)
    , holds "metrics counters are populated" metricsOk
    , equal "every reported size stays within its limit"
        (snapshots.flatMap fun (name, n) => (oversized n).map (s!"{name}: " ++ ·)) []
    , equal "0x1b contact message skips overlay-to-group events"
        (decide (in1bAfter > in1bBefore), (msgOnly.eventsOf 2).getLast?, ovGrpAfter - ovGrpBefore)
        (true, some "message ping-1b", 0)
    , equal "a contact gets our conference invite" (conferenceEvents invited 2) ["conference invite"]
    , equal "nobody else can be invited"
        (strangerRes, conferenceEvents strangerInvite 3) (some (.error .contactNotOnline), [])
    , holds "joiner connects and hears the title"
        ((conferenceEvents joined 2).contains "conference connected"
          && (conferenceEvents joined 2).contains "conference title room")
    , equal "both see two members" (peerCount joined 1, peerCount joined 2) (2, 2)
    , equal "members know each other's names"
        (otherNames joined 1, otherNames joined 2) (["bob"], ["alice"])
    , equal "a message reaches the other member"
        ((conferenceEvents talked 2).getLast?) (some "conference message hello all")
    , holds "and comes back to the sender"
        ((conferenceEvents talked 1).contains "conference message hello all")
    , equal "a contact of a member joins: all see three members"
        (peerCount three 1, peerCount three 2, peerCount three 3) (3, 3, 3)
    , holds "non-contact conference members hear each other"
        ((conferenceEvents heard 1).contains "conference action waves")
    , equal "a member that left is gone" (peerCount left 1, peerCount left 3) (2, 2)
    , holds "remaining conference members still hear each other"
        ((conferenceEvents direct 1).contains "conference message still here")
    , equal "group setPrivacy and solo leave return values"
        (privSame, privChanged,
         soloLeave.bind fun | .ok r => some (r.removed, r.exited.size) | .error _ => none)
        (some (.ok false), some (.ok true), some (true, 0))
    , equal "a contact gets our group invite" (groupEvents groupInvited 2) ["group invite club"]
    , holds "and joins the group" ((groupEvents inGroup 2).contains "group joined")
    , equal "both group members see each other" (groupSize inGroup 1, groupSize inGroup 2) (2, 2)
    , equal "a member's contact meets the founder"
        (groupSize groupThree 1, groupSize groupThree 2, groupSize groupThree 3) (3, 3, 3)
    , holds "and speaks to the founder" ((groupEvents groupTalk 1).contains "group message hi club")
    , holds "leaving member is removed and count drops"
        (leftRemoved && groupSize groupLeft 2 == 0 && groupSize groupLeft 1 == 2)
    , holds "remaining members hear the goodbye"
        ((groupEvents groupLeft 3).contains "group exit bob bye")
    , holds "a stranger joins an open group by key"
        ((groupEvents openJoined 4).contains "group joined")
    , equal "own group announce is served by local OnionRouter when open and cleared when closed"
        (ownAnnWhenOpen.map (·.size), ownAnnWhenClosed.map (·.size)) (some 1, some 0)
    , equal "open group shows both members" (groupSize openJoined 1, groupSize openJoined 4) (2, 2)
    , equal "TCP-only node reports self tcp"
        (relayed.selfEventsOf 3, selfConnectionOf relayed 3) (["self tcp"], some .tcp)
    , equal "two TCP-only peers talk and report contact tcp"
        ((relayed.eventsOf 4).getLast?,
         contactState relayed 3 (address relayed 4).key,
         contactState relayed 4 (address relayed 3).key,
         (relayed.eventsOf 3).contains "conn tcp")
        (some "message hello", some (.online .tcp), some (.online .tcp), true)
    , equal "TCP-only peer talks to UDP peer and both report contact tcp"
        ((mixed.eventsOf 1).getLast?,
         selfConnectionOf mixed 3, selfConnectionOf mixed 1,
         contactState mixed 3 (address mixed 1).key,
         contactState mixed 1 (address mixed 3).key)
        (some "message hello", some .tcp, some .udp, some (.online .tcp), some (.online .tcp))
    , equal "UDP peer talks to TCP-only peer"
        ((mixedBack.eventsOf 3).getLast?, contactState mixedBack 3 (address mixedBack 1).key)
        (some "message hello", some (.online .tcp))
    , equal "contact request arrives once" (requested.eventsOf 2) ["request hi, it's alice"]
    , equal "no request with a wrong nospam" (wrong.eventsOf 2) []
    , equal "both online over udp after request is accepted"
        ((paired.eventsOf 1).contains "conn udp", (paired.eventsOf 2).contains "conn udp")
        (true, true)
    , equal "contact state is online udp" (contactState paired 1 bob.key) (some (.online .udp))
    , equal "name arrives" ((renamed.eventsOf 2).getLast?) (some "name alice")
    , equal "message arrives" ((chatting.eventsOf 2).getLast?) (some "message hello")
    , equal "receipt for the message" ((chatting.eventsOf 1).getLast?) (some "receipt 1")
    , equal "initial profile events when a contact comes online"
        ((paired.eventsOf 2).drop 1)
        ["conn udp", "name ", "status message ", "status 0", "typing false"]
    , equal "action, status, and typing arrive"
        ((more.eventsOf 1).reverse.take 3 |>.reverse)
        ["action waves", "status 2", "typing true"]
    , equal "a deleted contact is gone" (contactState deleted 1 bob.key) none
    , equal "the deleted contact sees conn none and offline state"
        ((deleted.eventsOf 2).getLast?, contactState deleted 2 alice.key)
        (some "conn none", some .offline)
    , equal "no peer connection left to a deleted contact"
        ((deleted.user? 1).bind fun node =>
          (node.sizes.find? (·.name == "session.peers")).map (·.count))
        (some 0)
    , equal "errors when adding" addErrors
        (some (.error .alreadySent), some (.error .ownKey), some (.error .noMessage)) ]
  run (coreChecks ++ saveAndStopChecks settled both ++ bpChecks)
