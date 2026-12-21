import Std.Data.TreeMap
import Test.Check
import Test.FakeCrypto
import Tox.Messaging.Layer

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Messaging Test
open scoped Test.FakeCrypto

local instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

private abbrev IdKey := PublicKey ByteArray .identity
private abbrev NodeId := PublicKey ByteArray .node
private abbrev MState := Messaging.State ByteArray
private abbrev MEvent := Messaging.Event ByteArray

private def mkBytes (n : Nat) (b : UInt8) : Bytes n :=
  ⟨⟨Array.replicate n b⟩, by simp [ByteArray.size]⟩

private def mkId (b : UInt8) : IdKey := ⟨Fixed.ofConcrete (mkBytes 32 b)⟩
private def mkIdWithLast (fill last : UInt8) : IdKey :=
  ⟨Fixed.ofConcrete ⟨⟨(Array.replicate 31 fill).push last⟩, by simp [ByteArray.size]⟩⟩
private def mkDht (b : UInt8) : NodeId := ⟨Fixed.ofConcrete (mkBytes 32 b)⟩
private def mkNospam (b : UInt8) : Nospam := mkBytes 4 b
private def rep (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

private def selfId : IdKey := mkId 1
private def selfNode : NodeId := mkDht 2
private def alice : IdKey := mkId 10
private def bob : IdKey := mkId 11
private def carol : IdKey := mkId 12
private def dave : IdKey := mkId 13
private def peerNode : NodeId := mkDht 99
private def myNospam : Nospam := mkNospam 0xaa
private def fileHash : Bytes 32 := mkBytes 32 0x55
private def ep1 : Session.Epoch := ⟨1⟩
private def ep2 : Session.Epoch := ⟨2⟩

private def sessInfo (ep : Session.Epoch) (lastRoute : Transport := .udp) :
    Session.SessionInfo ByteArray :=
  { epoch := ep, handshake := .classic, node := peerNode, lastRoute }

private def sampleAddr : SocketAddr := ⟨.v4 (mkBytes 4 9), 33445⟩

private structure SentReliable where
  key : IdKey
  priority : Session.Priority
  type : UInt8
  payload : ByteArray
  packetNumber : UInt32
  deriving DecidableEq, Repr

private structure SentUnreliable where
  key : IdKey
  type : UInt8
  payload : ByteArray
  deriving DecidableEq, Repr

private structure SentData where
  key : IdKey
  id : UInt8
  payload : ByteArray
  deriving DecidableEq, Repr

private structure FakePeer where
  nextPacket : UInt32 := 1
  useReply : Std.TreeMap IdKey (Session.Connection ByteArray) := {}
  refuseSend : Option Session.Refused := none
  allowSends : Option Nat := none
  refusePaced : Option Session.Refused := none
  refuseUnreliable : Option Session.Refused := none
  dataReply : Except Session.Refused Nat := .ok 1
  windowValue : Nat := 10
  consumeWindowOnPaced : Bool := true
  selfConnectionOf : Option Transport := none
  addrs : Std.TreeMap IdKey SocketAddr := {}
  used : Array (Session.UserTag × IdKey × Option NodeId) := #[]
  released : Array (Session.UserTag × IdKey) := #[]
  addrQueries : Array IdKey := #[]
  windowQueries : Nat := 0
  sent : Array SentReliable := #[]
  unreliable : Array SentUnreliable := #[]
  dataSent : Array SentData := #[]

private def runFakePeer {γ : Type} (op : Session.Op ByteArray γ) (p : FakePeer)
    (ctx : StepCtx ByteArray FakeCrypto.Secret) :
    γ × FakePeer × StepCtx ByteArray FakeCrypto.Secret :=
  match op with
  | .use tag key node =>
    let conn := p.useReply[key]?.getD { session := none, dataReady := false }
    (conn, { p with used := p.used.push (tag, key, node) }, ctx)
  | .release tag key =>
    (true, { p with released := p.released.push (tag, key) }, ctx)
  | .send key priority kind payload =>
    let refused := match priority with
      | .paced => p.refusePaced <|> p.refuseSend
      | .unpaced => p.refuseSend
    let (refused, allowSends) := match refused, p.allowSends with
      | some r, a => (some r, a)
      | none, some 0 => (some .windowFull, some 0)
      | none, some (n + 1) => (none, some n)
      | none, none => (none, none)
    match refused with
    | some r => (.error r, p, ctx)
    | none =>
      let num := p.nextPacket
      let windowValue :=
        if priority == .paced && p.consumeWindowOnPaced then p.windowValue - 1 else p.windowValue
      let rec_ : SentReliable := { key, priority, type := kind, payload, packetNumber := num }
      (.ok num, { p with nextPacket := num + 1, windowValue, allowSends, sent := p.sent.push rec_ }, ctx)
  | .sendUnreliable key kind payload =>
    match p.refuseUnreliable with
    | some r => (.error r, p, ctx)
    | none => (.ok (), { p with unreliable := p.unreliable.push { key, type := kind, payload } }, ctx)
  | .window _ => (p.windowValue, { p with windowQueries := p.windowQueries + 1 }, ctx)
  | .nodeId _ => (some peerNode, p, ctx)
  | .addr key => (p.addrs[key]?, { p with addrQueries := p.addrQueries.push key }, ctx)
  | .selfKeys => ((selfId, selfNode), p, ctx)
  | .selfConnection => (p.selfConnectionOf, p, ctx)
  | .sendData key id payload =>
    let p' := { p with dataSent := p.dataSent.push { key, id, payload } }
    (p.dataReply, p', ctx)

private structure Harness where
  st : MState
  peer : FakePeer
  ctx : StepCtx ByteArray FakeCrypto.Secret
  events : Array MEvent := #[]
  fireViolations : Nat := 0

private def ml : Layer ByteArray FakeCrypto.Secret (Messaging.interface ByteArray)
    (Session.interface ByteArray) MState (Messaging.Saved ByteArray) :=
  Messaging.layer ByteArray FakeCrypto.Secret

private def mkCtx (nowSec : Nat := 100) (unixSec : Nat := 1700000000)
    (clientWindow : Nat := 1000) : StepCtx ByteArray FakeCrypto.Secret :=
  { clock := { now := Time.ofSeconds nowSec, unix := UnixTime.ofSeconds unixSec }
    entropy := FakeCrypto.entropyOfNat 42
    keys := KeyRing.empty
    clientWindow }

private def boot (saved : Messaging.Saved ByteArray := { nospam := myNospam })
    (peer : FakePeer := {}) (ctx := mkCtx) : Harness :=
  let (st, (), peer', ctx', _) :=
    Handler.run runFakePeer (Messaging.init selfId selfNode saved) () peer ctx
  { st, peer := peer', ctx := ctx' }

namespace Harness

private def clear (h : Harness) : Harness :=
  { h with
    events := #[]
    peer := { h.peer with sent := #[], unreliable := #[], dataSent := #[] } }

private def atTime (h : Harness) (t : Time) : Harness :=
  { h with ctx := { h.ctx with clock := { h.ctx.clock with now := t } } }

private def atUnix (h : Harness) (u : Nat) : Harness :=
  { h with ctx := { h.ctx with clock := { h.ctx.clock with unix := UnixTime.ofSeconds u } } }

private def withClientWindow (h : Harness) (n : Nat) : Harness :=
  { h with ctx := { h.ctx with clientWindow := n } }

private def withPeer (h : Harness) (f : FakePeer → FakePeer) : Harness :=
  { h with peer := f h.peer }

private def call (h : Harness) (op : Messaging.ClientOp ByteArray α) : α × Harness :=
  let (a, st, peer, ctx, _) := Handler.run runFakePeer (ml.call (Sum.inl op)) h.st h.peer h.ctx
  (a, { h with st, peer, ctx })

private def call_ (h : Harness) (op : Messaging.ClientOp ByteArray α) : Harness :=
  (h.call op).2

private def callInternal (h : Harness) (op : Messaging.InternalOp ByteArray α) : α × Harness :=
  let (a, st, peer, ctx, _) := Handler.run runFakePeer (ml.call (Sum.inr op)) h.st h.peer h.ctx
  (a, { h with st, peer, ctx })

private def callInternal_ (h : Harness) (op : Messaging.InternalOp ByteArray α) : Harness :=
  (h.callInternal op).2

private def hear (h : Harness) (ev : Session.Event ByteArray) : Harness :=
  let ((), st, peer, ctx, evs) := Handler.run runFakePeer (ml.handleEvent ev) h.st h.peer h.ctx
  { h with st, peer, ctx, events := h.events.append evs }

private def wakeChecked (h : Harness) : Harness :=
  let ((), st, peer, ctx, evs) :=
    Handler.run runFakePeer ml.handleTimer h.st h.peer { h.ctx with logs := #[] }
  let now := ctx.clock.now
  let earlyBad := if (ml.earliest st).any (· ≤ now) then 1 else 0
  { h with
    st, peer, ctx
    events := h.events.append evs
    fireViolations := h.fireViolations + (errors ctx).size + earlyBad }

private def wakeAt (h : Harness) (t : Time) : Harness :=
  (h.atTime t).wakeChecked

private def drain (h : Harness) : Harness :=
  let ((), st, peer, ctx, evs) := Handler.run runFakePeer ml.drain h.st h.peer h.ctx
  { h with st, peer, ctx, events := h.events.append evs }

private def stop (h : Harness) : Harness :=
  let ((), st, peer, ctx, _) := Handler.run runFakePeer ml.stop h.st h.peer h.ctx
  { h with st, peer, ctx }

private def sentKinds (h : Harness) : List UInt8 :=
  h.peer.sent.toList.map (·.type)

private def chunkReqs (h : Harness) : List (FileId × UInt64 × Nat) :=
  h.events.toList.filterMap fun
    | .client (.fileChunkRequest _ fid pos len) => some (fid, pos, len)
    | _ => none

private def fileDatas (h : Harness) : List (FileId × UInt64 × Nat) :=
  h.events.toList.filterMap fun
    | .client (.fileData _ fid pos d) => some (fid, pos, d.size)
    | _ => none

private def receipts (h : Harness) : List UInt32 :=
  h.events.toList.filterMap fun
    | .client (.readReceipt _ id) => some id
    | _ => none

private def conns (h : Harness) : List (Option Transport) :=
  h.events.toList.filterMap fun
    | .client (.contactConnection _ r) => some r
    | _ => none

private def onlineWith (key : IdKey := alice) (route : Transport := .udp) : Harness :=
  let h := boot
  let h := h.call_ (.addContactNoRequest key)
  let h := h.hear (.up key (sessInfo ep1 route))
  let h := h.hear (.reliable key ep1 dataOnline .empty)
  h.clear

end Harness

private def flipByte (b : ByteArray) (i : Nat) : ByteArray :=
  if h : i < b.size then b.set i (b[i] ^^^ 1) h else b

private def ctrlBytes (fromReceiver : Bool) (slot : UInt8) (c : FileControl) : ByteArray :=
  (FileControlPacket.codec (β := ByteArray)).encode ⟨fromReceiver, slot, c⟩

private def offerBytes (slot : UInt8) (kind : UInt32) (size : UInt64) (name : String) : ByteArray :=
  (FileOffer.codec (β := ByteArray)).encode ⟨slot, kind, size, fileHash, name.toUTF8⟩

private def requestPayload (ns : Nospam) (msg : ByteArray) : ByteArray :=
  ns.data ++ msg

private def initChecks : List Check :=
  let saved : Messaging.Saved ByteArray :=
    { nospam := myNospam
      name := rep 140 65
      statusMessage := rep 1020 66
      userStatus := .away
      contacts :=
        #[ { status := .added, key := alice, request := .empty, nospam := mkNospam 1 }
         , { status := .requested, key := bob, request := rep 1024 67, nospam := mkNospam 2 }
         , { status := .added, key := carol, request := rep 1017 68, nospam := mkNospam 3 }
         , { status := .confirmed, key := dave, name := rep 135 69, statusMessage := "hi".toUTF8
             userStatus := .busy, lastSeen := some (UnixTime.ofSeconds 500) }
         , { status := .confirmed, key := selfId }
         , { status := .confirmed, key := dave } ] }
  let useReply := ({} : Std.TreeMap IdKey (Session.Connection ByteArray))
    |>.insert alice { session := none, dataReady := true }
    |>.insert bob { session := none, dataReady := true }
  let h := boot saved { useReply, selfConnectionOf := some .tcp }
  let snap := ml.save h.st (UnixTime.ofSeconds 999)
  let aliceSaved := snap.contacts.find? (·.key == alice)
  let bobSaved := snap.contacts.find? (·.key == bob)
  let carolSaved := snap.contacts.find? (·.key == carol)
  let daveInfo := (h.call (.contactInfo dave)).1
  let hSelf := (h.hear (.selfConnection (some .tcp))).hear (.selfConnection (some .udp))
  let hSelf := hSelf.hear (.selfConnection (some .udp))
  let addr : Messaging.Address ByteArray := ⟨selfId, myNospam⟩
  let addrRaw := addr.toBytes
  let (hNs, _) := (h.call_ (.setNospam (mkNospam 0xbb)), ())
  [ equal "init does not draw entropy" h.ctx.entropy.index 0
  , equal "init calls Session.use once per distinct non-self contact"
      (h.peer.used.toList.map fun (t, k, n) => (t, k, n.isNone))
      [(.messaging, alice, true), (.messaging, bob, true),
       (.messaging, carol, true), (.messaging, dave, true)]
  , equal "init keeps empty-request pending contact without sending"
      (aliceSaved.map (fun f => (f.status, f.request.size)),
       h.peer.dataSent.any (·.key == alice))
      (some (.added, 0), false)
  , equal "init cuts a request of 1024 B to what fits into a packet, and sends it when ready"
      (bobSaved.map (fun f => (f.status, f.request.size)),
       (h.peer.dataSent.find? (·.key == bob)).map (·.payload.size))
      (some (.requested, 921), some 925)
  , equal "init cuts a request of 1017 B"
      (carolSaved.map (fun f => (f.status, f.request.size)))
      (some (.added, 921))
  , equal "init clamps profile and contact name"
      ((h.call .name).1.size, (h.call .statusMessage).1.size,
       (h.call .userStatus).1, daveInfo.map (fun i => (i.name.size, i.userStatus, i.lastSeen)))
      (128, 1007, .away, some (128, .busy, some (UnixTime.ofSeconds 500)))
  , equal "selfKeys and setNospam"
      ((h.call .selfKeys).1, (h.call .nospam).1, (hNs.call .nospam).1)
      ((selfId, selfNode), myNospam, mkNospam 0xbb)
  , equal "selfConnection seeded and deduplicated"
      ((h.call .selfConnection).1,
       hSelf.events.toList.filterMap (fun | .client (.selfConnection r) => some r | _ => none),
       (hSelf.call .selfConnection).1)
      (some .tcp, [some .udp], some .udp)
  , equal "Tox ID round trip and bad checksum"
      (addrRaw.size, Messaging.Address.ofBytes? addrRaw,
       Messaging.Address.ofBytes? (flipByte addrRaw 37))
      (38, some addr, none)
  , holds "init index valid" h.st.indexValid ]

private def contactRequestChecks : List Check :=
  let h0 := boot
  let (ok921, _) := h0.call (.addContact ⟨alice, mkNospam 1⟩ (rep 921 65))
  let (e922, _) := h0.call (.addContact ⟨alice, mkNospam 1⟩ (rep 922 65))
  let (eLong, _) := h0.call (.addContact ⟨alice, mkNospam 1⟩ (rep 1017 65))
  let (eEmpty, _) := h0.call (.addContact ⟨alice, mkNospam 1⟩ .empty)
  let (eOwn, _) := h0.call (.addContact ⟨selfId, mkNospam 1⟩ "hi".toUTF8)
  let (eOwnNr, _) := h0.call (.addContactNoRequest selfId)
  -- Not ready: no send and no polling timer.
  let (okAdd, h1) := h0.call (.addContact ⟨alice, mkNospam 1⟩ "hi".toUTF8)
  let (eDup, _) := h1.call (.addContact ⟨alice, mkNospam 1⟩ "hi".toUTF8)
  let (eNewNs, h1ns) := h1.call (.addContact ⟨alice, mkNospam 2⟩ "hi".toUTF8)
  -- dataReady with notReady or 0 schedules a retry while staying added.
  let hNotReady := (h1ns.withPeer fun p => { p with dataReply := .error .notReady }).hear (.dataReady alice)
  let hZero := (h1ns.withPeer fun p => { p with dataReply := .ok 0 }).hear (.dataReady alice)
  -- dataReady succeeds with updated nospam and schedules 5 s retry.
  let hSent := h1ns.hear (.dataReady alice)
  let w1 := ml.latest hSent.st
  let hR1 := hSent.clear.wakeAt (Time.ofSeconds 105)
  let w2 := ml.latest hR1.st
  -- Advance 15 retries to verify the 1-hour cap.
  let hCap := (List.range 15).foldl (init := hR1) fun acc _ =>
    match ml.latest acc.st with
    | some t => acc.wakeAt t
    | none => acc
  let capGap := (ml.latest hCap.st).map fun t => t.since hCap.ctx.clock.now
  -- Retry returning notReady while dataReady is true backs off; unknown stops.
  let hDrop := (hR1.withPeer fun p => { p with dataReply := .error .notReady }).wakeAt (Time.ofSeconds 115)
  let hDropUnk := (hR1.withPeer fun p => { p with dataReply := .error .unknown }).wakeAt (Time.ofSeconds 115)
  -- addContact when already connected via a conference.
  let confReply := ({} : Std.TreeMap IdKey (Session.Connection ByteArray))
    |>.insert alice { session := some (sessInfo ep1 .tcp), dataReady := true }
    |>.insert bob { session := some (sessInfo ep1 .udp), dataReady := false }
  let hConf := (boot { nospam := myNospam } { useReply := confReply })
    |>.call_ (.addContact ⟨alice, mkNospam 5⟩ "yo".toUTF8)
  let hConfNr := (boot { nospam := myNospam } { useReply := confReply, refuseSend := some .windowFull })
    |>.call_ (.addContactNoRequest bob)
  let hConfNrRetry := (hConfNr.withPeer fun p => { p with refuseSend := none }).hear (.window bob ep1)
  -- Refused packet 24 and 18 on addContact retry on room.
  let hConfRef := (boot { nospam := myNospam } { useReply := confReply, refuseSend := some .windowFull })
    |>.call_ (.addContact ⟨alice, mkNospam 5⟩ "yo".toUTF8)
  let hConfRefRetry := (hConfRef.withPeer fun p => { p with refuseSend := none }).hear (.window alice ep1)
  -- Incoming contact requests and 32-entry deduplication.
  let hIn := boot
    |>.hear (.reliable alice ep1 dataContactRequest (requestPayload myNospam "from-conf".toUTF8))
    |>.hear (.reliable alice ep1 dataContactRequest (requestPayload myNospam "dup".toUTF8))
    |>.hear (.data bob 33 (requestPayload myNospam "wrong-id".toUTF8))
    |>.hear (.data bob 32 (requestPayload (mkNospam 0) "wrong-ns".toUTF8))
    |>.hear (.data bob 32 (requestPayload myNospam .empty))
    |>.hear (.data bob 32 (requestPayload myNospam (rep 1017 65)))
    |>.hear (.data bob 32 (requestPayload myNospam (rep 1016 65)))
    |>.hear (.reliable carol ep1 dataContactRequest (requestPayload myNospam (rep 1017 65)))
    |>.hear (.reliable carol ep1 dataContactRequest (requestPayload myNospam (rep 1016 65)))
  let inReqs := hIn.events.toList.filterMap fun
    | .client (.contactRequest k m) => some (k, m.size)
    | _ => none
  -- Fill 32 senders (50..81), then 82 evicts 50.
  let hRing := (List.range 33).foldl (init := boot) fun acc i =>
    acc.hear (.data (mkId (50 + i).toUInt8) 32 (requestPayload myNospam "x".toUTF8))
  let hRingAfter := hRing.clear
    |>.hear (.data (mkId 82) 32 (requestPayload myNospam "x".toUTF8))
    |>.hear (.data (mkId 50) 32 (requestPayload myNospam "x".toUTF8))
  -- deleteContact clears requestsFrom, sends 25 when connected, releases the session.
  let hDel := hIn.clear.call_ (.addContactNoRequest alice)
    |>.hear (.up alice (sessInfo ep1))
    |>.clear
  let (delOk, hDel1) := hDel.call (.deleteContact alice)
  let (delMiss, _) := hDel1.call (.deleteContact alice)
  let hDelReq := hDel1.clear.hear (.data alice 32 (requestPayload myNospam "again".toUTF8))
  -- stop does NOT send dataOffline (25).
  let hStop := (Harness.onlineWith alice).stop
  [ equal "addContact validation errors" (eLong, eEmpty, eOwn, eOwnNr, okAdd, eDup, eNewNs)
      (.error .tooLong, .error .noMessage, .error .ownKey, .error .ownKey,
       .ok (), .error .alreadySent, .error .newNospam)
  , equal "addContact accepts 921 bytes and rejects 922 bytes"
      (ok921, e922) (.ok (), .error .tooLong)
  , equal "not ready does not poll" (h1.peer.dataSent.size, ml.latest h1.st) (0, none)
  , equal "notReady and 0 reply while dataReady schedule retry"
      (ml.latest hNotReady.st, ml.latest hZero.st)
      (some (Time.ofSeconds 105), some (Time.ofSeconds 105))
  , equal "dataReady sends updated nospam and schedules 5 s"
      (hSent.peer.dataSent.toList.map (fun d => (d.id, d.payload)), w1)
      ([(32, requestPayload (mkNospam 2) "hi".toUTF8)], some (Time.ofSeconds 105))
  , equal "retry doubles timeout to 10 s" (hR1.peer.dataSent.size, w2) (1, some (Time.ofSeconds 115))
  , equal "retry timeout bounded at 1 hour and fire law holds"
      (capGap, hCap.fireViolations) (some (Duration.hours 1), 0)
  , equal "retry notReady backs off and unknown stops, obeying fire law"
      (ml.latest hDrop.st, hDrop.fireViolations, ml.latest hDropUnk.st, hDropUnk.fireViolations)
      (some (Time.ofSeconds 135), 0, none, 0)
  , equal "addContact on live session sends 24 and 18" hConf.sentKinds [24, 18]
  , equal "addContactNoRequest retries refused 24 on room"
      (hConfNr.sentKinds, hConfNrRetry.sentKinds) ([], [24])
  , equal "addContact retries refused 24 and 18 on room"
      (hConfRef.sentKinds, hConfRefRetry.sentKinds) ([], [24, 18])
  , equal "incoming contact request filtering" inReqs [(alice, 9), (bob, 1016), (carol, 1016)]
  , equal "requestsFrom ring evicts oldest after 32"
      (hRingAfter.events.toList.filterMap (fun | .client (.contactRequest k _) => some k | _ => none))
      [mkId 50]
  , equal "deleteContact sends 25, releases, and clears dedup"
      (delOk, delMiss, hDel1.sentKinds, hDel1.peer.released.toList, hDelReq.events.size)
      (true, false, [25], [(.messaging, alice)], 1)
  , equal "stop sends nothing" hStop.sentKinds [] ]

private def sessionAndProfileChecks : List Check :=
  -- Before 24, ignore messages/95/96 and non-empty 24; report lastRoute tcp on 24.
  let h0 := boot.call_ (.addContactNoRequest alice)
    |>.hear (.up alice (sessInfo ep1 .tcp))
  let hPre := h0.clear
    |>.hear (.reliable alice ep1 dataMessage "no".toUTF8)
    |>.hear (.reliable alice ep1 95 "g".toUTF8)
    |>.hear (.reliable alice ep1 96 "c".toUTF8)
    |>.hear (.reliable alice ep1 dataOnline (rep 1 0))
  let hOn := hPre.hear (.reliable alice ep1 dataOnline .empty)
  let hDupOn := hOn.clear.hear (.reliable alice ep1 dataOnline .empty)
  -- Reply 24 refused: profile waits behind 24 until room arrives.
  let hRef := (h0.clear.withPeer fun p => { p with refuseSend := some .windowFull })
    |>.hear (.reliable alice ep1 dataOnline .empty)
  let hRefFlush := (hRef.withPeer fun p => { p with refuseSend := none }).hear (.window alice ep1)
  -- Route changes and transient none retention.
  let hRoute := hOn.clear
    |>.hear (.route alice (some .tcp))
    |>.hear (.route alice (some .udp))
    |>.hear (.route alice none)
    |>.hear (.route alice (some .udp))
    |>.hear (.route alice (some .tcp))
  let retained := (hOn.hear (.route alice (some .udp)) |>.hear (.route alice none)
    |>.call (.contactInfo alice)).1.map (·.state)
  -- Profile updates: immediate send, refusal dirty flag, retry on room.
  let (eName, _) := hOn.call (.setName (rep 129 65))
  let (eSm, _) := hOn.call (.setStatusMessage (rep 1008 65))
  let hProf := (hOn.clear.withPeer fun p => { p with refuseSend := some .windowFull })
    |>.call_ (.setName "me".toUTF8)
    |>.call_ (.setStatusMessage "ok".toUTF8)
    |>.call_ (.setUserStatus .busy)
  let (typOk, hProf) := hProf.call (.setTyping alice true)
  let (typMiss, _) := hProf.call (.setTyping bob true)
  let hProfRetry := (hProf.withPeer fun p => { p with refuseSend := none }).hear (.window alice ep1)
  let hTypSame := hProfRetry.clear.call_ (.setTyping alice true)
  -- Incoming profile validation.
  let hInProf := (Harness.onlineWith alice)
    |>.hear (.reliable alice ep1 dataName (rep 129 65))
    |>.hear (.reliable alice ep1 dataName "ali".toUTF8)
    |>.hear (.reliable alice ep1 dataStatusMessage (rep 1008 65))
    |>.hear (.reliable alice ep1 dataStatusMessage "hey".toUTF8)
    |>.hear (.reliable alice ep1 dataUserStatus (.mk #[3]))
    |>.hear (.reliable alice ep1 dataUserStatus (.mk #[1, 0]))
    |>.hear (.reliable alice ep1 dataUserStatus (.mk #[2]))
    |>.hear (.reliable alice ep1 dataTyping (.mk #[0, 1]))
    |>.hear (.reliable alice ep1 dataTyping (.mk #[255]))
  let infoTyping := (hInProf.call (.contactInfo alice)).1.map fun i =>
    (i.name, i.statusMessage, i.userStatus, i.typing)
  -- Stale epoch down ignored; dataOffline (25) resets typing and stamps lastSeen, keeps session.
  let hStale := hInProf.clear.hear (.down alice ep2)
    |>.hear (.reliable alice ep2 dataMessage "stale".toUTF8)
    |>.hear (.reliable alice ep1 dataOffline (.mk #[1]))
  let hOff25 := (hStale.atUnix 1700000123).hear (.reliable alice ep1 dataOffline .empty)
  let infoOff := (hOff25.call (.contactInfo alice)).1.map fun i => (i.state, i.typing, i.lastSeen)
  let hBack := hOff25.clear.hear (.reliable alice ep1 dataOnline .empty)
  -- save stamps lastSeen for online contacts only.
  let snapOn := ml.save hBack.st (UnixTime.ofSeconds 1700000999)
  let snapOff := ml.save hOff25.st (UnixTime.ofSeconds 1700000999)
  -- New epoch up when online transitions offline first.
  let hReUp := (hBack.clear.atUnix 1700000500).hear (.up alice (sessInfo ep2 .tcp))
  -- Route update before 24 is reported on 24; noRoute refusal retries on route (some _).
  let hPreRoute := h0.clear.hear (.route alice (some .udp))
    |>.hear (.reliable alice ep1 dataOnline .empty)
  let hNoRoute := (hOn.clear.withPeer fun p => { p with refuseSend := some .noRoute })
    |>.call_ (.setName "nr".toUTF8)
  let hNoRouteRetry := (hNoRoute.withPeer fun p => { p with refuseSend := none })
    |>.hear (.route alice (some .tcp))
  -- Offline deleteContact does not send 25.
  let hDelOff := (boot.call_ (.addContactNoRequest alice)).clear.call_ (.deleteContact alice)
  -- Session.Event.window with no outgoing files does not query Session.Op.window.
  let hIdleWindow := hOn.clear.hear (.window alice ep1)
  -- addContact on online contact returns alreadySent.
  let (eAlreadyOn, _) := hOn.call (.addContact ⟨alice, mkNospam 9⟩ "hi".toUTF8)
  [ equal "up sends 24 and pre-online packets ignored" (h0.sentKinds, hPre.events.size) ([24], 0)
  , equal "online reports lastRoute tcp and sends 24 then profile"
      (hOn.conns, hOn.sentKinds, hDupOn.sentKinds)
      ([some .tcp], [24, 48, 49, 50, 51], [])
  , equal "refused reply 24 holds profile until room"
      (hRef.sentKinds, hRefFlush.sentKinds) ([], [24, 48, 49, 50, 51])
  , equal "route changes and none retention"
      (hRoute.conns, retained) ([some .udp, some .tcp], some (.online .udp))
  , equal "profile errors and dirty retry on room"
      (eName, eSm, typOk, typMiss, hProf.sentKinds, hProfRetry.sentKinds, hTypSame.sentKinds)
      (.error .tooLong, .error .tooLong, true, false, [], [48, 49, 50, 51], [])
  , equal "incoming profile validation"
      infoTyping (some ("ali".toUTF8, "hey".toUTF8, .busy, true))
  , equal "stale epoch and non-empty 25 ignored" hStale.events.size 0
  , equal "dataOffline resets typing and stamps lastSeen"
      (hOff25.conns, infoOff, hBack.conns)
      ([none], some (.offline, false, some (UnixTime.ofSeconds 1700000123)), [some .udp])
  , equal "save stamps lastSeen only for online contacts"
      ((snapOn.contacts[0]?).bind (·.lastSeen), (snapOff.contacts[0]?).bind (·.lastSeen))
      (some (UnixTime.ofSeconds 1700000999), some (UnixTime.ofSeconds 1700000123))
  , equal "new epoch up drops old online session and sends 24"
      (hReUp.conns, hReUp.sentKinds) ([none], [24])
  , equal "route before 24 and noRoute retry on route"
      (hPreRoute.conns, hNoRoute.sentKinds, hNoRouteRetry.sentKinds)
      ([some .udp], [], [48])
  , equal "offline deleteContact skips 25 and idle room skips query"
      (hDelOff.sentKinds, hDelOff.peer.released.toList, hIdleWindow.peer.windowQueries, eAlreadyOn)
      ([], [(.messaging, alice)], 0, .error .alreadySent) ]

private def messageAndPacketChecks : List Check :=
  let h := (Harness.onlineWith alice).withPeer fun p => { p with nextPacket := 0xfffffffe }
  let (eUnk, _) := h.call (.sendMessage bob false "x".toUTF8)
  let (eEmp, _) := h.call (.sendMessage alice false .empty)
  let (eBig, _) := h.call (.sendMessage alice false (rep 1373 65))
  let (m1, h) := h.call (.sendMessage alice false "one".toUTF8)
  let (m2, h) := h.call (.sendMessage alice true (rep 1372 66))
  let (m3, h) := h.call (.sendMessage alice false "three".toUTF8)
  let hWrongEp := h.clear.hear (.delivered alice ep2 1)
  let hEq := h.clear.hear (.delivered alice ep1 0xfffffffe)
  let hWrap := h.clear.hear (.delivered alice ep1 0)
  let hWrap2 := hWrap.clear.hear (.delivered alice ep1 1)
  -- Receipts cleared on down.
  let hDown := h.clear.hear (.down alice ep1)
    |>.hear (.up alice (sessInfo ep2))
    |>.hear (.reliable alice ep2 dataOnline .empty)
    |>.clear.hear (.delivered alice ep2 5)
  -- Incoming message bounds, contact packets, reserved kinds, custom packets.
  let hPkt := (Harness.onlineWith alice)
    |>.hear (.reliable alice ep1 64 .empty)
    |>.hear (.reliable alice ep1 64 (rep 1373 1))
    |>.hear (.reliable alice ep1 64 "ok".toUTF8)
    |>.hear (.reliable alice ep1 65 "act".toUTF8)
    |>.hear (.reliable alice ep1 95 "grp".toUTF8)
    |>.hear (.reliable alice ep1 96 "inv".toUTF8)
    |>.hear (.reliable alice ep1 97 "conf".toUTF8)
    |>.hear (.reliable alice ep1 98 "conf".toUTF8)
    |>.hear (.reliable alice ep1 99 "conf".toUTF8)
    |>.hear (.reliable alice ep1 100 "conf".toUTF8)
    |>.hear (.reliable alice ep1 68 "no".toUTF8)
    |>.hear (.reliable alice ep1 69 (.mk #[7, 8]))
    |>.hear (.reliable alice ep1 160 .empty)
    |>.hear (.reliable alice ep1 191 (.mk #[9]))
    |>.hear (.unreliable alice ep1 192 (.mk #[1]))
    |>.hear (.unreliable alice ep1 198 (.mk #[2]))
    |>.hear (.unreliable alice ep1 199 (.mk #[3]))
    |>.hear (.unreliable alice ep1 200 (.mk #[4]))
    |>.hear (.unreliable alice ep1 254 (.mk #[5]))
    |>.hear (.unreliable alice ep1 255 (.mk #[6]))
  let gotReliable := hPkt.events.toList.filterMap fun
    | .client (.contactReliable _ d) => some d.toList | _ => none
  let gotUnreliable := hPkt.events.toList.filterMap fun
    | .client (.contactUnreliable _ d) => some d.toList | _ => none
  let gotFp := hPkt.events.toList.filterMap fun
    | .internal (.contactPacket _ k d) => some (k, d) | _ => none
  let gotMsgs := hPkt.events.toList.filterMap fun
    | .client (.contactMessage _ a d) => some (a, d) | _ => none
  -- Outgoing custom and sendContactPacket checks.
  let hc := Harness.onlineWith alice
  let (llOk, hc1) := hc.call (.sendReliable alice (.mk #[160, 1, 2]))
  let (ll69, _) := hc.call (.sendReliable alice (.mk #[69]))
  let (llBad, _) := hc.call (.sendReliable alice (.mk #[97, 1]))
  let (llEmp, _) := hc.call (.sendReliable alice .empty)
  let (llBig, _) := hc.call (.sendReliable alice (rep 1374 160))
  let (lyOk, hc2) := hc.call (.sendUnreliable alice (.mk #[200, 3, 4]))
  let (ly199, _) := hc.call (.sendUnreliable alice (.mk #[199, 1]))
  let (ly255, _) := hc.call (.sendUnreliable alice (.mk #[255, 1]))
  let hOff := boot.call_ (.addContactNoRequest alice)
  let (fpOff, _) := hOff.callInternal (.sendContactPacket alice .group "x".toUTF8)
  let (fpOk, hc3) := hc.callInternal (.sendContactPacket alice .conferenceInvite "c".toUTF8)
  -- contactAddr only for known contacts.
  let hAddr := (hc.withPeer fun p => { p with addrs := p.addrs.insert alice sampleAddr |>.insert bob sampleAddr })
    |>.hear (.addr alice (some sampleAddr))
    |>.hear (.addr bob (some sampleAddr))
  let (aAlice, hAddr) := hAddr.callInternal (.contactAddr alice)
  let (aBob, hAddr) := hAddr.callInternal (.contactAddr bob)
  [ equal "sendMessage errors and IDs" (eUnk, eEmp, eBig, m1, m2, m3)
      (.error .unknownContact, .error .empty, .error .tooLong, .ok 1, .ok 2, .ok 3)
  , equal "readReceipt epoch and mod 2^32 wrap"
      (hWrongEp.receipts, hEq.receipts, hWrap.receipts, hWrap2.receipts, hDown.receipts)
      ([], [], [1, 2], [3], [])
  , equal "incoming messages and contact packets"
      (gotMsgs, gotFp)
      ([(false, "ok".toUTF8), (true, "act".toUTF8)],
       [(.group, "grp".toUTF8), (.conferenceInvite, "inv".toUTF8)])
  , equal "incoming custom reliable prepends kind and drops 97..100"
      gotReliable [[69, 7, 8], [160], [191, 9]]
  , equal "incoming custom unreliable prepends kind and drops 199 and 255"
      gotUnreliable [[192, 1], [198, 2], [200, 4], [254, 5]]
  , equal "outgoing custom validation and stripping"
      (llOk, ll69, llBad, llEmp, llBig, lyOk, ly199, ly255,
       hc1.peer.sent.toList.map (fun s => (s.type, s.payload.toList)),
       hc2.peer.unreliable.toList.map (fun s => (s.type, s.payload.toList)))
      (.ok (), .ok (), .error .badType, .error .empty, .error .tooLong,
       .ok (), .error .badType, .error .badType, [(160, [1, 2])], [(200, [3, 4])])
  , equal "sendContactPacket checks online"
      (fpOff, fpOk, hc3.sentKinds) (.error .offline, .ok (), [96])
  , equal "contactAddr gated to contacts"
      (hAddr.events.toList.filterMap (fun | .internal (.contactAddr k a) => some (k, a) | _ => none),
       aAlice, aBob, hAddr.peer.addrQueries.toList)
      ([(alice, some sampleAddr)], some sampleAddr, none, [alice]) ]

private def fileChecks : List Check :=
  -- Outgoing 4-chunk file (5000 B) with room = 3 and clientWindow = 1.
  let h := (Harness.onlineWith alice).withPeer fun p => { p with windowValue := 3 }
  let (eName, _) := h.call (.sendFile alice 0 (some 10) fileHash (rep 256 65))
  let (resF1, h) := h.call (.sendFile alice 0 (some 5000) fileHash "big.bin".toUTF8)
  let f1 := match resF1 with | .ok id => id | .error _ => ⟨false, 0⟩
  -- Seek does not emit fileControl event.
  let hSeek := h.clear.hear (.reliable alice ep1 dataFileControl (ctrlBytes true 0 (.seek 100)))
  let seekEvs := hSeek.events.size
  -- Accept with clientWindow = 1 emits 1 chunk (100..1471) and sets waiting = true.
  let hAcc := (hSeek.withClientWindow 1).hear (.reliable alice ep1 dataFileControl (ctrlBytes true 0 .accept))
  let wait1 := ml.buffered hAcc.st
  -- Drain with clientWindow = 2 emits 2 more chunks, exhausting room (3 - 3 = 0).
  let hDr := (hAcc.clear.withClientWindow 2).drain
  let wait2 := ml.buffered hDr.st
  -- Duplicate Session.Event.window with room still 3 does not over-request.
  let hNoOver := (hDr.clear.withClientWindow 10).hear (.window alice ep1)
  -- While paused, sendFileChunk takes the 3 chunks already requested, but no more.
  let hPaused := hNoOver.call_ (.controlFile alice f1 .pause)
  let chunk (h : Harness) (pos : UInt64) := h.call (.sendFileChunk alice f1 pos (rep 1371 1))
  let sendRequested (h : Harness) :=
    let (r1, h) := chunk h 100
    let (r2, h) := chunk h 1471
    let (r3, h) := chunk h 2842
    let (r4, h) := chunk h 4213
    ([r1, r2, r3, r4], h)
  let (rPaused, hPausedSent) := sendRequested hPaused
  -- session window grows when paused; resuming via controlFile schedules now + 1 us.
  let hPausedWindow := (hPaused.withPeer fun p => { p with windowValue := 4 }).hear (.window alice ep1)
  let hResumed := hPausedWindow.clear.call_ (.controlFile alice f1 .accept)
  let wakeRes := ml.latest hResumed.st
  let hWoke := hResumed.wakeAt (hResumed.ctx.clock.now + Duration.micros 1)
  -- Send all 4 chunks (100, 1471, 2842, 4213 of lengths 1371, 1371, 1371, 787).
  let (eBadLen, _) := hWoke.call (.sendFileChunk alice f1 100 (rep 10 1))
  let (eBadPos, _) := hWoke.call (.sendFileChunk alice f1 1471 (rep 1371 1))
  let hS := hWoke.clear
    |>.call_ (.sendFileChunk alice f1 100 (rep 1371 1))
    |>.call_ (.sendFileChunk alice f1 1471 (rep 1371 2))
    |>.call_ (.sendFileChunk alice f1 2842 (rep 1371 3))
    |>.call_ (.sendFileChunk alice f1 4213 (rep 787 4))
  let lastPkt := (hS.peer.sent.back?.map (·.packetNumber)).getD 0
  let only82Paced := (h.peer.sent ++ hPaused.peer.sent ++ hS.peer.sent).all fun s =>
    (s.priority == .paced) == (s.type == dataFileData)
  -- Finished completion fires on delivered even when room == 0, scoped by epoch.
  let hFinStale := (hS.clear.withPeer fun p => { p with windowValue := 0 })
    |>.hear (.delivered alice ep2 (lastPkt + 1))
  let hFin := hFinStale.hear (.delivered alice ep1 (lastPkt + 1))
  -- 0-byte file decrements free (room = 1 with 0-byte file and non-empty file).
  let hz := (Harness.onlineWith alice).withPeer fun p => { p with windowValue := 0 }
  let (rz0, hz) := hz.call (.sendFile alice 0 (some 0) fileHash "empty".toUTF8)
  let (_, hz) := hz.call (.sendFile alice 0 (some 100) fileHash "small".toUTF8)
  let fz0 := match rz0 with | .ok id => id | .error _ => ⟨false, 0⟩
  let hz := hz.hear (.reliable alice ep1 dataFileControl (ctrlBytes true 0 .accept))
    |>.hear (.reliable alice ep1 dataFileControl (ctrlBytes true 1 .accept))
    |>.clear
  let hz1 := (hz.withPeer fun p => { p with windowValue := 1 }).hear (.window alice ep1)
  let zPkt := (hz1.peer.sent.back?.map (·.packetNumber)).getD 0
  let hzDone := hz1.clear.hear (.delivered alice ep1 (zPkt + 1))
  -- sendFileChunk schedules wake when room stays above unsentChunks (constant room).
  let hConst := (Harness.onlineWith alice).withPeer fun p =>
    { p with windowValue := 1, consumeWindowOnPaced := false }
  let (rc, hConst) := hConst.call (.sendFile alice 0 (some 3000) fileHash "c".toUTF8)
  let fc := match rc with | .ok id => id | .error _ => ⟨false, 0⟩
  let hConst := hConst.hear (.reliable alice ep1 dataFileControl (ctrlBytes true 0 .accept))
  let hConstSent := hConst.clear.call_ (.sendFileChunk alice fc 0 (rep 1371 9))
  -- Cancelling a waiting file clears waiting flag.
  let hKillWait := hAcc.call_ (.controlFile alice f1 .cancel)
  -- FileId never reused across disconnect and delete/re-add.
  let hRe := hFin.hear (.down alice ep1)
    |>.hear (.up alice (sessInfo ep2))
    |>.hear (.reliable alice ep2 dataOnline .empty)
  let (resF2, hRe) := hRe.call (.sendFile alice 0 none fileHash "stream".toUTF8)
  let f2 := match resF2 with | .ok id => id | .error _ => ⟨false, 0⟩
  let hReDel := hRe.call_ (.deleteContact alice)
    |>.call_ (.addContactNoRequest alice)
    |>.hear (.up alice (sessInfo ep2))
    |>.hear (.reliable alice ep2 dataOnline .empty)
  let (resF3, _) := hReDel.call (.sendFile alice 0 (some 1) fileHash "x".toUTF8)
  let f3 := match resF3 with | .ok id => id | .error _ => ⟨false, 0⟩
  -- Incoming file: unknown size, duplicate slot ignored, in-flight data when pausedByUs,
  -- clamped to size, unknown file control replies cancel (except for cancel), bad fromReceiver
  -- ignored.
  let hi := (Harness.onlineWith alice)
    |>.hear (.reliable alice ep1 dataFileOffer (offerBytes 2 0 unknownFileSize "s"))
    |>.hear (.reliable alice ep1 dataFileOffer (offerBytes 2 0 10 "dup"))
    |>.hear (.reliable alice ep1 dataFileOffer (offerBytes 3 1 5 "five"))
  let offers := hi.events.toList.filterMap fun
    | .client (.fileOffer _ fid _ sz _ _) => some (fid, sz) | _ => none
  let fIn := (offers[1]?.map (·.1)).getD ⟨true, 0⟩
  let hi2 := hi.clear
    |>.call_ (.controlFile alice fIn .accept)
    |>.call_ (.controlFile alice fIn .pause)
    |>.clear
    |>.hear (.reliable alice ep1 dataFileData (.mk #[3, 1, 2, 3, 4, 5, 6, 7]))
    |>.hear (.reliable alice ep1 dataFileControl (ctrlBytes true 99 .accept))
    |>.hear (.reliable alice ep1 dataFileControl (ctrlBytes true 99 .cancel))
    |>.hear (.reliable alice ep1 dataFileControl (.mk #[2, 99, 0]))
  -- Pause by the contact, paced refusal, incoming/missing FileId, stranger/offline
  -- sendFileChunk, local seek errors, and no-spurious-wake.
  let hPeerPaused := hNoOver.hear (.reliable alice ep1 dataFileControl (ctrlBytes true 0 .pause))
  let (rPeerPaused, _) := sendRequested hPeerPaused
  -- Send the requested chunks during the pause and check that the transfer continues.
  let hPausedResumed := (hPausedSent.withPeer fun p => { p with windowValue := 1 })
    |>.clear |>.call_ (.controlFile alice f1 .accept)
  let hPausedResumed := hPausedResumed.wakeAt (hPausedResumed.ctx.clock.now + Duration.micros 1)
  let (rLast, _) := hPausedResumed.call (.sendFileChunk alice f1 4213 (rep 787 4))
  let (eLater, _) := (hWoke.withPeer fun p => { p with refusePaced := some .paced })
    |>.call (.sendFileChunk alice f1 100 (rep 1371 1))
  let (eInId, _) := hi.call (.sendFileChunk alice fIn 0 (rep 1 0))
  let (eMissingOut, _) := hWoke.call (.sendFileChunk alice ⟨false, 999⟩ 0 (rep 1 0))
  let (eStrangerChunk, _) := hWoke.call (.sendFileChunk bob f1 0 (rep 1 0))
  let (eOffChunk, _) := (boot.call_ (.addContactNoRequest alice)).call (.sendFileChunk alice f1 0 .empty)
  let (okSeek, _) := hi.call (.controlFile alice fIn (.seek 4))
  let (eSeekEq, _) := hi.call (.controlFile alice fIn (.seek 5))
  let (eSeekGt, _) := hi.call (.controlFile alice fIn (.seek 6))
  let (eSeekOut, _) := h.call (.controlFile alice f1 (.seek 0))
  let (eSeekOutBig, _) := h.call (.controlFile alice f1 (.seek 5000))
  let hiAcc := hi.call_ (.controlFile alice fIn .accept)
  let (eSeekTransferring, _) := hiAcc.call (.controlFile alice fIn (.seek 0))
  let (eSeekTransferringBig, _) := hiAcc.call (.controlFile alice fIn (.seek 10))
  let hNoWake := (hDr.withClientWindow 10).call_ (.sendFileChunk alice f1 100 (rep 1371 1))
  let hConstWoke := hConstSent.wakeAt (Time.ofSeconds 100 + Duration.micros 1)
  -- Streaming transfer encodes unknownFileSize and finishes on a short chunk.
  let streamOffer := hRe.peer.sent.back?.bind fun s =>
    (FileOffer.codec (β := ByteArray)).decode s.payload
  let hStream := (hRe.withPeer fun p => { p with windowValue := 2 })
    |>.hear (.reliable alice ep2 dataFileControl (ctrlBytes true 0 .accept))
    |>.clear
    |>.call_ (.sendFileChunk alice f2 0 (rep 12 7))
  let sPkt := (hStream.peer.sent.back?.map (·.packetNumber)).getD 0
  let hStreamDone := hStream.clear.hear (.delivered alice ep2 (sPkt + 1))
  -- down cancels active waiting file transfers and clears waiting.
  let hDownWait := hAcc.hear (.down alice ep1)
  -- 257th outgoing file returns tooMany.
  let hFull := (List.range 256).foldl (init := Harness.onlineWith alice) fun acc _ =>
    acc.call_ (.sendFile alice 0 (some 1) fileHash "f".toUTF8)
  let (eTooMany, _) := hFull.call (.sendFile alice 0 (some 1) fileHash "f".toUTF8)
  -- sizes check.
  let sz := ml.sizes hAcc.st
  let szOk := sz.all fun s => s.limit.all (s.count ≤ ·)
  [ equal "sendFile nameTooLong and seek silent" (eName, seekEvs) (.error .nameTooLong, 0)
  , equal "accept gated by clientWindow sets waiting"
      (hAcc.chunkReqs, wait1) ([(f1, 100, 1371)], true)
  , equal "drain resumes up to room and clears waiting"
      (hDr.chunkReqs, wait2, hNoOver.chunkReqs)
      ([(f1, 1471, 1371), (f1, 2842, 1371)], false, [])
  , equal "paused file takes only the requested chunks and continues after resuming"
      (rPaused, rPeerPaused, hPausedResumed.chunkReqs, rLast)
      ([.ok (), .ok (), .ok (), .error .notTransferring],
       [.ok (), .ok (), .ok (), .error .notTransferring], [(f1, 4213, 787)], .ok ())
  , equal "sendFileChunk rejects badLength and badPosition"
      (eBadLen, eBadPos) (.error .badLength, .error .badPosition)
  , equal "resume schedules +1 us and wakes cleanly"
      (wakeRes, hWoke.chunkReqs, ml.latest hWoke.st, hWoke.fireViolations)
      (some (Time.ofSeconds 100 + Duration.micros 1), [(f1, 4213, 787)], none, 0)
  , holds "only packet 82 is paced" only82Paced
  , equal "finished completion driven by delivered at room 0"
      (hFinStale.chunkReqs, hFin.chunkReqs) ([], [(f1, 5000, 0)])
  , equal "zero-byte file decrements free and completes on delivered"
      (hz1.sentKinds, hz1.chunkReqs, hzDone.chunkReqs) ([82], [], [(fz0, 0, 0)])
  , equal "sendFileChunk schedules +1 us when room exceeds unsent"
      (ml.latest hConstSent.st) (some (Time.ofSeconds 100 + Duration.micros 1))
  , equal "cancel clears waiting flag" (ml.buffered hKillWait.st) false
  , holds "FileId never reused across disconnect and delete"
      (f1.id < f2.id && f2.id < f3.id)
  , equal "incoming offers decode unknown size and ignore duplicate slot"
      (offers.map (·.2)) [none, some 5]
  , equal "in-flight file data delivered when paused and clamped"
      hi2.fileDatas [(fIn, 0, 5), (fIn, 5, 0)]
  , equal "unknown file control replies cancel once and ignores bad dir"
      (hi2.peer.sent.toList.map (fun s => (s.type, s.payload.toList)))
      [(81, [0, 99, 2])]
  , equal "extra sendFileChunk errors and no spurious wake"
      (eLater, eInId, eMissingOut, eStrangerChunk, eOffChunk,
       ml.latest hNoWake.st, hConstWoke.chunkReqs)
      (.error .later, .error .unknownFile, .error .unknownFile,
       .error .unknownContact, .error .offline, none, [(fc, 1371, 1371)])
  , equal "controlFile seek distinguishes badPosition from invalidState"
      (okSeek, eSeekEq, eSeekGt, eSeekOut, eSeekOutBig, eSeekTransferring, eSeekTransferringBig)
      (.ok (), .error .badPosition, .error .badPosition,
       .error .invalidState, .error .invalidState, .error .invalidState, .error .invalidState)
  , equal "streaming transfer ends on short chunk and 257th fails"
      (streamOffer.map (·.size), hStreamDone.chunkReqs, eTooMany)
      (some unknownFileSize, [(f2, 12, 0)], .error .tooMany)
  , equal "down cancels waiting file transfers"
      (ml.buffered hDownWait.st, hDownWait.st.indexValid,
       (ml.sizes hDownWait.st).find? (·.name == "files") |>.map (·.count))
      (false, true, some 0)
  , equal "sizes reported and within limits"
      (sz.map (fun s => (s.name, s.count, s.limit)), szOk, hAcc.st.indexValid, hFin.st.indexValid)
      ([("contacts", 1, none), ("requestsFrom", 0, some 32),
        ("receipts", 0, some 32768), ("files", 1, some 512)], true, true, true) ]

private def windowEvents (h : Harness) : List IdKey :=
  h.events.toList.filterMap fun
    | .client (.contactWindow k) => some k
    | _ => none

private def reviewChecks : List Check :=
  -- Item 14: onion contact request at clientWindow == 0 skips dedup cache; reliable does not
  -- charge.
  let hZero := (boot.withClientWindow 0).hear (.data alice 32 (requestPayload myNospam "hi".toUTF8))
  let hRetry := (hZero.withClientWindow 1).hear (.data alice 32 (requestPayload myNospam "hi".toUTF8))
  let hSpam := (hRetry.clear.withClientWindow 1)
    |>.hear (.data alice 32 (requestPayload myNospam "dup".toUTF8))
    |>.hear (.data bob 32 (requestPayload (mkNospam 0) "bad".toUTF8))
  let hReliableZero := (boot.withClientWindow 0)
    |>.hear (.reliable bob ep1 dataContactRequest (requestPayload myNospam "direct".toUTF8))
  -- Item 15: filter matches handled reliable/unreliable/data kinds and all other Session.Event
  -- variants.
  let allBytes := (List.range 256).map (·.toUInt8)
  let wantReliable :=
    ([18, 24, 25, 48, 49, 50, 51, 64, 65, 69, 80, 81, 82, 95, 96] : List UInt8)
      ++ ((List.range 32).map fun i => (160 + i).toUInt8)
  let gotReliable := allBytes.filter fun k => ml.filter (.reliable alice ep1 k .empty)
  let wantUnreliable :=
    ((List.range 7).map fun i => (192 + i).toUInt8)
      ++ ((List.range 55).map fun i => (200 + i).toUInt8)
  let gotUnreliable := allBytes.filter fun k => ml.filter (.unreliable alice ep1 k .empty)
  let otherWants :=
    [ ml.filter (.up alice (sessInfo ep1))
    , ml.filter (.down alice ep1)
    , ml.filter (.delivered alice ep1 1)
    , ml.filter (.window alice ep1)
    , ml.filter (.route alice none)
    , ml.filter (.addr alice none)
    , ml.filter (.data alice 32 .empty)
    , ml.filter (.data alice 33 .empty)
    , ml.filter (.dataReady alice)
    , ml.filter (.selfConnection none) ]
  -- Item 20: contactWindow fires once after a window-refused client send.
  let base := Harness.onlineWith alice
  let hNoRef := base.hear (.window alice ep1)
  let hNoRoute := (base.withPeer fun p => { p with refuseSend := some .noRoute })
    |>.call_ (.sendMessage alice false "x".toUTF8)
    |>.withPeer (fun p => { p with refuseSend := none })
    |>.hear (.window alice ep1)
  let hInternal := (base.withPeer fun p => { p with refuseSend := some .windowFull })
    |>.callInternal_ (.sendContactPacket alice .group "g".toUTF8)
    |>.withPeer (fun p => { p with refuseSend := none })
    |>.hear (.window alice ep1)
  let pulse (h : Harness) : List IdKey × List IdKey × List IdKey :=
    let h := h.clear.withPeer fun p => { p with refuseSend := none, refusePaced := none }
    let hStale := h.hear (.window alice ep2)
    let hFirst := hStale.clear.hear (.window alice ep1)
    let hSecond := hFirst.clear.hear (.window alice ep1)
    (windowEvents hStale, windowEvents hFirst, windowEvents hSecond)
  let full := base.withPeer fun p => { p with refuseSend := some .windowFull }
  let pMsg := pulse (full.call_ (.sendMessage alice false "x".toUTF8))
  let pLl := pulse (full.call_ (.sendReliable alice (.mk #[160, 1])))
  let pFile := pulse (full.call_ (.sendFile alice 0 (some 10) fileHash "a".toUTF8))
  let (rf, hWithFile) := base.call (.sendFile alice 0 (some 100) fileHash "b".toUTF8)
  let fid := match rf with | .ok id => id | .error _ => ⟨false, 0⟩
  let hWithFile := hWithFile.hear (.reliable alice ep1 dataFileControl (ctrlBytes true 0 .accept))
  let pCtrl := pulse ((hWithFile.withPeer fun p => { p with refuseSend := some .windowFull })
    |>.call_ (.controlFile alice fid .pause))
  let pChunk := pulse ((hWithFile.withPeer fun p => { p with refusePaced := some .paced })
    |>.call_ (.sendFileChunk alice fid 0 (rep 100 1)))
  let hRefDown := (full.call_ (.sendMessage alice false "x".toUTF8))
    |>.withPeer (fun p => { p with refuseSend := none })
    |>.hear (.down alice ep1)
    |>.hear (.up alice (sessInfo ep2))
    |>.hear (.reliable alice ep2 dataOnline .empty)
    |>.clear.hear (.window alice ep2)
  -- Item 27: contactRequestCodec encodes nospam plus message and enforces 1..1016 bytes.
  let reqCodec := contactRequestCodec (β := ByteArray)
  let reqEnc := reqCodec.encode (myNospam, "abc".toUTF8)
  -- Item 33: explicit udp and tcp online reporting, tcp -> udp -> tcp switches, pending retention.
  let hUdp := boot.call_ (.addContactNoRequest alice)
    |>.hear (.up alice (sessInfo ep1 .udp))
    |>.clear.hear (.reliable alice ep1 dataOnline .empty)
  let hTcp := boot.call_ (.addContactNoRequest alice)
    |>.hear (.up alice (sessInfo ep1 .tcp))
    |>.clear.hear (.reliable alice ep1 dataOnline .empty)
  let hSw1 := hTcp.clear.hear (.route alice (some .udp))
  let hSw2 := hSw1.hear (.route alice (some .tcp))
  let hPendKeep := boot.call_ (.addContactNoRequest alice)
    |>.hear (.up alice (sessInfo ep1 .udp))
    |>.hear (.route alice none)
    |>.clear.hear (.reliable alice ep1 dataOnline .empty)
  let stateOf (h : Harness) := (h.call (.contactInfo alice)).1.map (·.state)
  [ equal "onion contact request dropped at room 0 and accepted on retry"
      (hZero.events.size, hZero.st.requestsFrom.size,
       hRetry.events.size, hRetry.ctx.clientWindow, hRetry.st.requestsFrom.size)
      (0, 0, 1, 0, 1)
  , equal "invalid or duplicate onion request does not spend room"
      (hSpam.events.size, hSpam.ctx.clientWindow) (0, 1)
  , equal "reliable contact request delivered at room 0 without charging"
      (hReliableZero.events.size, hReliableZero.ctx.clientWindow) (1, 0)
  , equal "filter selects exact reliable kinds" gotReliable wantReliable
  , equal "filter selects exact unreliable kinds" gotUnreliable wantUnreliable
  , equal "filter selects onion request data and other Session events"
      otherWants [true, true, true, true, true, true, true, false, true, true]
  , equal "contactWindow suppressed without room refusal or for internal sends"
      (windowEvents hNoRef, windowEvents hNoRoute, windowEvents hInternal, windowEvents hRefDown)
      ([], [], [], [])
  , equal "contactWindow emitted once per refused client send"
      (pMsg, pLl, pFile, pCtrl, pChunk)
      (([], [alice], []), ([], [alice], []), ([], [alice], []),
       ([], [alice], []), ([], [alice], []))
  , equal "contactRequestCodec round trip and 1..1016 byte bounds"
      (reqEnc == requestPayload myNospam "abc".toUTF8,
       reqCodec.decode reqEnc,
       (reqCodec.decode (requestPayload myNospam .empty)).isSome,
       (reqCodec.decode (requestPayload myNospam (rep 1 7))).isSome,
       (reqCodec.decode (requestPayload myNospam (rep 1016 7))).isSome,
       (reqCodec.decode (requestPayload myNospam (rep 1017 7))).isSome)
      (true, some (myNospam, "abc".toUTF8), false, true, true, false)
  , equal "online reports udp and tcp explicitly"
      (hUdp.conns, stateOf hUdp, hTcp.conns, stateOf hTcp)
      ([some .udp], some (.online .udp), [some .tcp], some (.online .tcp))
  , equal "route switches tcp to udp to tcp and pending keeps udp across none"
      (hSw2.conns, stateOf hSw1, stateOf hSw2, hPendKeep.conns)
      ([some .udp, some .tcp], some (.online .udp), some (.online .tcp), [some .udp]) ]

private def removedEvents (h : Harness) : List IdKey :=
  h.events.toList.filterMap fun
    | .internal (.contactRemoved k) => some k
    | _ => none

private def wave2Checks : List Check :=
  -- Deleting an online contact emits contactRemoved on the next wake.
  let hOn := Harness.onlineWith alice
  let (delOk, hDel) := hOn.call (.deleteContact alice)
  let hDelWoke := hDel.wakeAt (Time.ofSeconds 100)
  let hDelAgain := hDelWoke.clear.wakeAt (Time.ofSeconds 101)
  let hDelLayer := hDel.wakeAt (Time.ofSeconds 100)
  -- A second online deletion keeps the earlier notifyAt and emits both keys.
  let hTwo := hOn.call_ (.addContactNoRequest bob)
    |>.hear (.up bob (sessInfo ep1))
    |>.hear (.reliable bob ep1 dataOnline .empty)
    |>.clear
    |>.call_ (.deleteContact alice)
    |>.atTime (Time.ofSeconds 102)
    |>.call_ (.deleteContact bob)
  let hTwoWoke := hTwo.wakeAt (Time.ofSeconds 102)
  -- Re-adding a deleted online contact before waking still emits contactRemoved.
  let hReAdd := (hDel.call_ (.addContactNoRequest alice)).wakeAt (Time.ofSeconds 100)
  -- Deleting offline or pending contacts does not schedule contactRemoved.
  let hDelOff := (boot.call_ (.addContactNoRequest alice)).call_ (.deleteContact alice)
  let hDelSess := (boot.call_ (.addContactNoRequest alice))
    |>.hear (.up alice (sessInfo ep1))
    |>.clear
    |>.call_ (.deleteContact alice)
  let hDelPend := (boot.call_ (.addContact ⟨alice, mkNospam 1⟩ "hi".toUTF8))
    |>.call_ (.deleteContact alice)
  -- Contact-request retry when dataReady starts true vs stays false.
  let readyReply := ({} : Std.TreeMap IdKey (Session.Connection ByteArray))
    |>.insert alice { session := none, dataReady := true }
  let hReadyFail := (boot { nospam := myNospam }
      { useReply := readyReply, dataReply := .error .notReady })
    |>.call_ (.addContact ⟨alice, mkNospam 1⟩ "hi".toUTF8)
  let readyFailState := (hReadyFail.call (.contactInfo alice)).1.map (·.state)
  let hReadyRetry := (hReadyFail.clear.withPeer fun p => { p with dataReply := .ok 1 })
    |>.wakeAt (Time.ofSeconds 105)
  let readyRetryState := (hReadyRetry.call (.contactInfo alice)).1.map (·.state)
  let hReadyEdge := (hReadyFail.clear.atTime (Time.ofSeconds 101)
      |>.withPeer fun p => { p with dataReply := .ok 1 })
    |>.hear (.dataReady alice)
  let sessNoReady := ({} : Std.TreeMap IdKey (Session.Connection ByteArray))
    |>.insert alice { session := some (sessInfo ep1), dataReady := false }
  let hDownUnsent := (boot { nospam := myNospam }
      { useReply := sessNoReady, refuseSend := some .windowFull })
    |>.call_ (.addContact ⟨alice, mkNospam 1⟩ "hi".toUTF8)
    |>.clear
    |>.hear (.down alice ep1)
  let hDownRetry := (boot { nospam := myNospam } { useReply := sessNoReady })
    |>.call_ (.addContact ⟨alice, mkNospam 1⟩ "hi".toUTF8)
    |>.hear (.down alice ep1)
    |>.clear
    |>.wakeAt (Time.ofSeconds 105)
  -- Public key validation rejects byte 31 >= 128 and allows 127.
  let bad128 := mkIdWithLast 0 128
  let bad255 := mkIdWithLast 0 255
  let good127 := mkIdWithLast 255 127
  let (eBad128, hBad1) := boot.call (.addContact ⟨bad128, mkNospam 1⟩ "hi".toUTF8)
  let (eBad255, _) := boot.call (.addContact ⟨bad255, mkNospam 1⟩ "hi".toUTF8)
  let (eBadNr128, hBad2) := boot.call (.addContactNoRequest bad128)
  let (eBadNr255, _) := boot.call (.addContactNoRequest bad255)
  let (okGood127, _) := boot.call (.addContact ⟨good127, mkNospam 1⟩ "hi".toUTF8)
  let (okGoodNr127, _) := boot.call (.addContactNoRequest good127)
  -- lastSeen follows the current unix clock while online and freezes offline.
  let lastSeenOf (h : Harness) := (h.call (.contactInfo alice)).1.bind (·.lastSeen)
  let hLsOff0 := boot.call_ (.addContactNoRequest alice)
  let hLsOn1 := hOn.atUnix 1700000010
  let hLsOn2 := hOn.atUnix 1700000050
  let hLsDown := (hLsOn2.hear (.down alice ep1)).atUnix 1700000999
  -- fileId returns the 32-byte hash for active outgoing and incoming transfers.
  let outHash := mkBytes 32 0x11
  let inHash := mkBytes 32 0x22
  let (rOut, hFi) := hOn.call (.sendFile alice fileKindData (some 100) outHash "out".toUTF8)
  let fOut := match rOut with | .ok id => id | .error _ => ⟨false, 0⟩
  let inOffer := (FileOffer.codec (β := ByteArray)).encode
    ⟨4, fileKindAvatar, 10, inHash, "in".toUTF8⟩
  let hFi := hFi.clear.hear (.reliable alice ep1 dataFileOffer inOffer)
  let fIn := (hFi.events.toList.findSome? fun
    | .client (.fileOffer _ fid ..) => some fid
    | _ => none).getD ⟨true, 0⟩
  let hFiKilled := hFi.call_ (.controlFile alice fOut .cancel)
  let hFiDown := hFi.hear (.down alice ep1)
  -- contactWindow query and isContactOnline across lifecycle states.
  let hMix := (hOn.withPeer fun p => { p with windowValue := 7 })
    |>.call_ (.addContactNoRequest bob)
    |>.hear (.up bob (sessInfo ep1))
    |>.call_ (.addContact ⟨carol, mkNospam 1⟩ "hi".toUTF8)
    |>.clear
  let (rmAlice, hRm) := hMix.call (.contactWindow alice)
  let (rmBob, hRm) := hRm.call (.contactWindow bob)
  let (rmCarol, hRm) := hRm.call (.contactWindow carol)
  let (rmDave, hRm) := hRm.call (.contactWindow dave)
  let onlineFlags :=
    ( (hMix.callInternal (.isContactOnline alice)).1
    , (hMix.callInternal (.isContactOnline bob)).1
    , (hMix.callInternal (.isContactOnline carol)).1
    , (hMix.callInternal (.isContactOnline dave)).1
    , ((hMix.hear (.reliable alice ep1 dataOffline .empty)).callInternal (.isContactOnline alice)).1
    , ((hMix.call_ (.deleteContact alice)).callInternal (.isContactOnline alice)).1 )
  -- Non-spurious contactWindow when flushOnline leaves dirty profile fields.
  let hDirty := (hOn.withPeer fun p => { p with refuseSend := some .windowFull })
    |>.call_ (.setName "a".toUTF8)
    |>.call_ (.setStatusMessage "b".toUTF8)
    |>.call_ (.sendMessage alice false "x".toUTF8)
    |>.clear
  let hPartial := (hDirty.withPeer fun p => { p with refuseSend := none, allowSends := some 1 })
    |>.hear (.window alice ep1)
  let hFlushed := (hPartial.clear.withPeer fun p => { p with allowSends := none, windowValue := 0 })
    |>.hear (.window alice ep1)
  let hFlushed2 := hFlushed.clear.hear (.window alice ep1)
  -- Non-spurious contactWindow for paced sends and combined unpaced/paced waits.
  let (rPf, hPf) := hOn.call (.sendFile alice fileKindData (some 100) fileHash "p".toUTF8)
  let fPf := match rPf with | .ok id => id | .error _ => ⟨false, 0⟩
  let hPf := hPf.hear (.reliable alice ep1 dataFileControl (ctrlBytes true 0 .accept))
    |>.withPeer (fun p => { p with refusePaced := some .paced })
    |>.call_ (.sendFileChunk alice fPf 0 (rep 100 1))
    |>.clear
  let hPfZero := (hPf.withPeer fun p => { p with refusePaced := none, windowValue := 0 })
    |>.hear (.window alice ep1)
  let hPfOne := (hPfZero.clear.withPeer fun p => { p with windowValue := 1 })
    |>.hear (.window alice ep1)
  let hBoth := (hPf.withPeer fun p => { p with refuseSend := some .windowFull })
    |>.call_ (.sendMessage alice false "y".toUTF8)
    |>.clear
  let hBoth0 := (hBoth.withPeer fun p =>
      { p with refuseSend := none, refusePaced := none, windowValue := 0 })
    |>.hear (.window alice ep1)
  let hBoth1 := (hBoth0.clear.withPeer fun p => { p with windowValue := 1 })
    |>.hear (.window alice ep1)
  let hBoth2 := hBoth1.clear.hear (.window alice ep1)
  -- contactAddr requires an online contact.
  let hFa := (hMix.withPeer fun p =>
      { p with addrs := p.addrs.insert alice sampleAddr |>.insert bob sampleAddr
          |>.insert carol sampleAddr |>.insert dave sampleAddr })
    |>.hear (.addr alice (some sampleAddr))
    |>.hear (.addr bob (some sampleAddr))
    |>.hear (.addr carol (some sampleAddr))
    |>.hear (.addr dave (some sampleAddr))
  let (faAlice, hFa) := hFa.callInternal (.contactAddr alice)
  let (faBob, hFa) := hFa.callInternal (.contactAddr bob)
  let (faCarol, hFa) := hFa.callInternal (.contactAddr carol)
  let (faDave, hFa) := hFa.callInternal (.contactAddr dave)
  let hFaOff := (hFa.clear.hear (.reliable alice ep1 dataOffline .empty))
    |>.clear
    |>.hear (.addr alice (some sampleAddr))
  let (faAfterOff, hFaOff) := hFaOff.callInternal (.contactAddr alice)
  -- M4: invalid UserStatus 3 emits no event and preserves the prior status.
  let hSt0 := (hOn.hear (.reliable alice ep1 dataUserStatus (.mk #[1]))).clear
  let hStBad := hSt0
    |>.hear (.reliable alice ep1 dataUserStatus (.mk #[3]))
    |>.hear (.reliable alice ep1 dataUserStatus (.mk #[255]))
    |>.hear (.reliable alice ep1 dataUserStatus (.mk #[2, 0]))
  -- Self-sender contact request ignored (onion data and reliable 18).
  let hSelfReq := (boot.clear)
    |>.hear (.data selfId 32 (requestPayload myNospam "self-onion".toUTF8))
    |>.hear (.reliable selfId ep1 dataContactRequest (requestPayload myNospam "self-rel".toUTF8))
  -- sizes tracks contact name, statusMessage, and pending request bytes.
  let hBytes := hOn
    |>.hear (.reliable alice ep1 dataName "ali".toUTF8)
    |>.hear (.reliable alice ep1 dataStatusMessage "hello".toUTF8)
    |>.call_ (.addContact ⟨bob, mkNospam 1⟩ "ping".toUTF8)
  let contactBytes := ((ml.sizes hBytes.st).find? (·.name == "contacts")).bind (·.bytes)
  [ equal "deleteContact online schedules and emits contactRemoved once"
      ( delOk, hDel.events.size, ml.latest hDel.st, ml.earliest hDel.st
      , removedEvents hDelWoke, hDelWoke.st.notifyAt, ml.latest hDelWoke.st
      , ml.earliest hDelWoke.st, hDelWoke.fireViolations, hDelWoke.st.indexValid
      , removedEvents hDelAgain, removedEvents hDelLayer, hDelLayer.st.notifyAt )
      ( true, 0, some (Time.ofSeconds 100), some (Time.ofSeconds 100)
      , [alice], none, none, none, 0, true, [], [alice], none )
  , equal "deleteContact keeps earliest notifyAt and emits across re-add"
      ( hTwo.st.notifyAt, removedEvents hTwoWoke, hTwoWoke.fireViolations
      , removedEvents hReAdd )
      (some (Time.ofSeconds 100), [alice, bob], 0, [alice])
  , equal "deleteContact offline or pending does not emit contactRemoved"
      ( hDelOff.st.notifyAt, hDelSess.st.notifyAt, hDelPend.st.notifyAt
      , removedEvents (hDelOff.wakeAt (Time.ofSeconds 100))
      , removedEvents (hDelSess.wakeAt (Time.ofSeconds 100))
      , removedEvents (hDelPend.wakeAt (Time.ofSeconds 100)) )
      (none, none, none, [], [], [])
  , equal "contact request retries when dataReady is true and notReady"
      ( ml.latest hReadyFail.st, readyFailState, hReadyRetry.peer.dataSent.size
      , readyRetryState, hReadyRetry.fireViolations, hReadyEdge.peer.dataSent.size )
      (some (Time.ofSeconds 105), some .added, 1, some .requested, 0, 1)
  , equal "contact request does not poll after down when dataReady is false"
      ( hDownUnsent.peer.dataSent.size, ml.latest hDownUnsent.st
      , hDownRetry.peer.dataSent.size, ml.latest hDownRetry.st, hDownRetry.fireViolations )
      (0, none, 0, none, 0)
  , equal "public_key_valid rejects byte 31 >= 128"
      ( eBad128, eBad255, eBadNr128, eBadNr255, okGood127, okGoodNr127
      , hBad1.peer.used.size, hBad2.peer.used.size )
      (.error .badKey, .error .badKey, .error .badKey, .error .badKey, .ok (), .ok (), 0, 0)
  , equal "lastSeen tracks unix time while online and freezes offline"
      (lastSeenOf hLsOff0, lastSeenOf hLsOn1, lastSeenOf hLsOn2, lastSeenOf hLsDown)
      (none, some (UnixTime.ofSeconds 1700000010), some (UnixTime.ofSeconds 1700000050),
       some (UnixTime.ofSeconds 1700000050))
  , equal "fileId returns active outgoing and incoming hashes"
      ( (hFi.call (.fileId alice fOut)).1, (hFi.call (.fileId alice fIn)).1
      , (hFi.call (.fileId alice ⟨false, 999⟩)).1, (hFi.call (.fileId bob fOut)).1
      , (hFiKilled.call (.fileId alice fOut)).1, (hFiDown.call (.fileId alice fIn)).1 )
      (some outHash, some inHash, none, none, none, none)
  , equal "contactWindow query and isContactOnline check online state"
      (rmAlice, rmBob, rmCarol, rmDave, hRm.peer.windowQueries, onlineFlags)
      (7, 0, 0, 0, 1, (true, false, false, false, false, false))
  , equal "contactWindow waits for dirty profile flush"
      (hPartial.sentKinds, windowEvents hPartial, hFlushed.sentKinds,
       windowEvents hFlushed, windowEvents hFlushed2)
      ([48], [], [49], [alice], [])
  , equal "contactWindow checks paced room and separates unpaced waits"
      (windowEvents hPfZero, windowEvents hPfOne,
       windowEvents hBoth0, windowEvents hBoth1, windowEvents hBoth2)
      ([], [alice], [alice], [alice], [])
  , equal "contactAddr gated to online contacts"
      ( hFa.events.toList.filterMap (fun | .internal (.contactAddr k a) => some (k, a) | _ => none)
      , faAlice, faBob, faCarol, faDave, hFaOff.events.size, faAfterOff
      , hFaOff.peer.addrQueries.toList )
      ([(alice, some sampleAddr)], some sampleAddr, none, none, none, 0, none, [alice])
  , equal "invalid UserStatus 3 emits no event"
      (hStBad.events.size, (hStBad.call (.contactInfo alice)).1.map (·.userStatus))
      (0, some .away)
  , equal "self-sender contact requests are ignored"
      (hSelfReq.events.size, hSelfReq.st.requestsFrom.size) (0, 0)
  , equal "contacts size bytes and onionContactRequest constant"
      (contactBytes, onionContactRequest, Wire.PacketType.innerContactRequest)
      (some 12, 32, 32) ]

def main : IO UInt32 :=
  run (initChecks ++ contactRequestChecks ++ sessionAndProfileChecks
    ++ messageAndPacketChecks ++ fileChecks ++ reviewChecks ++ wave2Checks)
