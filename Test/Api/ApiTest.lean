import Test.Check
import Test.FakeCrypto
import Tox.Api.Interface
import Tox.Api.Layer
import Tox.Framework.Program

/-!
Standalone tests for `Tox.Api.layer` and its group event helpers, using
stubbed lower interfaces with no dependency on `Tox.Node`.
-/

open Tox Tox.Crypto Tox.Framework Tox.Net Test
open scoped Test.FakeCrypto

private abbrev Sec := Test.FakeCrypto.Secret

private local instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

-- Verify the client-facing operations synthesize and the internal ones do not.
example : HasOp (Api.interface ByteArray) (Messaging.ClientOp ByteArray) := inferInstance
example : HasOp (Api.interface ByteArray) (Conference.ClientOp ByteArray) := inferInstance
example : HasOp (Api.interface ByteArray) (Group.Op ByteArray) := inferInstance
example : Type _ := HasOp (Api.interface ByteArray) (Messaging.InternalOp ByteArray)
example : Type _ := HasOp (Api.interface ByteArray) (Conference.InternalOp ByteArray)

#guard_msgs (drop info) in
#check_failure (inferInstance : HasOp (Api.interface ByteArray) (Messaging.InternalOp ByteArray))
#guard_msgs (drop info) in
#check_failure (inferInstance : HasOp (Api.interface ByteArray) (Conference.InternalOp ByteArray))

private def bytes32 (n : UInt8) : Bytes 32 :=
  ⟨⟨Array.replicate 32 n⟩, by simp [ByteArray.size]⟩

private def idKey (n : UInt8) : PublicKey ByteArray .identity :=
  ⟨Fixed.ofConcrete (bytes32 n)⟩

private def nodeId (n : UInt8) : PublicKey ByteArray .node :=
  ⟨Fixed.ofConcrete (bytes32 n)⟩

private def memKey (n : UInt8) : PublicKey ByteArray .member :=
  ⟨Fixed.ofConcrete (bytes32 n)⟩

private def grpKey (n : UInt8) : Group.GroupId ByteArray :=
  ⟨Fixed.ofConcrete (bytes32 n)⟩

private def sampleConference : Conference.Id := ⟨.text, bytes32 3⟩
private def sampleFileId : Bytes 32 := bytes32 4

private structure Stub where
  name : ByteArray := .empty
  conferenceName : Option ByteArray := none
  status : Messaging.UserStatus := .none
  statusMsg : ByteArray := .empty
  rejectName : Bool := false
  calls : Array String := #[]
  deriving DecidableEq, Repr

private def pushCall (s : Stub) (tag : String) : Stub :=
  { s with calls := s.calls.push tag }

private def stubMessaging (s : Stub) : {α : Type} → Messaging.Op ByteArray α → α × Stub
  | _, .inl (.setName name) =>
    if s.rejectName then (.error .tooLong, pushCall s "msg.setName:err")
    else (.ok (), pushCall { s with name } "msg.setName:ok")
  | _, .inl .name => (s.name, pushCall s "msg.name")
  | _, .inl (.setStatusMessage msg) =>
    (.ok (), pushCall { s with statusMsg := msg } "msg.setStatusMessage")
  | _, .inl .statusMessage => (s.statusMsg, pushCall s "msg.statusMessage")
  | _, .inl (.setUserStatus st) => ((), pushCall { s with status := st } "msg.setUserStatus")
  | _, .inl .userStatus => (s.status, pushCall s "msg.userStatus")
  | _, .inl .selfKeys => ((idKey 1, nodeId 2), pushCall s "msg.selfKeys")
  | _, .inl .address => (⟨idKey 1, default⟩, pushCall s "msg.address")
  | _, .inl .nospam => (default, pushCall s "msg.nospam")
  | _, .inl (.setNospam _) => ((), pushCall s "msg.setNospam")
  | _, .inl .selfConnection => (some .udp, pushCall s "msg.selfConnection")
  | _, .inl (.addContact _ _) => (.error .badKey, pushCall s "msg.addContact")
  | _, .inl (.addContactNoRequest _) => (.ok (), pushCall s "msg.addContactNoRequest")
  | _, .inl (.deleteContact _) => (true, pushCall s "msg.deleteContact")
  | _, .inl (.setTyping _ _) => (true, pushCall s "msg.setTyping")
  | _, .inl (.contactInfo _) => (none, pushCall s "msg.contactInfo")
  | _, .inl .contacts => (#[idKey 9], pushCall s "msg.contacts")
  | _, .inl (.sendMessage _ _ _) => (.ok 7, pushCall s "msg.sendMessage")
  | _, .inl (.sendReliable _ _) => (.ok (), pushCall s "msg.sendReliable")
  | _, .inl (.sendUnreliable _ _) => (.ok (), pushCall s "msg.sendUnreliable")
  | _, .inl (.sendFile _ _ _ _ _) => (.ok ⟨false, 1⟩, pushCall s "msg.sendFile")
  | _, .inl (.controlFile _ _ _) => (.ok (), pushCall s "msg.controlFile")
  | _, .inl (.sendFileChunk _ _ _ _) => (.ok (), pushCall s "msg.sendFileChunk")
  | _, .inl (.fileId _ _) => (some sampleFileId, pushCall s "msg.fileId")
  | _, .inl (.contactWindow _) => (12, pushCall s "msg.contactWindow")
  | _, .inr .selfId => (idKey 1, pushCall s "msg.internal.selfId")
  | _, .inr .onlineContacts => (#[], pushCall s "msg.internal.onlineContacts")
  | _, .inr (.isContactOnline _) => (false, pushCall s "msg.internal.isContactOnline")
  | _, .inr (.contactAddr _) => (none, pushCall s "msg.internal.contactAddr")
  | _, .inr (.sendContactPacket _ _ _) => (.error .offline, pushCall s "msg.internal.send")

private def stubConference (s : Stub) : {α : Type} → Conference.Op ByteArray α → α × Stub
  | _, .inr (.setName name) => ((), pushCall { s with conferenceName := some name } "conf.setName")
  | _, .inl (.create _) => (.ok sampleConference, pushCall s "conf.create")
  | _, .inl .list => (#[sampleConference], pushCall s "conf.list")
  | _, .inl (.title _) => (some "room".toUTF8, pushCall s "conf.title")
  | _, .inl (.isConnected _) => (true, pushCall s "conf.isConnected")
  | _, .inl op => (op.disabled, pushCall s "conf.other")

private def stubGroup (s : Stub) : {α : Type} → Group.Op ByteArray α → α × Stub
  | _, .create _ _ _ => (.ok (grpKey 5), pushCall s "grp.create")
  | _, .list => (#[grpKey 5], pushCall s "grp.list")
  | _, .setPrivacy _ _ => (.ok true, pushCall s "grp.setPrivacy")
  | _, .leave _ _ => (.ok { removed := true, exited := #[] }, pushCall s "grp.leave")
  | _, op => (op.disabled, pushCall s "grp.other")

private def lower :
    {γ : Type} → (Api.Below ByteArray).Op γ → Stub → StepCtx ByteArray Sec →
      γ × Stub × StepCtx ByteArray Sec
  | _, .inl op, s, ctx =>
    let (r, s') := stubMessaging s op
    (r, s', ctx)
  | _, .inr (.inl op), s, ctx =>
    let (r, s') := stubConference s op
    (r, s', ctx)
  | _, .inr (.inr op), s, ctx =>
    let (r, s') := stubGroup s op
    (r, s', ctx)

private def baseCtx : StepCtx ByteArray Sec :=
  { clock := ⟨Time.ofSeconds 10, UnixTime.ofSeconds 1_700_000_000⟩
    entropy := FakeCrypto.entropyOfNat 1
    keys := .empty }

private def acct := Api.layer ByteArray Sec

private def runCall (s : Stub) {α : Type} (op : Api.Op ByteArray α) : α × Stub :=
  let ((res, _), s', _) := Program.runQuiet lower (acct.call op {}) s baseCtx
  (res, s')

private def runHandleEvent (ev : (Api.Below ByteArray).Event) :
    Bool × Array (Api.Event ByteArray) × Array String :=
  let (((), _), s', _, evs) := Program.run lower (acct.handleEvent ev {}) {} baseCtx #[]
  (acct.filter ev, evs, s'.calls)

def main : IO UInt32 :=
  -- setName fan-out on success and suppression on error.
  let (okRes, sOk) := runCall {} (.inl (.setName "alice".toUTF8))
  let (errRes, sErr) := runCall { sOk with rejectName := true, calls := #[] }
    (.inl (.setName "too-long".toUTF8))
  -- Pass-through calls across Messaging, Conference, and Group.
  let (gotName, sM1) := runCall sOk (.inl .name)
  let (gotRoom, sM2) := runCall sM1 (.inl (.contactWindow (idKey 9)))
  let (gotFileId, sM3) := runCall sM2 (.inl (.fileId (idKey 9) ⟨false, 1⟩))
  let (gotAdd, sM4) := runCall sM3 (.inl (.addContact ⟨idKey 9, default⟩ "hi".toUTF8))
  let (gotDel, sM5) := runCall sM4 (.inl (.deleteContact (idKey 9)))
  let (gotConf, sC1) := runCall {} (.inr (.inl (.create .text)))
  let (gotTitle, sC2) := runCall sC1 (.inr (.inl (.title sampleConference)))
  let (gotConn, sC3) := runCall sC2 (.inr (.inl (.isConnected sampleConference)))
  let (gotGrp, sG1) := runCall {} (.inr (.inr (.create .closed "club".toUTF8 "alice".toUTF8)))
  let (gotPriv, sG2) := runCall sG1 (.inr (.inr (.setPrivacy (grpKey 5) .open_)))
  let (gotList, sG3) := runCall sG2 (.inr (.inr .list))
  -- Event pass-through and internal-event filtering.
  let msgEv : Messaging.ClientEvent ByteArray := .contactMessage (idKey 9) false "hi".toUTF8
  let confEv : Conference.Event ByteArray := .connected sampleConference
  let grpEv : Group.Event ByteArray := .joined (grpKey 5)
  let (wMsg, outMsg, cMsg) := runHandleEvent (.inl (.client msgEv))
  let (wConf, outConf, cConf) := runHandleEvent (.inr (.inl confEv))
  let (wGrp, outGrp, cGrp) := runHandleEvent (.inr (.inr grpEv))
  let (wRem, outRem, cRem) := runHandleEvent (.inl (.internal (.contactRemoved (idKey 9))))
  let (wAddr, outAddr, cAddr) := runHandleEvent (.inl (.internal (.contactAddr (idKey 9) none)))
  let (wPkt, outPkt, cPkt) :=
    runHandleEvent (.inl (.internal (.contactPacket (idKey 9) .group (.mk #[1, 2]))))
  -- Group return-value event helpers.
  let g := grpKey 7
  let p1 : Group.ExitedPeer ByteArray :=
    { key := memKey 1, exit := .quit, nick := "a".toUTF8, message := "bye".toUTF8 }
  let p2 : Group.ExitedPeer ByteArray :=
    { key := memKey 2, exit := .kicked, nick := "b".toUTF8, message := .empty }
  let ev1 : Api.Event ByteArray := .group (.peerExited g (memKey 1) .quit "a".toUTF8 "bye".toUTF8)
  let ev2 : Api.Event ByteArray := .group (.peerExited g (memKey 2) .kicked "b".toUTF8 .empty)
  let exitedEmpty := Api.groupExitedEvents g #[]
  let exitedTwo := Api.groupExitedEvents g #[p1, p2]
  let leaveRemoved := Api.groupLeaveEvents g { removed := true, exited := #[p1] }
  let leavePending := Api.groupLeaveEvents g { removed := false, exited := #[p1] }
  let leaveSolo := Api.groupLeaveEvents g { removed := true, exited := #[] }
  let privOpen := Api.groupPrivacyEvents g .open_ true
  let privClosed := Api.groupPrivacyEvents g .closed true
  let privSame := Api.groupPrivacyEvents g .closed false
  -- Layer lifecycle and metadata.
  let (((), _), sWoke, _, wokeEvs) := Program.run lower (acct.handleTimer {}) {} baseCtx #[]
  let (((), _), sStop, _) := Program.runQuiet lower (acct.stop {}) {} baseCtx
  let saved := acct.save {} (UnixTime.ofSeconds 1_700_000_000)
  run
    [ equal "setName ok fans out to conference"
        (okRes, sOk.name, sOk.conferenceName, sOk.calls)
        (.ok (), "alice".toUTF8, some "alice".toUTF8, #["msg.setName:ok", "conf.setName"])
    , equal "setName error skips conference"
        (errRes, sErr.name, sErr.conferenceName, sErr.calls)
        (.error .tooLong, "alice".toUTF8, some "alice".toUTF8, #["msg.setName:err"])
    , equal "messaging ops pass through"
        (gotName, gotRoom, gotFileId, gotAdd, gotDel, sM5.calls.extract 2 sM5.calls.size)
        ("alice".toUTF8, 12, some sampleFileId, .error .badKey, true,
          #["msg.name", "msg.contactWindow", "msg.fileId", "msg.addContact", "msg.deleteContact"])
    , equal "conference ops pass through"
        (gotConf, gotTitle, gotConn, sC3.calls)
        (.ok sampleConference, some "room".toUTF8, true, #["conf.create", "conf.title", "conf.isConnected"])
    , equal "group ops pass through"
        (gotGrp, gotPriv, gotList, sG3.calls)
        (.ok (grpKey 5), .ok true, #[grpKey 5], #["grp.create", "grp.setPrivacy", "grp.list"])
    , equal "messaging client event passes through"
        (wMsg, outMsg == #[.messaging msgEv], cMsg) (true, true, #[])
    , equal "conference event passes through"
        (wConf, outConf == #[.conference confEv], cConf) (true, true, #[])
    , equal "group event passes through"
        (wGrp, outGrp == #[.group grpEv], cGrp) (true, true, #[])
    , equal "internal contactRemoved is dropped"
        (wRem, outRem.isEmpty, cRem) (false, true, #[])
    , equal "internal contactAddr and contactPacket are dropped"
        (wAddr, outAddr.isEmpty, cAddr, wPkt, outPkt.isEmpty, cPkt)
        (false, true, #[], false, true, #[])
    , holds "groupExitedEvents preserves order"
        (exitedEmpty.isEmpty && exitedTwo == #[ev1, ev2])
    , holds "groupLeaveEvents appends removed only when finished"
        (leaveRemoved == #[ev1, .group (.removed g)]
          && leavePending == #[ev1]
          && leaveSolo == #[.group (.removed g)])
    , holds "groupPrivacyEvents emits only on change"
        (privOpen == #[.group (.privacy g .open_)]
          && privClosed == #[.group (.privacy g .closed)]
          && privSame.isEmpty)
    , equal "wake, early, waiting, save, sizes, and counts are empty"
        (acct.latest {}, acct.earliest {}, acct.buffered {}, saved, acct.sizes {},
          (acct.counts {}).isEmpty, acct.status {} (Time.ofSeconds 10))
        (none, none, false, (), [], true, "")
    , equal "woke and stop are no-ops"
        (wokeEvs.isEmpty, sWoke.calls, sStop.calls) (true, #[], #[]) ]
