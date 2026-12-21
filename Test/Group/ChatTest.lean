import Test.Check
import Test.Group.World
import Tox.Framework.Delivery

/-!
Tests for the `Group` layer, `Delivery` delivery, `Moderation`, and `Wire` codecs
using `Test.FakeCrypto` and a small simulated lower-layer harness.
-/

open scoped Test.FakeCrypto
open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Tox.Group Test Test.GroupWorld

private def containsSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def joinChecks : List Check :=
  let (w0, gid) := (World.new 4).createGroup 0 .closed "Group" "alice"
  let wPending := w0.inviteAndAccept gid 0 1 "bob"
  let statusPending := (wPending.nodes[1]?.map fun nd => gLayer.status nd.state wPending.now).getD ""
  let statusHandshaked := match wPending.chat? 1 gid with
    | none => ""
    | some c =>
      let k0 := wPending.selfKey 0 gid
      (c.modifyPeer k0 ({ · with handshaked := true, confirmed := false })).statusLines wPending.now
  let w := wPending.run 3000
  let alice := w.chat? 0 gid
  let bob := w.chat? 1 gid
  [ equal "founder is connected at once" (alice.map (·.state)) (some .connected)
  , holds "status keeps State.connecting" (containsSub statusPending "State.connecting")
  , holds "status keeps unanswered addr" (containsSub statusPending " unanswered addr")
  , holds "status keeps handshaked" (containsSub statusHandshaked " handshaked ")
  , holds "invited member joined" (has (w.events 1) fun | .joined g => g == gid | _ => false)
  , equal "member knows group name" (bob.bind (·.shared) |>.map (·.state.name)) (some (text "Group"))
  , equal "member has settings version 1" (bob.map (·.effectiveStateVersion)) (some 1)
  , equal "both count two members" (w.countOf 0 gid, w.countOf 1 gid) (2, 2)
  , holds "founder heard peerJoined" (has (w.events 0) fun | .peerJoined .. => true | _ => false)
  , equal "names are known"
      (alice.map (·.confirmed.map (·.nick)), bob.map (·.confirmed.map (·.nick)))
      (some #[text "bob"], some #[text "alice"])
  , equal "member knows founder role" (w.roleOf 1 0 gid) (some .founder)
  , equal "member is a user" (bob.map (·.role)) (some .user)
  , equal "member checksums agree" (alice.map (·.peersChecksum)) (bob.map (·.peersChecksum))
  , equal "rank checksums agree" (alice.map (·.pingRoles)) (bob.map (·.pingRoles))
  , holds "join invariants and fire law hold" w.healthy ]

private def threeChecks : List Check :=
  let (w, gid) := mkThree
  let counts := (List.range 3).map fun i => w.countOf i gid
  let w := w.clearEvents
  let (w, sent) := w.call 2 (.sendMessage gid false (text "hello"))
  let long := ByteArray.mk (Array.replicate 1300 65)
  let w := (w.call_ 0 (.sendMessage gid false long)).run 500
  let w := (w.call_ 1 (.sendPrivate gid (w.selfKey 2 gid) true (text "psst"))).run 500
  let pmMax := ByteArray.mk (Array.replicate maxPrivateMessage 66)
  let pmTooBig := ByteArray.mk (Array.replicate (maxPrivateMessage + 1) 66)
  let (w, pmOk) := w.call 1 (.sendPrivate gid (w.selfKey 2 gid) false pmMax)
  let (w, pmBad) := w.call 1 (.sendPrivate gid (w.selfKey 2 gid) false pmTooBig)
  let (w, ignBad) := w.call 0 (.setIgnored gid zeroMKey true)
  let w := w.call_ 0 (.setIgnored gid (w.selfKey 1 gid) true)
  let w := w.call_ 1 (.sendCustom gid true (text "ping"))
  [ equal "member invited by member meets founder" counts [3, 3, 3]
  , holds "message send succeeds" (sent.any isOk)
  , holds "message reaches founder" (has (w.events 0) (isMessage (text "hello")))
  , holds "message reaches bob" (has (w.events 1) (isMessage (text "hello")))
  , holds "long fragmented message arrives whole" (has (w.events 2) (isMessage long))
  , holds "private message reaches target"
      (has (w.events 2) fun | .privateMessage _ _ true t _ => t == text "psst" | _ => false)
  , holds "private message skips others"
      (!has (w.events 0) fun | .privateMessage .. => true | _ => false)
  , holds "1367-byte private message accepted and delivered"
      (pmOk.any isOk && has (w.events 2) fun | .privateMessage _ _ false t _ => t == pmMax | _ => false)
  , equal "1368-byte private message rejected" (pmBad.bind err?) (some .tooLong)
  , equal "setIgnored rejects unknown member" (ignBad.bind err?) (some .unknownMember)
  , holds "ignored peer custom packet dropped"
      (!has (w.events 0) fun | .custom .. => true | _ => false)
  , holds "non-ignoring peer gets custom packet"
      (has (w.events 2) fun | .custom _ _ true d => d == text "ping" | _ => false)
  , holds "three-member invariants hold" w.healthy ]

private def topicChecks : List Check :=
  let (w, gid) := mkThree
  let w := (w.run 13000).clearEvents
  let w := (w.call_ 0 (.setTopic gid (text "cats"))).run 500
  let (w, denied) := w.call 1 (.setTopic gid (text "dogs"))
  let w2 := (w.call_ 0 (.setTopicLock gid false)).run 500
  let w3 := (w2.call_ 1 (.setTopic gid (text "dogs"))).run 500
  let w4 := (w3.call_ 0 (.setTopicLock gid true)).run 500
  let w5 := (w4.inviteAndAccept gid 2 3 "dave").run 15000
  [ holds "founder topic reaches member"
      (has (w.events 1) fun | .topic _ (some _) t => t == text "cats" | _ => false)
  , equal "all have founder topic"
      ((List.range 3).map fun i => (w.chat? i gid).map (·.topicBytes))
      (List.replicate 3 (some (text "cats")))
  , equal "user denied while topic locked" (denied.bind err?) (some .permissions)
  , holds "members hear lock lifted"
      (has (w2.events 2) fun | .topicLock _ false => true | _ => false)
  , equal "user sets unlocked topic"
      ((List.range 3).map fun i => (w3.chat? i gid).map (·.topicBytes))
      (List.replicate 3 (some (text "dogs")))
  , holds "relock keeps topic"
      ((List.range 3).all fun i =>
        (w4.chat? i gid).any fun c => c.topicBytes == text "dogs" && c.topicLocked)
  , equal "late joiner gets topic" ((w5.chat? 3 gid).map (·.topicBytes)) (some (text "dogs"))
  , holds "late joiner gets no topic event on join"
      (!has (w5.events 3) fun | .topic .. => true | _ => false)
  , equal "late joiner sees four members" (w5.countOf 3 gid) 4
  , holds "topic invariants hold" w5.healthy ]

private def rankChecks : List Check :=
  let (w, gid) := mkThree
  let w := w.clearEvents
  let k0 := w.selfKey 0 gid
  let k1 := w.selfKey 1 gid
  let k2 := w.selfKey 2 gid
  let founderSig := (w.chat? 0 gid).map (·.selfKey.signing)
  let w1 := (w.call_ 0 (.setRole gid k1 .moderator)).run 500
  let w2 := (w1.call_ 1 (.setRole gid k2 .observer)).run 500
  let (w2, mute) := w2.call 2 (.sendMessage gid false (text "x"))
  let w3 := (w2.call_ 1 (.setRole gid k2 .user)).run 500
  let (w3, notAllowed) := w3.call 1 (.setRole gid k2 .moderator)
  let w4 := (w3.call_ 0 (.setRole gid k1 .user)).run 500
  let (w5, kickRes) := w4.clearEvents.call 0 (.kick gid k2)
  let w5 := w5.run 500
  let (w5, badLimit) := w5.call 0 (.setPeerLimit gid 0)
  let credsSigner := (w4.chat? 2 gid).bind (·.moderation.credentials) |>.map (·.signer)
  [ equal "moderator role visible to all"
      ((w1.chat? 1 gid).map (·.role), w1.roleOf 0 1 gid, w1.roleOf 2 1 gid)
      (some .moderator, some .moderator, some .moderator)
  , holds "members hear promotion"
      (has (w1.events 2) fun | .moderation _ s t .moderator => s == k0 && t == k1 | _ => false)
  , equal "settings carry moderator hash"
      ((w1.chat? 2 gid).bind (·.shared) |>.map (·.state.modListHash))
      ((w1.chat? 0 gid).map (·.moderation.moderatorsHash))
  , equal "moderator makes observer"
      ((w2.chat? 2 gid).map (·.role), w2.roleOf 0 2 gid, w2.roleOf 1 2 gid)
      (some .observer, some .observer, some .observer)
  , equal "observer cannot speak" (mute.bind err?) (some .muted)
  , equal "sanction versions match"
      ((List.range 3).map fun i => (w2.chat? i gid).map (·.moderation.credentialsVersion))
      [some 2, some 2, some 2]
  , equal "observer is freed"
      ((w3.chat? 2 gid).map (·.role), w3.roleOf 0 2 gid) (some .user, some .user)
  , equal "moderator cannot promote moderator" (notAllowed.bind err?) (some .permissions)
  , equal "founder demotes moderator"
      ((w4.chat? 1 gid).map (·.role), w4.roleOf 2 1 gid) (some .user, some .user)
  , equal "demotion adopts empty-list credentials signer" credsSigner founderSig
  , equal "rank checksums agree after demotion"
      ((List.range 3).map fun i => (w4.chat? i gid).map (·.pingRoles))
      (List.replicate 3 ((w4.chat? 0 gid).map (·.pingRoles)))
  , equal "kick returns kicked ExitedPeer"
      ((kickRes.bind ok?).join.map (·.exit)) (some .kicked)
  , holds "kick removes peer from kicker saved list"
      (!((w5.chat? 0 gid).any fun c => c.saved.any (·.key == k2)))
  , equal "kicked member is disconnected with endpoint closed"
      ((w5.chat? 2 gid).map fun c => (c.state, c.endpoint.isNone, c.peers.isEmpty, c.searching))
      (some (.disconnected, true, true, false))
  , holds "kicked member hears kick"
      (has (w5.events 2) fun | .moderation _ s t .kick => s == k0 && t == k2 | _ => false)
  , equal "others continue with two members" (w5.countOf 0 gid, w5.countOf 1 gid) (2, 2)
  , holds "other member hears kick"
      (has (w5.events 1) fun | .moderation _ s t .kick => s == k0 && t == k2 | _ => false)
  , equal "setPeerLimit 0 rejected" (badLimit.bind err?) (some .invalidArg)
  , holds "rank invariants hold" w5.healthy ]

private def lifeChecks : List Check :=
  let (w, gid) := mkThree
  let w := w.clearEvents
  let w1 := (w.call_ 1 (.setNick gid (text "robert"))).run 300
  let w1 := (w1.call_ 1 (.setStatus gid .busy)).run 300
  let w2 := (w1.call_ 0 (.setPeerLimit gid 7)).run 300
  let beforeWakes := w2.wakeups
  let w3 := w2.clearEvents.run 320000
  let quietWakes := w3.wakeups - beforeWakes
  let w3 := (w3.call_ 2 (.sendMessage gid false (text "still here"))).run 500
  let w4 := (w3.clearEvents.call_ 1 (.leave gid (text "bye"))).run 500
  let w5 := (w4.setOnline 2 false).clearEvents.run 70000
  [ holds "new nick is heard"
      (has (w1.events 0) fun | .peerNick _ _ n => n == text "robert" | _ => false)
  , holds "new status is heard"
      (has (w1.events 2) fun | .peerStatus _ _ .busy => true | _ => false)
  , holds "new peer limit is heard"
      (has (w2.events 2) fun | .peerLimit _ 7 => true | _ => false)
  , equal "settings version incremented"
      ((List.range 3).map fun i => (w2.chat? i gid).map (·.effectiveStateVersion))
      [some 2, some 2, some 2]
  , equal "nobody lost over five quiet minutes"
      ((List.range 3).map fun i => w3.countOf i gid) [3, 3, 3]
  , holds "no 1 s polling during five quiet minutes" (quietWakes < 200)
  , holds "nobody exited during key rotation"
      (!has (w3.events 0) fun | .peerExited .. => true | _ => false)
  , holds "messages pass under rotated keys" (has (w3.events 0) (isMessage (text "still here")))
  , holds "leaving member is removed and keys dropped"
      ((w4.chat? 1 gid).isNone && w4.keyCounts 1 == (0, 0)
        && has (w4.events 1) fun | .removed g => g == gid | _ => false)
  , holds "others hear goodbye"
      (has (w4.events 0) fun
        | .peerExited _ _ .quit n m => n == text "robert" && m == text "bye"
        | _ => false)
  , holds "silent member times out"
      (has (w5.events 0) fun | .peerExited _ _ .timeout _ _ => true | _ => false)
  , equal "founder is alone" (w5.countOf 0 gid) 1
  , holds "life invariants hold" w5.healthy ]

private def dueChecks : List Check :=
  let (wIdle, gidIdle) := (World.new 1 (withContacts := false)).createGroup 0 .closed "Solo" "alice"
  let idleWake := wIdle.nodes[0]?.bind fun nd => gLayer.latest nd.state
  let (wOpen, gidOpen) := (World.new 2 (withContacts := false)).createGroup 0 .open_ "Open" "alice"
  let stranger : MKey := ⟨⟨ByteArray.mk (Array.replicate 32 7), rfl⟩⟩
  let anns := BoundedArray.truncate (cap := maxSentAnnounces)
    #[({ key := stranger, addr := some (addrOf 1) } : GroupAnnounce ByteArray)]
  let (wTry, _, _) := wOpen.runH 0 (gLayer.handleEvent (.inr (.inr (.inl (.groupAnnounces gidOpen anns)))))
  let (wTry, _) := wTry.wakeOneRaw 0
  let (wTry, _, _) := wTry.runH 0 gLayer.handleTimer
  let tryWake := wTry.nodes[0]?.bind fun nd => gLayer.latest nd.state
  let wDisc := wIdle.call_ 0 (.disconnect gidIdle)
  let discWake := wDisc.nodes[0]?.bind fun nd => gLayer.latest nd.state
  [ equal "idle closed group with no contacts never wakes" idleWake none
  , holds "group waits before retrying silent member" (tryWake.any (wTry.now < ·))
  , equal "disconnected group never wakes" discWake none
  , holds "due invariants hold" (wIdle.healthy && wTry.healthy && wDisc.healthy) ]

private def relayChecks : List Check :=
  let (w, gid) := (World.new 2 (relays := true)).createGroup 0 .closed "Group" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 200000
  let owners (w : World) (i : Nat) :=
    match w.chat? i gid with
    | none => []
    | some c => c.saved.items.toList.filterMap fun s =>
        s.relay.map fun r => (r.addr.port.toNat - 2000) / 10
  let seen := (List.range 20).foldl (init := (w, [], [])) fun (w, a, b) _ =>
    let w := w.run 15000
    (w, (a ++ owners w 0).eraseDups, (b ++ owners w 1).eraseDups)
  -- Relay-only exit ACK: bob leaves and receives the ACK immediately without
  -- waiting 12 s because alice sends the ACK before calling removePeer.
  let (wr, rgid) := (World.new 2 (relayOnly := true) (udp := false)).createGroup 0 .closed "R" "alice"
  let wr := (wr.inviteAndAccept rgid 0 1 "bob").run 3000
  let wrJoined := (wr.countOf 0 rgid, wr.countOf 1 rgid)
  -- Also test that unrouted OOB rejects a 0x5b data packet.
  let (wrMsg, _, msgWork) := wr.runQ 0 (gLayer.call (.sendMessage rgid false (text "oob-no")))
  let oobEvs := match (msgWork[0]? : Option Work), wrMsg.findEndpoint (wrMsg.selfKey 1 rgid) with
    | some (.relayed r s _ bytes), some (to, pid) =>
      let wAfter := wrMsg.clearEvents.hear to (.inl (.groupRelayed pid (.oob r s false) bytes))
      wAfter.events 1
    | _, _ => #[]
  let wr := { wr with nodes := wr.nodes.modify 0 fun nd =>
    { nd with lower := { nd.lower with trace := #[] } } }
  let wrLeft := wr.clearEvents.call_ 1 (.leave rgid (text "cya"))
  let aliceTrace := (wrLeft.nodes[0]?.map (·.lower.trace)).getD #[]
  [ equal "saved relay belongs to the peer, not the local node" (seen.2.1, seen.2.2) ([1], [0])
  , equal "relay-only peers join" wrJoined (2, 2)
  , holds "unrouted OOB drops 0x5b data packet" (!has oobEvs (isMessage (text "oob-no")))
  , holds "relay-only leaving peer removed immediately on ACK"
      ((wrLeft.chat? 1 rgid).isNone
        && has (wrLeft.events 1) fun | .removed g => g == rgid | _ => false)
  , equal "exit ACK sent before removePeer" aliceTrace #["send", "remove"]
  , holds "relay invariants hold" (seen.1.healthy && wrLeft.healthy) ]

private def lossChecks : List Check :=
  -- Losing every fourth datagram can hit the same packet again and again.
  let lost (k : Nat) : Bool := k * 2654435761 / 7 % 4 == 0
  let (w, gid) := ({ World.new 3 with lost }).createGroup 0 .closed "Group" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 30000
  let w := (w.inviteAndAccept gid 0 2 "carol").run 40000
  let w := w.clearEvents
  let w := (List.range 10).foldl (init := w) fun w n =>
    w.call_ 0 (.sendMessage gid false (text s!"m{n}"))
  let w := w.run 40000
  let got (i : Nat) := (w.events i).filterMap fun | .message _ _ _ t _ => some t | _ => none
  let want := (Array.range 10).map fun n => text s!"m{n}"
  [ equal "all meet with 25 percent datagram loss"
      ((List.range 3).map fun i => w.countOf i gid) [3, 3, 3]
  , equal "messages arrive once and in order at bob" (got 1) want
  , equal "messages arrive once and in order at carol" (got 2) want
  , holds "loss invariants hold" w.healthy ]

private def crossChecks : List Check :=
  let (w, gid) := (World.new 2).createGroup 0 .closed "Group" "alice"
  let w := w.inviteAndAccept gid 0 1 "bob"
  let w := { w with now := w.now + Duration.millis 100 }
  -- Drop bob's first handshake request so both send requests at once.
  let (w, _) := w.wakeOneRaw 1
  let w := { w with now := w.now + Duration.millis 3000 }
  let (w, first) := w.wakeOneRaw 0
  let (w, second) := w.wakeOneRaw 1
  let base := { w with datagrams := 0 }
  let both := first ++ second
  let met (dropIdx : Nat) :=
    let res := ({ base with lost := (· == dropIdx) }.pump both).run 4000
    (res.countOf 0 gid, res.countOf 1 gid, res.healthy)
  [ equal "both send handshake requests at once" both.size 2
  , equal "crossed handshake requests both connect" (met 0) (2, 2, true)
  , equal "crossed requests connect when one response is lost" (met 3) (2, 2, true) ]

private def passwordChecks : List Check :=
  let (w, gid) := (World.new 3).createGroup 0 .closed "Group" "alice"
  let w := w.call_ 0 (.setPassword gid (text "secret"))
  let w := (w.inviteAndAccept gid 0 1 "bob" "wrong").run 5000
  let w := (w.inviteAndAccept gid 0 2 "carol" "secret").run 5000
  -- Rejoin with a different password must not mutate the signed shared record.
  let origShared := (w.chat? 2 gid).bind (·.shared)
  let (wRe, _, _) := w.runQ 2 (gLayer.call (.rejoin gid (text "carol") (text "other")))
  let afterShared := (wRe.chat? 2 gid).bind (·.shared)
  let afterJoinPw := (wRe.chat? 2 gid).bind (·.joinPassword)
  [ holds "wrong password rejected"
      (has (w.events 1) fun | .rejected _ .password => true | _ => false)
  , equal "rejected member disconnected and cleaned up"
      ((w.chat? 1 gid).map fun c => (c.state, c.endpoint.isNone, c.peers.isEmpty, c.searching))
      (some (.disconnected, true, true, false))
  , holds "right password joins" (has (w.events 2) fun | .joined _ => true | _ => false)
  , equal "founder sees two members" (w.countOf 0 gid) 2
  , holds "rejoin keeps signed shared password intact"
      (origShared == afterShared && afterJoinPw == some (text "other"))
  , holds "password invariants hold" w.healthy ]

private def announceChecks : List Check :=
  let (w, gid) := (World.new 3).createGroup 0 .open_ "Open" "alice"
  let started := w.nodes[0]?.bind fun nd => nd.lower.searches[gid]?
  let founderKey := w.selfKey 0 gid
  -- Loopback address is kept when UDP is enabled, omitted when UDP is disabled.
  let lo := v4 127 0 0 1 33445
  let wLo := w.hear 0 (.inl (.selfAddr (some lo)))
  let loAnn := (wLo.nodes[0]?.bind fun nd => nd.lower.searches[gid]?).join
  let (wNoUdp, gidNo) := (World.new 1 (relays := true) (udp := false)).createGroup 0 .open_ "T" "a"
  let noUdpAnn := (wNoUdp.nodes[0]?.bind fun nd => nd.lower.searches[gidNo]?).join
  -- Bob joins via public announce (no contact invite).
  let w := w.call_ 1 (.join gid (text "bob") .empty)
  let anns := BoundedArray.truncate (cap := maxSentAnnounces)
    #[({ key := founderKey, addr := some (addrOf 0) } : GroupAnnounce ByteArray)]
  let w := (w.hear 1 (.inr (.inr (.inl (.groupAnnounces gid anns))))).run 5000
  -- Carol joins without announces. Her contacts don't tell her that they are in the group.
  let alone := (w.call_ 2 (.join gid (text "carol") .empty)).run 60_000
  let w2 := (alone.hear 2 (.inr (.inr (.inl (.groupAnnounces gid anns))))).run 5000
  -- Invite name longer than maxName is bounded to 48 bytes.
  let otherGId : GId :=
    ((FakeCrypto.entropyOfNat 12345).signSecretKey (role := .group)).1.publicKey
  let longName := ByteArray.mk (Array.replicate 100 90)
  let rawInv := ByteArray.mk #[contactInvite, inviteNew]
    ++ Wire.encode (InviteData.mk otherGId founderKey) ++ longName
  let wInv := w2.hear 0 (.inr (.inr (.inr (.internal (.contactPacket (identity 1) .group rawInv)))))
  let invNameLen := (wInv.nodes[0]?.bind (·.invites.back?)).map fun (_, _, n) => n.size
  [ holds "open group starts search immediately" (started.join.isSome)
  , equal "selfAddr change updates announce and keeps loopback"
      (loAnn.bind (·.announce.addr)) (some lo)
  , equal "UDP-disabled announce omits selfAddr and keeps relay"
      (noUdpAnn.map fun a => (a.announce.addr.isNone, a.announce.relay.isSome)) (some (true, true))
  , holds "member joins open group via announce"
      (has (w.events 1) fun | .joined _ => true | _ => false)
  , equal "joined member sees open privacy" ((w.chat? 1 gid).map (·.privacy)) (some .open_)
  , equal "a newcomer only finds an open group via announce"
      ([alone, w2].map fun w => has (w.events 2) fun | .joined _ => true | _ => false) [false, true]
  , equal "all three connect" ((List.range 3).map fun i => w2.countOf i gid) [3, 3, 3]
  , equal "invite name bounded to maxName" invNameLen (some maxName)
  , holds "announce invariants hold" w2.healthy ]

private def saveChecks : List Check :=
  let (w, gid) := mkThree
  let w := (w.call_ 0 (.setRole gid (w.selfKey 2 gid) .moderator)).run 500
  let (w, openId) := w.createGroup 0 .open_ "Pub" "alice"
  let (w, discId) := w.createGroup 0 .open_ "Off" "alice"
  let w := w.call_ 0 (.disconnect discId)
  let nd0 := w.nodes[0]?
  let nd1 := w.nodes[1]?
  let saved0 := (nd0.map fun nd => gLayer.save nd.state unixStart).getD {}
  let saved0 := { saved0 with unread := #[text "future-entry"] }
  let keys0 := (nd0.map (·.ctx.keys)).getD .empty
  let restored0 := mkNode 0 4 (saved := saved0) (keys := keys0)
  let saved1 := (nd1.map fun nd => gLayer.save nd.state unixStart).getD {}
  let keys1 := (nd1.map (·.ctx.keys)).getD .empty
  let restored1 := mkNode 1 4 (saved := saved1) (keys := keys1)
  let (_, one?) := w.call 1 (.saveOne gid)
  let rFounder := restored0.state.chats.get? gid
  let rOpen := restored0.state.chats.get? openId
  let rDisc := restored0.state.chats.get? discId
  let rBob := restored1.state.chats.get? gid
  let origBob := w.chat? 1 gid
  -- Rejoining the disconnected group opens an endpoint and starts search.
  let (_, stRe, loRe, _, _) := Handler.run runBelow
    (gLayer.call (.rejoin discId (text "alice") .empty)) restored0.state restored0.lower restored0.ctx
  [ equal "restored bob keys match"
      (rBob.map fun c => (c.chatKey, c.selfKey)) (origBob.map fun c => (c.chatKey, c.selfKey))
  , holds "restored bob shared state and signature match"
      ((rBob.bind (·.shared) |>.map fun s => (s.state, s.signature))
        == (origBob.bind (·.shared) |>.map fun s => (s.state, s.signature)))
  , holds "restored bob topic matches"
      ((rBob.bind (·.topic) |>.map fun t => (t.info, t.signature))
        == (origBob.bind (·.topic) |>.map fun t => (t.info, t.signature)))
  , equal "restored bob moderators match"
      (rBob.map (·.moderation.moderators)) (origBob.map (·.moderation.moderators))
  , equal "restored bob saved peers match"
      (rBob.map (·.saved.size)) (some 2)
  , equal "only founder keeps chatSign handle"
      (rBob.map (·.chatSign.isSome), rFounder.map (·.chatSign.isSome)) (some false, some true)
  , equal "unread entries preserved" restored0.state.unread #[text "future-entry"]
  , holds "saveOne returns saved group" one?.join.isSome
  , holds "active open group opens endpoint and starts search on init"
      ((rOpen.any (·.endpoint.isSome)) && restored0.lower.searches.contains openId)
  , holds "disconnected group stays without endpoint until rejoin"
      ((rDisc.any fun c => c.state == .disconnected && c.endpoint.isNone)
        && !restored0.lower.searches.contains discId)
  , holds "rejoin opens endpoint and starts search for disconnected open group"
      (((stRe.chats.get? discId).any (·.endpoint.isSome)) && loRe.searches.contains discId)
  , holds "restored indices valid" (restored0.state.indicesValid && restored1.state.indicesValid) ]

private def deliveryChecks : List Check :=
  -- 1. Delivers safety and progress over loss, duplication, reordering, and
  -- missing-packet resends across several seeds.
  let payloads : List (UInt8 × ByteArray) :=
    (List.range 12).map fun i =>
      let len := if i % 3 == 0 then 1200 else if i % 3 == 1 then 501 else 10 + i
      (dataCustom, ByteArray.mk (Array.ofFn fun (j : Fin len) => ((i * 17 + j.val) % 251).toUInt8))
  let schedule : Array Nat := #[0, 1, 2, 3, 4, 5, 8, 16, 32]
  let seeds : List UInt64 := [1, 2, 7, 42, 100, 1337, 99991, 20261222]
  let stepRng (r : UInt64) : UInt64 := r * 6364136223846793005 + 1442695040888963407
  let runSeed (seed : UInt64) : UInt64 × Bool × Bool × Bool := Id.run do
    let mut tx : GDelivery := {}
    let mut rx : GDelivery := {}
    let mut flight : Array (Outgoing ByteArray Sec) := #[]
    let mut handed : Array (UInt8 × ByteArray) := #[]
    let mut ok := true
    let mut rng : UInt64 := seed
    for (k, d) in payloads do
      if let some (tx', parts) := tx.send start k d then
        tx := tx'
        flight := flight ++ parts
    for h : round in [:schedule.size] do
      let now := start + Duration.seconds schedule[round]
      if round > 0 then
        let (tx', again) := tx.resend now
        tx := tx'
        flight := flight ++ again
      let faulty := round < 4
      -- Alternate order across send rounds so each seed sees both orders under faults.
      let batch := if (round + seed.toNat) % 2 == 1 then flight.reverse else flight
      flight := #[]
      let mut acks : Array UInt64 := #[]
      let mut nacks : Array UInt64 := #[]
      for pkt in batch do
        rng := stepRng rng
        let drop := faulty && (rng >>> 32) % 3 == 0
        let dup := faulty && (rng >>> 32) % 5 == 0
        let copies := if drop then 0 else if dup then 2 else 1
        for _ in [0:copies] do
          let (rx', arr) := rx.receive pkt.type pkt.number pkt.data
          rx := rx'
          match arr with
          | .deliver k d =>
            handed := handed.push (k, d)
            acks := acks.push pkt.number
          | .fragmentAck | .duplicate | .early true => acks := acks.push pkt.number
          | .early false | .invalid => pure ()
          for _ in [0:64] do
            let some (n, type, data) := rx.nextAhead | break
            let (rx', arr) := rx.receive type n data
            rx := rx'
            if let .deliver k d := arr then handed := handed.push (k, d)
          let (rx', missing) := rx.requestMissing now
          rx := rx'
          nacks := nacks ++ missing
          ok := ok && Framework.deliversBool payloads handed.toList
      for n in acks do
        rng := stepRng rng
        if !faulty || (rng >>> 32) % 4 != 0 then
          tx := tx.acknowledged now n
      for wanted in nacks do
        rng := stepRng rng
        if !faulty || (rng >>> 32) % 4 != 0 then
          if let some (tx', parts) := tx.answerRequest? now wanted then
            tx := tx'
            flight := flight ++ parts
    return (seed, ok, handed.toList == payloads, tx.allAcknowledged)
  let seedRuns := seeds.map runSeed
  let unsafeSeeds := seedRuns.filterMap fun (s, ok, _, _) => if ok then none else some s
  let undeliveredSeeds := seedRuns.filterMap fun (s, _, d, _) => if d then none else some s
  let unackedSeeds := seedRuns.filterMap fun (s, _, _, a) => if a then none else some s
  -- 2. Fragment buffer OOM cap and recovery without deadlock.
  let (maxFrag, sawInvalid, termInvalid, afterOk) := Id.run do
    let mut rx : GDelivery := {}
    let mut peak := 0
    let mut bad := false
    let chunk := ByteArray.mk (Array.replicate 1000 0x41)
    for i in [1:201] do
      let (rx', arr) := rx.receive dataFragment i.toUInt64 chunk
      rx := rx'
      peak := max peak rx.fragmentBytes
      if arr == .invalid then bad := true
    let (rx', termArr) := rx.receive dataFragment 201 .empty
    let (_, nextArr) := rx'.receive dataCustom 202 (text "ok")
    return (peak, bad, termArr == .invalid, nextArr == .deliver dataCustom (text "ok"))
  -- 3. Nested dataFragment and dataHandshakeAck rejected on assemble.
  let rejectInner (inner : UInt8) : Bool :=
    let rx : GDelivery := {}
    let (rx, _) := rx.receive dataFragment 1 (ByteArray.mk #[inner, 1, 2])
    let (rx, arr) := rx.receive dataFragment 2 .empty
    let (_, next) := rx.receive dataCustom 3 (text "hi")
    arr == .invalid && next == .deliver dataCustom (text "hi")
  -- 4. ahead fragment-bypass fix.
  let (aheadPeak, aheadEnd) := Id.run do
    let mut rx : GDelivery := {}
    let mut peak := 0
    for i in [0:1500] do
      let base : UInt64 := (2 * i + 1).toUInt64
      let (r1, _) := rx.receive dataCustom (base + 1) (text "x")
      let (r2, _) := r1.receive dataFragment base (ByteArray.mk #[dataCustom, 9])
      let (r3, _) := r2.receive dataFragment (base + 1) .empty
      rx := r3
      peak := max peak (max r1.ahead.size (max r2.ahead.size r3.ahead.size))
    return (peak, rx.ahead.size)
  -- 5. unacked sequence-number span < deliveryWindow.
  let (spanBlocked, spanFreed) := Id.run do
    let mut tx : GDelivery := {}
    match tx.send start dataCustom (text "first") with
    | some (t, _) => tx := t
    | none => pure ()
    for _ in [0:deliveryWindow - 2] do
      if let some (t, parts) := tx.send start dataCustom (text "p") then
        tx := parts.foldl (fun acc p => acc.acknowledged start p.number) t
    let blocked := (tx.send start dataCustom (text "over")).isNone
    let txFreed := tx.acknowledged start 1
    let freed := (txFreed.send start dataCustom (text "over")).isSome
    return (blocked, freed)
  -- 6. Oversized send rejected.
  let tooBig := (({} : GDelivery).send start dataCustom
    (ByteArray.mk (Array.replicate (maxDataSize + 1) 0))).isNone
  -- 7. Clock-jump resend fire law.
  let (jump20, jumpHuge) :=
    match ({} : GDelivery).send start dataCustom (text "j") with
    | none => (false, false)
    | some (tx, _) =>
      let (t1, _) := tx.resend (start + Duration.seconds 20)
      let (t2, _) := tx.resend (start + Duration.seconds 1_000_000_000)
      ( t1.resendDue == some (start + Duration.seconds 32)
      , t2.resendDue.any (start + Duration.seconds 1_000_000_000 < ·) )
  [ equal "Delivery satisfies Delivers prefix safety" unsafeSeeds []
  , equal "Delivery delivers all packets and fragments" undeliveredSeeds []
  , equal "Delivery acknowledges all sent packets" unackedSeeds []
  , holds "fragment buffer stays within 50001 bytes" (maxFrag ≤ maxFragmentBuffer && sawInvalid)
  , holds "oversized fragment run terminates without deadlock" (termInvalid && afterOk)
  , holds "nested dataFragment rejected" (rejectInner dataFragment)
  , holds "fragmented dataHandshakeAck rejected" (rejectInner dataHandshakeAck)
  , equal "ahead fragment bypass leaves zero orphans" (aheadPeak, aheadEnd) (1, 0)
  , equal "unacked sequence span enforced below deliveryWindow" (spanBlocked, spanFreed) (true, true)
  , holds "oversized payload rejected by Delivery.send" tooBig
  , equal "resend advances past clock jumps" (jump20, jumpHuge) (true, true) ]

/-- Test the requests for lost packets and the answers. -/
private def lostPacketChecks : List Check :=
  let ms (n : Nat) : Time := start + Duration.millis n
  let nats (numbers : Array UInt64) : List Nat := numbers.toList.map (·.toNat)
  -- Receive these packets.
  let gets (l : GDelivery) (packets : List Nat) : GDelivery :=
    packets.foldl (init := l) fun l n =>
      (List.range 64).foldl (init := (l.receive dataCustom n.toUInt64 (text "x")).1) fun l _ =>
        l.nextAhead.elim l fun (n, type, data) => (l.receive type n data).1
  let asks (l : GDelivery) (time : Nat) : GDelivery × List Nat :=
    let (l, missing) := l.requestMissing (ms time)
    (l, nats missing)
  let (asked, first) := asks (gets {} [1, 3, 4, 50]) 0
  let (filled, next) := asks (gets asked [2]) 100
  let from5 := (List.range 32).map (· + 5)
  -- Send a short message and a long one in four parts.
  let long := ByteArray.mk (Array.replicate 1200 0x61)
  let sends (l : GDelivery) (data : ByteArray) : GDelivery :=
    (l.send start dataCustom data).elim l (·.1)
  let sent := sends (sends {} (text "hi")) long
  let answers (l : GDelivery) (time number : Nat) : GDelivery × List Nat :=
    (l.answerRequest? (ms time) number.toUInt64).elim (l, []) fun (l, parts) =>
      (l, nats (parts.map (·.number)))
  let resends (l : GDelivery) (time : Nat) : GDelivery × List Nat :=
    let (l, parts) := l.resend (ms time)
    (l, nats (parts.map (·.number)))
  let answered := (answers sent 100 1).1
  -- Only the first message arrives.
  let stuck := sent.acknowledged (ms 40) 1
  let again := (resends stuck 620).1
  -- Receive the parts of the long message in reverse order.
  let parts := ((({} : GDelivery).send start dataCustom long).elim #[] (·.2)).reverse
  let reversed := parts.foldl (init := (({} : GDelivery), #[])) fun (l, out) part =>
    let (l, arrival) := l.receive part.type part.number part.data
    (List.range 4).foldl (init := (l, out.push arrival)) fun (l, out) _ =>
      l.nextAhead.elim (l, out) fun (n, type, data) =>
        let (l, arrival) := l.receive type n data
        (l, out.push arrival)
  [ equal "asks for all missing packets, but not for too many" first (2 :: from5.dropLast)
  , equal "asks for the next one when one arrives" next [36]
  , equal "asks again after a second" ((asks filled 999).2, (asks filled 1000).2) ([], from5)
  , equal "sends a packet again at once, with the fragments after it" (answers sent 100 1).2
      [1, 2, 3, 4, 5]
  , equal "but the same packet only every half second"
      ((answers answered 599 1).2, (answers answered 600 1).2) ([], [1, 2, 3, 4, 5])
  , equal "sends only one packet to a member that keeps early ones"
      (answers (sent.acknowledged (ms 40) 4) 100 2).2 [2]
  , equal "sends the oldest packet again if the answer takes too long"
      ((resends stuck 619).2, (resends stuck 620).2) ([], [2, 3, 4, 5])
  , equal "waits twice as long each time" ((resends again 1199).2, (resends again 1200).2)
      ([], [2, 3, 4, 5])
  , holds "puts early fragments together"
      (reversed.2 == #[.early true, .early true, .early true, .fragmentAck, .fragmentAck,
        .fragmentAck, .deliver dataCustom long]) ]

/-- Lose every twentieth datagram while a member writes a lot. -/
private def lossyGroupChecks : List Check :=
  let (w, gid) := (World.new 2).createGroup 0 .closed "Lossy" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 60_000
  let mix (n : Nat) : Nat :=
    let x := n * 0x9e3779b97f4a7c15 % 2 ^ 64
    (x ^^^ (x >>> 32)) * 0xbf58476d1ce4e5b9 % 2 ^ 64 >>> 40
  let w := { w.clearEvents with latency := some fun _ => .millis 20, lost := (mix · % 20 == 0) }
  let long (n : Nat) : ByteArray := ByteArray.mk (Array.replicate 1200 n.toUInt8)
  let said := (List.range 100).map (fun n => text s!"message {n}") ++ (List.range 20).map long
  let after := (said.foldl (init := w) fun w msg => w.call_ 0 (.sendMessage gid false msg)).run 3000
  let heard := (after.events 1).toList.filterMap fun
    | .message _ _ _ msg _ => some msg
    | _ => none
  [ holds "the network loses packets" ((List.range 200).any fun n => w.lost (w.datagrams + n))
  , equal "many messages arrive within seconds when packets get lost, also long ones"
      (heard.length, heard == said) (120, true) ]

private def moderationChecks : List Check :=
  let e := FakeCrypto.entropyOfNat 999
  let (fSk, e) := e.signSecretKey (role := .member)
  let (mSk, e) := e.signSecretKey (role := .member)
  let (uSk, e) := e.signSecretKey (role := .member)
  let (t1Sk, e) := e.secretKey (role := .member)
  let (t2Sk, _) := e.secretKey (role := .member)
  let signWith (sk : SignSecretKey Sec .member) (msg : ByteArray) : Id (Option (Signature ByteArray)) :=
    some (sk.sign msg)
  let base : Moderation ByteArray := { founder := some fSk.publicKey }
  let dedupSize :=
    ((base.addModerator mSk.publicKey).bind (·.addModerator mSk.publicKey)).map (·.moderators.size)
  let withMod := (base.addModerator mSk.publicKey).getD base
  let (withObs, s1?) := match withMod.makeObserver mSk.publicKey (signWith mSk) t1Sk.publicKey with
    | some (m, s) => (m, some s)
    | none => (withMod, none)
  let unauthFree := withObs.freeObserver uSk.publicKey (signWith uSk) t1Sk.publicKey
  let freed := (withObs.freeObserver mSk.publicKey (signWith mSk) t1Sk.publicKey).getD withObs
  let demoted := (freed.removeModerator mSk.publicKey).getD freed
  let adopted := demoted.adopt fSk.publicKey (signWith fSk) mSk.publicKey
  -- Unsorted sanction list order preservation.
  let s2 : Sanction ByteArray :=
    ⟨fSk.publicKey, 1, t2Sk.publicKey,
      fSk.sign (Sanction.signedBytes fSk.publicKey 1 t2Sk.publicKey)⟩
  let s1 := s1?.getD s2
  let rev := if compare s1.signature s2.signature == .gt then #[s1, s2] else #[s2, s1]
  let revCap := BoundedArray.truncate (cap := maxSanctions) rev
  let uHash := Moderation.sanctionsHash revCap 10 false
  let uCreds : Credentials ByteArray :=
    { version := 10, hash := uHash, checksum := uHash.checksum
      signer := fSk.publicKey, signature := fSk.sign uHash.bytes.data }
  let uList : SanctionList ByteArray := ⟨revCap, uCreds⟩
  let applied := withMod.setSanctions uList
  let preserved := applied.sanctions.items == rev
    && withMod.listValid ⟨applied.sanctions, uCreds⟩ true
  -- 32-bit wrap from 0xffffffff to 0.
  let atMax : Moderation ByteArray :=
    { base with credentials := some { uCreds with version := 0xffffffff } }
  let wrapped := atMax.sign fSk.publicKey (signWith fSk)
  let wrapOk := match wrapped.bind (·.credentials) with
    | some c =>
      c.version == 0 && atMax.shouldReplace c
        && atMax.credentialsValid .empty c true
        && (wrapped.any fun wm => wm.hasCredentials && !wm.shouldReplace { c with version := 0xffffffff })
    | none => false
  -- Non-canonical SharedState padding preserved by SignedShared.codec.
  let ss : SharedState ByteArray :=
    { version := 1, founder := ⟨(fSk.boxKey (β := ByteArray)).publicKey, fSk.publicKey⟩, maxPeers := 10
      name := text "hi", privacy := .open_, password := .empty
      modListHash := Hash32.zero, topicLock := 0, voice := .all }
  let raw := Wire.encode (β := ByteArray) ss
  -- Byte offset 4 + 64 + 2 + 2 + 10 = 82 sits inside the unused name padding.
  let dirty := if h : 82 < raw.size then raw.set 82 0x7f h else raw
  let sig := fSk.sign dirty
  let wire := sig.bytes.data ++ dirty
  let roundTrip := (SignedShared.codec.decode wire).map SignedShared.codec.encode
  [ equal "addModerator deduplicates" dedupSize (some 1)
  , equal "makeObserver uses fixed timestamp 1" (s1?.map (·.time)) (some 1)
  , holds "freeObserver rejects non-moderator" unauthFree.isNone
  , equal "adopt re-signs credentials when 0 sanctions remain"
      (adopted.map fun (m, ch) => (ch, m.credentials.map (·.signer)))
      (some (true, some fSk.publicKey))
  , holds "setSanctions preserves unsorted-hash order" preserved
  , holds "credentials version wraps 0xffffffff to 0 with hasCredentials" wrapOk
  , equal "SignedShared preserves non-canonical padding" roundTrip (some wire) ]

/-- Fill the send window of member `fromIdx` towards `toIdx` in one step. Returns the
packets without delivering them. -/
private def fillWindowCapture (w : World) (gid : GId) (fromIdx toIdx : Nat) :
    World × Array Work :=
  let target := w.selfKey toIdx gid
  let send (text : ByteArray) := do
    return isOk (← gLayer.call (.sendPrivate gid target false text))
  let (w, _, work) := w.runQ fromIdx do
    for _ in [0:520] do
      if !(← send (.mk (Array.replicate 1300 0x55))) then break
    for _ in [0:8] do
      if !(← send (text "x")) then break
  (w, work)

private def fillWindow (w : World) (gid : GId) (fromIdx toIdx : Nat) : World :=
  (fillWindowCapture w gid fromIdx toIdx).1

private def partialFailureChecks : List Check :=
  let (w, gid) := mkThree
  let k1 := w.selfKey 1 gid
  let w := (w.setOnline 1 false).clearEvents
  let w := fillWindow w gid 0 1
  let (w, pmRes) := w.call 0 (.sendPrivate gid k1 false (text "no"))
  let (w, cpRes) := w.call 0 (.sendCustomPrivate gid k1 true (text "no"))
  let (w, msgRes) := w.call 0 (.sendMessage gid false (text "half"))
  let (w, custRes) := w.call 0 (.sendCustom gid true (text "chalf"))
  let w2 := fillWindow (w.setOnline 2 false) gid 0 2
  let (w2, msgAllFull) := w2.call 0 (.sendMessage gid false (text "none"))
  let (w2, custAllFull) := w2.call 0 (.sendCustom gid true (text "none"))
  [ equal "sendPrivate returns full" (pmRes.bind err?) (some .full)
  , equal "sendCustomPrivate returns full" (cpRes.bind err?) (some .full)
  , equal "sendMessage reports skipped member"
      ((msgRes.bind ok?).map (·.skipped)) (some #[k1])
  , holds "sendMessage still reaches member with room"
      (has (w.events 2) (isMessage (text "half")))
  , equal "sendCustom reports skipped member" (custRes.bind ok?) (some #[k1])
  , equal "sendMessage returns full when 0 of N fit" (msgAllFull.bind err?) (some .full)
  , equal "sendCustom returns full when 0 of N fit" (custAllFull.bind err?) (some .full)
  , holds "partial-failure invariants hold" w2.healthy ]

private def backpressureChecks : List Check :=
  let (w, gid) := (World.new 2).createGroup 0 .closed "BP" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 3000
  let k0 := w.selfKey 0 gid
  let k1 := w.selfKey 1 gid
  let recvBefore := (w.chat? 1 gid).bind (·.peer? k0) |>.map (·.delivery.received)
  let w := (w.setRoom 1 0).clearEvents
  let w := w.call_ 0 (.sendMessage gid false (text "hold-me"))
  let w := w.call_ 0 (.sendCustom gid false (text "drop-unreliable"))
  let recvHeld := (w.chat? 1 gid).bind (·.peer? k0) |>.map (·.delivery.received)
  let unacked0 := (w.chat? 0 gid).bind (·.peer? k1) |>.map (·.delivery.unacked.size)
  let heldEvents := (w.events 1).size
  -- unreliableAck is still processed by bob while clientWindow is 0.
  let w := w.call_ 1 (.sendMessage gid false (text "from-bob"))
  let bobAcked := (w.chat? 1 gid).bind (·.peer? k0) |>.map (·.delivery.allAcknowledged)
  -- Restore room and let alice retransmit.
  let w := (w.setRoom 1 100).run 3000
  let gotShort := has (w.events 1) (isMessage (text "hold-me"))
  let gotUnreliable := has (w.events 1) fun | .custom .. => true | _ => false
  -- Fragmented message held at trailing empty fragment keeps frag intact.
  let long := ByteArray.mk (Array.replicate 1300 0x42)
  let w := (w.setRoom 1 0).clearEvents
  let w := w.call_ 0 (.sendMessage gid false long)
  let fragKept := (w.chat? 1 gid).bind (·.peer? k0) |>.any fun p =>
    p.delivery.inFragment && p.delivery.fragmentBytes == 1 + 1 + 4 + 1300
  let fragHeldEvs := (w.events 1).size
  let w := (w.setRoom 1 100).run 3000
  let gotLong := has (w.events 1) (isMessage long)
  -- Out-of-order ahead packet sets waiting and drains when room returns.
  let w := (w.setRoom 1 1).clearEvents
  let (w, _, wk1) := w.runQ 0 (gLayer.call (.sendMessage gid false (text "first")))
  let (w, _, wk2) := w.runQ 0 (gLayer.call (.sendMessage gid false (text "second")))
  let w := w.pump (wk2 ++ wk1)
  let waitingBefore := w.nodes[1]?.any fun nd => gLayer.buffered nd.state
  let gotFirstOnly := has (w.events 1) (isMessage (text "first"))
    && !has (w.events 1) (isMessage (text "second"))
  let w := w.setRoom 1 10
  let (w, _, dWork) := w.runH 1 gLayer.drain
  let w := w.pump dWork
  let waitingAfter := w.nodes[1]?.any fun nd => gLayer.buffered nd.state
  let gotSecond := has (w.events 1) (isMessage (text "second"))
  [ equal "received not advanced when held" recvHeld recvBefore
  , equal "held message stays unacked" unacked0 (some 1)
  , equal "no events emitted at clientWindow 0" heldEvents 0
  , equal "unreliableAck still handled at clientWindow 0" bobAcked (some true)
  , holds "held message arrives after room returns" gotShort
  , holds "unreliable custom packet stays dropped" (!gotUnreliable)
  , holds "trailing fragment hold keeps reassembly buffer" (fragKept && fragHeldEvs == 0)
  , holds "fragmented message completes on empty-fragment retry" gotLong
  , holds "ahead packet sets waiting when room hits 0" (waitingBefore && gotFirstOnly)
  , holds "drain delivers queued ahead packet and clears waiting" (gotSecond && !waitingAfter)
  , holds "backpressure invariants hold" w.healthy ]

private def lifecycleChecks : List Check :=
  let (w, gid) := (World.new 2).createGroup 0 .open_ "Life" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 3000
  let keysBefore := w.keyCounts 1
  -- stop
  let (wStop, _, stopWork) := w.clearEvents.runQ 1 gLayer.stop
  let wStop := wStop.pump stopWork
  let stopSaved := wStop.nodes[1]?.bind fun nd => (gLayer.save nd.state unixStart).chats[0]?
  -- disconnect
  let (wDisc, discRes) := w.clearEvents.call 1 (.disconnect gid)
  let discSaved := wDisc.nodes[1]?.bind fun nd => (gLayer.save nd.state unixStart).chats[0]?
  -- leave while peer offline, then timeout after 12 s
  let wOff := (w.setOnline 0 false).clearEvents
  let oldEndpoint := (wOff.chat? 1 gid).bind (·.endpoint)
  let oldSelf := wOff.selfKey 1 gid
  let (wLeave, leaveRes) := wOff.call 1 (.leave gid (text "bye"))
  let leaveSaved := (wLeave.nodes[1]?.map fun nd => (gLayer.save nd.state unixStart).chats.size).getD 9
  let (_, leaveList) := wLeave.call 1 .list
  let wExpired := wLeave.run 13000
  -- rejoin over .leaving opens a fresh EndpointId and drops old keys
  let (wRe, reRes) := wLeave.call 1 (.join gid (text "bob2") .empty)
  let newEndpoint := (wRe.chat? 1 gid).bind (·.endpoint)
  let newSelf := wRe.selfKey 1 gid
  let oldClosed := match oldEndpoint, wRe.nodes[1]? with
    | some p, some nd => nd.lower.closedEndpoints.contains p
    | _, _ => false
  -- setPrivacy returns whether privacy changed
  let (wPriv, p1) := w.call 0 (.setPrivacy gid .open_)
  let (_, p2) := wPriv.call 0 (.setPrivacy gid .closed)
  [ holds "stop notifies peer of exit"
      (has (wStop.events 0) fun | .peerExited _ _ .quit _ _ => true | _ => false)
  , equal "stop keeps connected state, save flag, and keys"
      ((wStop.chat? 1 gid).map (·.state), stopSaved.map (·.disconnected), wStop.keyCounts 1)
      (some .connected, some false, keysBefore)
  , equal "disconnect returns exited peer, saves disconnected, keeps keys"
      ((discRes.bind ok?).map (·.size), discSaved.map (·.disconnected), wDisc.keyCounts 1)
      (some 1, some true, keysBefore)
  , equal "leave enters async leaving and hides from save and list"
      ((leaveRes.bind ok?).map (·.removed), leaveSaved, leaveList, wLeave.keyCounts 1)
      (some false, 0, some #[], keysBefore)
  , holds "leaving expires after 12 s and drops keys"
      ((wExpired.chat? 1 gid).isNone && wExpired.keyCounts 1 == (0, 0)
        && has (wExpired.events 1) fun | .removed g => g == gid | _ => false)
  , holds "rejoin over leaving closes old endpoint and opens fresh endpoint and key"
      (reRes.any isOk && oldClosed && newEndpoint.isSome && newEndpoint != oldEndpoint
        && newSelf != oldSelf && wRe.keyCounts 1 == keysBefore)
  , equal "setPrivacy reports whether value changed" (p1.bind ok?, p2.bind ok?) (some false, some true)
  , holds "lifecycle invariants hold" (wStop.healthy && wDisc.healthy && wExpired.healthy && wRe.healthy) ]

/-- The key changes 300 seconds after two members met. Something gets in the way at that time. -/
private def lateRotationChecks : List Check :=
  let (w, gid) := (World.new 2).createGroup 0 .closed "Late" "alice"
  let w := ((w.inviteAndAccept gid 0 1 "bob").run 295_000).clearEvents
  let both (w : World) : List Nat := [0, 1].map (w.countOf · gid)
  let exits (w : World) : Bool :=
    [0, 1].any fun i => has (w.events i) fun | .peerExited .. => true | _ => false
  let sessions (w : World) := [0, 1].map fun i =>
    (w.chat? i gid).bind (·.peer? (w.selfKey (1 - i) gid)) |>.bind (·.shared) |>.map (·.secret)
  let say (i : Nat) (message : String) (w : World) : World :=
    w.call_ i (.sendMessage gid false (text message))
  -- Nobody can send anything for 20 seconds.
  let cut := (say 1 "from bob" (say 0 "from alice" { w with unplugged := [1] })).run 20_000
  let cut := { cut with unplugged := [] }.run 60_000
  -- The client of one member takes no messages for 20 seconds.
  let busy (i : Nat) : World × List Bool :=
    let messages := ["one", "two", "three"]
    let w := (messages.foldl (fun w m => (say (1 - i) m w).run 500) (w.setRoom i 0)).run 20_000
    let (w, _, work) := (w.setRoom i 100).runH i gLayer.drain
    let w := (w.pump work).run 60_000
    (w, messages.map fun m => has (w.events i) (isMessage (text m)))
  [ equal "a short outage doesn't end the session" (both cut, exits cut) ([2, 2], false)
  , equal "and both messages arrive" (has (cut.events 1) (isMessage (text "from alice")),
      has (cut.events 0) (isMessage (text "from bob"))) (true, true)
  , holds "the key changes after that" (sessions cut != sessions w && (sessions cut).all (·.isSome)) ]
  ++ [0, 1].flatMap fun i =>
    let (w, arrived) := busy i
    [ equal s!"a busy client {i} doesn't lose the other member" (both w, exits w) ([2, 2], false)
    , equal s!"or a message ({i})" arrived [true, true, true]
    , holds s!"late key change invariants hold ({i})" w.healthy ]

private def fireLawAndRotationChecks : List Check :=
  -- Clock jumps across active, unacked, and open groups.
  let (w, gid) := (World.new 2).createGroup 0 .open_ "Jump" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 3000
  let (w, _, _) := w.runQ 0 (gLayer.call (.sendMessage gid false (text "unacked")))
  let jump (w : World) (secs : Nat) : Bool :=
    let t := w.now + Duration.seconds secs
    let (w', _) := ({ w with now := t }).wakeOneRaw 0
    let earliest := w'.nodes[0]?.bind fun nd => gLayer.earliest nd.state
    w'.healthy && earliest.all (t < ·)
  -- Lost key-rotation response recovers via old-key retransmit.
  let (wr, rgid) := (World.new 2).createGroup 0 .closed "Rot" "alice"
  let wr := (wr.inviteAndAccept rgid 0 1 "bob").run 290000
  let initiator :=
    if (wr.chat? 0 rgid).bind (·.peer? (wr.selfKey 1 rgid)) |>.any (·.closer) then 0 else 1
  let responder := 1 - initiator
  let wr := { wr with now := wr.now + Duration.seconds 15 }
  let (wr, reqWork) := wr.wakeOneRaw initiator
  -- Deliver packets from the initiator to the responder and drop the replies (including the rotation response).
  let wr := reqWork.foldl (init := wr) fun acc item =>
    match item with
    | .datagram to src bytes =>
      let type := bytes[0]?.getD 0
      (acc.runH to (gLayer.handleEvent (.inl (.datagram .group type src none bytes)))).1
    | _ => acc
  let wr := wr.clearEvents.run 5000
  let wr := wr.call_ initiator (.sendMessage rgid false (text "after-lost-rot"))
  let wr := wr.call_ responder (.sendMessage rgid false (text "reply-after-rot"))
  -- UDP 0x5b routing tries all groups when a sender key appears in two groups.
  let (ws, g1) := (World.new 2).createGroup 0 .open_ "G1" "alice"
  let ws := (ws.inviteAndAccept g1 0 1 "bob").run 3000
  let (ws, g2) := ws.createGroup 0 .open_ "G2" "alice"
  let bobKey := ws.selfKey 1 g1
  let decoy := BoundedArray.truncate (cap := maxSentAnnounces)
    #[({ key := bobKey, addr := some (addrOf 1) } : GroupAnnounce ByteArray)]
  let (ws, _, _) := ws.runH 0 (gLayer.handleEvent (.inr (.inr (.inl (.groupAnnounces g2 decoy)))))
  -- Put the decoy group first in `bySender` so routing must skip it to reach g1.
  let ws := { ws with nodes := ws.nodes.modify 0 fun nd =>
    { nd with state := { nd.state with bySender := nd.state.bySender.insert bobKey #[g2, g1] } } }
  let ws := ws.clearEvents.call_ 1 (.sendMessage g1 false (text "right-group"))
  let sharedSenderCount := (ws.nodes[0]?.bind fun nd => nd.state.bySender[bobKey]?).map (·.size)
  -- Forged castSetObserver with sanction.target != key.enc is rejected.
  let mismatchRejected := Id.run do
    let (wm, mgid) := mkThree
    let some c0 := wm.chat? 0 mgid | return false
    let some c1 := wm.chat? 1 mgid | return false
    let some c2 := wm.chat? 2 mgid | return false
    let some p0 := c1.peer? c0.selfKey.encryption | return false
    let some sk := p0.shared | return false
    let some nd0 := wm.nodes[0]? | return false
    let signFn (m : ByteArray) : Id (Option (Signature ByteArray)) :=
      nd0.ctx.keys.sign c0.selfSign m
    -- Sign a sanction targeting carol (c2), but name bob (c1) in the header.
    let some (mod', sanc) := c0.moderation.makeObserver c0.selfKey.signing signFn c2.selfKey.encryption
      | return false
    let some creds := mod'.credentials | return false
    let head := Wire.codec.put c1.selfKey (ByteArray.mk #[1])
    let body := ByteArray.mk #[castSetObserver] ++ head ++ Wire.encode (sanc, creds)
    let plain : Plain ByteArray := ⟨dataBroadcast, some (p0.delivery.received + 1), body⟩
    let (nonce, cipher, _) := sk.sealFreshRaw plain.encode (FakeCrypto.entropyOfNat 777)
    let pkt := Wire.encode (Packet.data true c0.selfKey.encryption nonce cipher)
    let wm' := wm.clearEvents.hear 1 (.inl (.datagram .group PacketType.groupReliable (addrOf 0) none pkt))
    let some c1' := wm'.chat? 1 mgid | return false
    return c1'.role == .user && !c1'.moderation.isObserver c2.selfKey.encryption
      && !has (wm'.events 1) (fun | .moderation .. => true | _ => false)
  -- Post-handshake dataInviteRequest arriving before dataHandshakeAck is buffered
  -- and delivered immediately without waiting for the 2 s retransmit.
  let earlyInviteOk := Id.run do
    let (we, egid) := (World.new 2).createGroup 0 .closed "Early" "alice"
    let we := we.inviteAndAccept egid 0 1 "bob"
    let (we, reqWk) := we.wakeOneRaw 1
    let some (.datagram 0 src1 reqBytes) := (reqWk[0]? : Option Work) | return false
    let (we, _, respWk) := we.runH 0 (gLayer.handleEvent (.inl (.datagram .group PacketType.groupHandshake src1 none reqBytes)))
    let some (.datagram 1 src0 respBytes) := (respWk[0]? : Option Work) | return false
    let (we, _, ackAndInv) := we.runH 1 (gLayer.handleEvent (.inl (.datagram .group PacketType.groupHandshake src0 none respBytes)))
    -- Reverse so dataInviteRequest arrives before dataHandshakeAck, with no clock advance.
    let we := we.pump ackAndInv.reverse
    return ackAndInv.size == 2 && we.countOf 0 egid == 2 && we.countOf 1 egid == 2
  -- Rejected unreliable packets from an unconfirmed peer must not refresh lastReceived.
  let unconfirmedPingOk := Id.run do
    let (wu, ugid) := (World.new 2).createGroup 0 .closed "Unconf" "alice"
    let wu := wu.inviteAndAccept ugid 0 1 "bob"
    let (wu, reqWk) := wu.wakeOneRaw 1
    let some (.datagram 0 src1 reqBytes) := (reqWk[0]? : Option Work) | return false
    let (wu, _, respWk) := wu.runH 0 (gLayer.handleEvent (.inl (.datagram .group PacketType.groupHandshake src1 none reqBytes)))
    let some (.datagram 1 src0 respBytes) := (respWk[0]? : Option Work) | return false
    let (wu, _, _) := wu.runH 1 (gLayer.handleEvent (.inl (.datagram .group PacketType.groupHandshake src0 none respBytes)))
    let some c0 := wu.chat? 0 ugid | return false
    let some c1 := wu.chat? 1 ugid | return false
    let some p0 := c1.peer? c0.selfKey.encryption | return false
    let some sk := p0.shared | return false
    if !p0.handshaked || p0.confirmed then return false
    let t0 := p0.lastReceived
    let wu := { wu with now := t0 + Duration.seconds 6 }
    let ping : Ping :=
      { peersChecksum := 0, peerCount := 1, stateVersion := 1, credentialsVersion := 0
        rolesChecksum := 0, topicVersion := 1, topicChecksum := 0, addr := none }
    let inject (w : World) (type : UInt8) (body : ByteArray) (seed : Nat) : World :=
      let plain : Plain ByteArray := ⟨type, none, body⟩
      let (nonce, cipher, _) := sk.sealFreshRaw plain.encode (FakeCrypto.entropyOfNat seed)
      let pkt := Wire.encode (Packet.data false c0.selfKey.encryption nonce cipher)
      (w.runH 1 (gLayer.handleEvent (.inl (.datagram .group PacketType.groupUnreliable (addrOf 0) none pkt)))).1
    let wu := inject wu unreliablePing (Wire.encode ping) 881
    let wu := inject wu 0x7f (ByteArray.mk #[1]) 882
    let some p0Mid := (wu.chat? 1 ugid).bind (·.peer? c0.selfKey.encryption) | return false
    let wu := { wu with now := t0 + unconfirmedTimeout }
    let (wu, _) := wu.wakeOneRaw 1
    -- We contact the inviter again after that.
    let evicted := ((wu.chat? 1 ugid).bind (·.peer? c0.selfKey.encryption)).all (!·.handshaked)
    return p0Mid.lastReceived == t0 && evicted
  -- Stopping right after GroupSelfJoin notifies peers we already introduced ourselves to.
  let stopIntroducedOk := Id.run do
    let (wi, igid) := (World.new 2).createGroup 0 .closed "StopIntro" "alice"
    let wi := wi.inviteAndAccept igid 0 1 "bob"
    let deliverRaw (w : World) (items : Array Work) : World × Array Work :=
      items.foldl (init := (w, #[])) fun (acc, out) item =>
        match item with
        | .datagram to src bytes =>
          let type := bytes[0]?.getD 0
          let (acc', _, more) := acc.runH to (gLayer.handleEvent (.inl (.datagram .group type src none bytes)))
          (acc', out ++ more)
        | _ => (acc, out)
    let (wi, w1) := wi.wakeOneRaw 1
    let (wi, w2) := deliverRaw wi w1
    let (wi, w3) := deliverRaw wi w2
    let (wi, w4) := deliverRaw wi w3
    let (wi, w5) := deliverRaw wi w4
    let (wi, w6) := deliverRaw wi w5
    let (wi, w7) := deliverRaw wi w6
    let some c0 := wi.chat? 0 igid | return false
    let some c1 := wi.chat? 1 igid | return false
    let some p0 := c1.peer? c0.selfKey.encryption | return false
    let (wi, _, stopWk) := wi.runQ 1 gLayer.stop
    let (wi, _) := deliverRaw wi (w7 ++ stopWk)
    let removedOn0 := ((wi.chat? 0 igid).bind (·.peer? c1.selfKey.encryption)).isNone
    return p0.introduced && !p0.confirmed && !stopWk.isEmpty && removedOn0
  [ holds "fire law holds on +20 s jump" (jump w 20)
  , holds "fire law holds on +305 s jump" (jump w 305)
  , holds "fire law holds on +1000 s jump" (jump w 1000)
  , holds "fire law holds on +100000 s jump" (jump w 100000)
  , holds "lost key-rotation response recovers both ways"
      (has (wr.events responder) (isMessage (text "after-lost-rot"))
        && has (wr.events initiator) (isMessage (text "reply-after-rot"))
        && wr.healthy)
  , equal "sender indexed in both groups" sharedSenderCount (some 2)
  , holds "UDP 0x5b tries all matching groups and delivers"
      (has (ws.events 0) (isMessage (text "right-group")) && ws.healthy)
  , holds "castSetObserver rejects mismatched sanction target" mismatchRejected
  , holds "dataInviteRequest ahead of dataHandshakeAck joins with no wait" earlyInviteOk
  , holds "unconfirmed unreliablePing does not refresh lastReceived" unconfirmedPingOk
  , holds "stop sends exit to introduced unconfirmed peer" stopIntroducedOk ]

private def endpointPeerAddr (w : World) (i : Nat) (gid : GId) (peer : MKey) : Option SocketAddr := do
  let nd ← w.nodes[i]?
  let c ← nd.state.chats.get? gid
  let pid ← c.endpoint
  let sp ← nd.lower.endpoints[pid]?
  let p ← sp.peers.get? peer
  p.addr

private def addrPair (w : World) (i : Nat) (gid : GId) (peer : MKey) :
    Option SocketAddr × Option SocketAddr :=
  ((w.chat? i gid).bind (·.peer? peer) |>.bind (·.addr), endpointPeerAddr w i gid peer)

private def injectUdp (w : World) (to : Nat) (src : SocketAddr) (bytes : ByteArray) : World :=
  let kind := bytes[0]?.getD 0
  (w.runH to (gLayer.handleEvent (.inl (.datagram .group kind src none bytes)))).1

private def longPrivateChecks : List Check := Id.run do
  let (w, gid) := mkThree
  let long := ByteArray.mk (Array.replicate maxMessage 0x43)
  let key := w.selfKey 1 gid
  let some peer := (w.chat? 2 gid).bind (·.peer? key) | return [holds "carol knows bob" false]
  let some sk := peer.shared | return [holds "carol has a session with bob" false]
  -- We never send messages this long, but c-toxcore does.
  let packet := ByteArray.mk #[dataBroadcast, castPrivate, 0, 0, 0, 0, 1] ++ long
  let chunks := [packet.extract 0 500, packet.extract 500 1000, packet.extract 1000 packet.size, .empty]
  let w := chunks.zipIdx.foldl (init := w) fun w (chunk, i) =>
    injectUdp w 2 (addrOf 1)
      (sealData sk key dataFragment (some (peer.delivery.received + 1 + i.toUInt64)) chunk (9300 + i))
  return [ holds "1372-byte private message is delivered"
    (has (w.events 2) fun | .privateMessage _ _ false t _ => t == long | _ => false) ]

private def injectContact (w : World) (to sender : Nat) (pkt : ContactPacket ByteArray) : World :=
  (w.runH to (gLayer.handleEvent (.inr (.inr (.inr (.internal (.contactPacket (identity sender) .group (Wire.encode pkt)))))))).1

private def review3bChecks : List Check := Id.run do
  let spoof := v4 203 0 113 99 4444
  let (w, gid) := (World.new 4).createGroup 0 .closed "Addr" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
  let k0 := w.selfKey 0 gid
  let k1 := w.selfKey 1 gid
  let want0 := (some (addrOf 0), some (addrOf 0))
  let want1 := (some (addrOf 1), some (addrOf 1))
  -- Capture a real 0x5b message, deliver it, then replay it from a spoofed source.
  let (wMsg, _, msgWk) := w.runQ 0 (gLayer.call (.sendMessage gid false (text "once")))
  let msgBytes := match (msgWk[0]? : Option Work) with
    | some (.datagram _ _ b) => b
    | _ => .empty
  let wMsg := wMsg.pump msgWk
  let wDup := injectUdp wMsg 1 spoof msgBytes
  -- Invalid (out-of-window) 0x5b, duplicate out-of-order 0x5b, and spoofed 0x5c packets.
  let (invPair, oooDupPair, badUnreliablePair, pingReplayPair, ackReplayPair, freshPair) :=
    match (wMsg.chat? 1 gid).bind (·.peer? k0) with
    | none => ((none, none), (none, none), (none, none), (none, none), (none, none), (none, none))
    | some p0 =>
      match p0.shared with
      | none => ((none, none), (none, none), (none, none), (none, none), (none, none), (none, none))
      | some sk =>
        let r := p0.delivery.received
        let invPkt := sealData sk k0 dataCustom (some (r + 5000)) (text "far") 3101
        let wInv := injectUdp wMsg 1 spoof invPkt
        let oooPkt := sealData sk k0 dataCustom (some (r + 2)) (text "ahead") 3102
        let wOoo := injectUdp (injectUdp wMsg 1 (addrOf 0) oooPkt) 1 spoof oooPkt
        let badUnreliable := sealData sk k0 0x7f none (ByteArray.mk #[1]) 3103
        let wBadL := injectUdp wMsg 1 spoof badUnreliable
        let ping : Ping :=
          { peersChecksum := 0, peerCount := 2, stateVersion := 1, credentialsVersion := 0
            rolesChecksum := 0, topicVersion := 1, topicChecksum := 0, addr := none }
        let pingPkt := sealData sk k0 unreliablePing none (Wire.encode ping) 3104
        let wPing := injectUdp wMsg 1 spoof pingPkt
        let ackBody := (ackCodec (β := ByteArray)).encode (0, 2)
        let ackPkt := sealData sk k0 unreliableAck none ackBody 3105
        let wAck := injectUdp wMsg 1 spoof ackPkt
        let freshPkt := sealData sk k0 dataCustom (some (r + 1)) (text "rebind") 3106
        let wFresh := injectUdp wMsg 1 spoof freshPkt
        ( addrPair wInv 1 gid k0, addrPair wOoo 1 gid k0, addrPair wBadL 1 gid k0
        , addrPair wPing 1 gid k0, addrPair wAck 1 gid k0, addrPair wFresh 1 gid k0 )
  -- Arbitrary contact 2 sends inviteConfirmed naming handshaked k0 on node 1.
  let wConf := injectContact wMsg 1 2 (.confirmed gid k0 .empty)
  let confContact := (wConf.chat? 1 gid).bind (·.peer? k0) |>.bind (·.contact)
  -- Invited contact 2 sends inviteAccepted naming handshaked k1 on node 0.
  let (wInv2, _, _) := wMsg.runQ 0 (gLayer.call (.invite gid (identity 2)))
  let wAcc := injectContact wInv2 0 2 (.accepted gid k1)
  let accContact := (wAcc.chat? 0 gid).bind (·.peer? k1) |>.bind (·.contact)
  -- Contact 2 sends inviteConfirmed to unhandshaked node 1 that accepted from contact 0.
  let (wu, ugid) := (World.new 4).createGroup 0 .closed "AddrU" "alice"
  let uk0 := wu.selfKey 0 ugid
  let wu := wu.call_ 0 (.invite ugid (identity 1))
  let wu := match wu.nodes[1]?.bind (·.invites.back?) with
    | some (sender, inv, _) => (wu.runQ 1 (gLayer.call (.accept sender inv (text "bob") .empty))).1
    | none => wu
  let wuHijack := injectContact wu 1 2 (.confirmed ugid uk0 .empty)
  let uContact := (wuHijack.chat? 1 ugid).bind (·.peer? uk0) |>.bind (·.contact)
  -- Second contact 3 sends probeResponse for unhandshaked peer already claimed by contact 0.
  let (wp, pgid) := (World.new 4).createGroup 0 .open_ "AddrP" "alice"
  let pk0 := wp.selfKey 0 pgid
  let (wp, _, _) := wp.runQ 2 (gLayer.call (.join pgid (text "carol") .empty))
  let (wp, _) := wp.wakeOneRaw 2
  let asked := wp.now
  let (wp, _, _) := runOnChat wp 2 pgid (modify ({ · with lastProbeAt := some asked }))
  let wp := injectContact wp 2 0 (.probeResponse pgid pk0 .empty)
  let wp := injectContact wp 2 3 (.probeResponse pgid pk0 .empty)
  let pContact := (wp.chat? 2 pgid).bind (·.peer? pk0) |>.bind (·.contact)
  pure [ equal "3b duplicate 0x5b does not overwrite addr" (addrPair wDup 1 gid k0) want0
    , equal "3b invalid 0x5b does not overwrite addr" invPair want0
    , equal "3b duplicate out-of-order 0x5b does not overwrite addr" oooDupPair want0
    , equal "3b unaccepted 0x5c does not overwrite addr" badUnreliablePair want0
    , equal "3b replayed unreliablePing does not overwrite addr" pingReplayPair want0
    , equal "3b stale unreliableAck does not overwrite addr" ackReplayPair want0
    , equal "3b fresh in-order 0x5b rebinds addr" freshPair (some spoof, some spoof)
    , equal "3b inviteConfirmed cannot hijack handshaked peer"
        (addrPair wConf 1 gid k0, confContact) (want0, some (identity 0))
    , equal "3b inviteAccepted cannot hijack handshaked peer"
        (addrPair wAcc 0 gid k1, accContact) (want1, some (identity 1))
    , equal "3b inviteConfirmed from wrong contact ignored before handshake"
        (addrPair wuHijack 1 ugid uk0, uContact) ((none, none), some (identity 0))
    , equal "3b second probeResponse cannot hijack claimed peer"
        (addrPair wp 2 pgid pk0, pContact) (want0, some (identity 0)) ]

private def review5Checks : List Check := Id.run do
  let (w, gid) := (World.new 2).createGroup 0 .closed "Rejoin" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
  let saved1 := (w.nodes[1]?.map fun nd => gLayer.save nd.state unixStart).getD {}
  let keys1 := (w.nodes[1]?.map (·.ctx.keys)).getD .empty
  -- Call stop on bob and drop the exit packet so alice still holds the old session.
  let (w, _, stopWk) := w.runQ 1 gLayer.stop
  let restarted := mkNode 1 2 (saved := saved1) (keys := keys1) (now := w.now) (seed := 999)
  let w := { w with nodes := setAt w.nodes 1 restarted }.clearEvents
  let w := w.run 3000
  let state1 := (w.chat? 1 gid).map (·.state)
  let joined1 := has (w.events 1) fun | .joined g => g == gid | _ => false
  let w := w.call_ 1 (.sendMessage gid false (text "hi-again"))
  let w := w.call_ 0 (.sendMessage gid false (text "welcome-back"))
  -- Duplicate handshake request with the same session key keeps lastSyncResponse.
  let dupKept := Id.run do
    let (wd, dgid) := (World.new 2).createGroup 0 .closed "DupHs" "alice"
    let wd := wd.inviteAndAccept dgid 0 1 "bob"
    let k1 := wd.selfKey 1 dgid
    let (wd, reqWk) := wd.wakeOneRaw 1
    let some (.datagram 0 src1 reqBytes) := (reqWk[0]? : Option Work) | return false
    let wd := injectUdp wd 0 src1 reqBytes
    let t0 := wd.now
    let wd := { wd with nodes := wd.nodes.modify 0 fun nd =>
      match nd.state.chats.get? dgid with
      | none => nd
      | some c =>
        let c' := c.modifyPeer k1 ({ · with lastSyncResponse := some t0 })
        { nd with state := nd.state.put (some c) c' } }
    let wd := injectUdp wd 0 src1 reqBytes
    return ((wd.chat? 0 dgid).bind (·.peer? k1) |>.bind (·.lastSyncResponse)) == some t0
  pure [ holds "5 exit packet was generated and dropped" (!stopWk.isEmpty)
    , equal "5 restarted member rejoins within 3 s" state1 (some .connected)
    , holds "5 restarted member emits joined" joined1
    , holds "5 both members exchange messages after quick rejoin"
        (has (w.events 0) (isMessage (text "hi-again"))
          && has (w.events 1) (isMessage (text "welcome-back"))
          && w.healthy)
    , holds "5 duplicate session handshake keeps lastSyncResponse" dupKept ]

private def review11Checks : List Check := Id.run do
  let (w0, gid) := (World.new 2).createGroup 0 .closed "Cap" "alice"
  let w0 := w0.inviteAndAccept gid 0 1 "bob"
  let k1 := w0.selfKey 1 gid
  let (w0, reqWk) := w0.wakeOneRaw 1
  let (w0, respWk) := match (reqWk[0]? : Option Work) with
    | some (.datagram 0 src1 reqBytes) =>
      let (w', _, wk) := w0.runH 0 (gLayer.handleEvent (.inl (.datagram .group PacketType.groupHandshake src1 none reqBytes)))
      (w', wk)
    | _ => (w0, #[])
  let (w0, ackAndInv) := match (respWk[0]? : Option Work) with
    | some (.datagram 1 src0 respBytes) =>
      let (w', _, wk) := w0.runH 1 (gLayer.handleEvent (.inl (.datagram .group PacketType.groupHandshake src0 none respBytes)))
      (w', wk)
    | _ => (w0, #[])
  let big := ByteArray.mk (Array.replicate maxCustom 0x61)
  let sk? := (w0.chat? 0 gid).bind (·.peer? k1) |>.bind (·.shared)
  -- (a) Before handshake completes on node 0, inject 32 out-of-order 0x5b packets.
  let unhsAhead := match sk? with
    | none => 9999
    | some sk =>
      let wu := (List.range 32).foldl (init := w0) fun acc i =>
        injectUdp acc 0 (addrOf 1) (sealData sk k1 dataCustom (some (3 + i).toUInt64) big (4000 + i))
      (((wu.chat? 0 gid).bind (·.peer? k1)).map (·.delivery.ahead.size)).getD 9999
  -- Deliver only dataHandshakeAck so p1 is handshaked and unconfirmed on node 0.
  let wHs := match (ackAndInv[0]? : Option Work) with
    | some (.datagram 0 src1 ackBytes) => injectUdp w0 0 src1 ackBytes
    | _ => w0
  let hsState := (wHs.chat? 0 gid).bind (·.peer? k1) |>.map fun p => (p.handshaked, p.confirmed)
  -- (b) Inject 64 out-of-order 0x5b packets while handshaked and unconfirmed.
  let unconfAhead := match sk? with
    | none => 9999
    | some sk =>
      let wu := (List.range 64).foldl (init := wHs) fun acc i =>
        injectUdp acc 0 (addrOf 1) (sealData sk k1 dataCustom (some (4 + i).toUInt64) big (4100 + i))
      (((wu.chat? 0 gid).bind (·.peer? k1)).map (·.delivery.ahead.size)).getD 9999
  -- (c) Unconfirmed joiner in a connected group cannot buffer unsolicited fragments.
  let unconfFrag := match sk? with
    | none => 9999
    | some sk =>
      let chunk := ByteArray.mk (Array.replicate 500 0x62)
      let wf := (List.range 3).foldl (init := wHs) fun acc i =>
        injectUdp acc 0 (addrOf 1) (sealData sk k1 dataFragment (some (3 + i).toUInt64) chunk (4200 + i))
      (((wf.chat? 0 gid).bind (·.peer? k1)).map (·.delivery.fragmentBytes)).getD 9999
  -- (d) Bogus unreliableAck and GR_ACK_REQ must not pin an unconfirmed slot past 12 s.
  let (ackEvicted, reqEvicted) := match sk?, (wHs.chat? 0 gid).bind (·.peer? k1) with
    | some sk, some p1 =>
      let t0 := p1.lastReceived
      let check (again : UInt8) (num : UInt64) (seed : Nat) : Bool :=
        let wa := { wHs with now := t0 + Duration.seconds 6 }
        let body := (ackCodec (β := ByteArray)).encode (again, num)
        let wa := injectUdp wa 0 (addrOf 1) (sealData sk k1 unreliableAck none body seed)
        let stayed := (((wa.chat? 0 gid).bind (·.peer? k1)).map (·.lastReceived)) == some t0
        let (wa, _) := ({ wa with now := t0 + unconfirmedTimeout }).wakeOneRaw 0
        stayed && ((wa.chat? 0 gid).bind (·.peer? k1)).isNone
      (check 0 999999 4301, check 1 3 4302)
    | _, _ => (false, false)
  pure [ equal "11 setup reaches handshaked unconfirmed state" hsState (some (true, false))
    , equal "11 unhandshaked ahead bounded at 4" unhsAhead 4
    , equal "11 unconfirmed ahead bounded at 16" unconfAhead 16
    , equal "11 unconfirmed joiner cannot buffer unsolicited fragments" unconfFrag 0
    , holds "11 bogus unreliableAck does not pin unconfirmed slot" ackEvicted
    , holds "11 unreliableAck resend request does not pin unconfirmed slot" reqEvicted ]

/-- Many members send messages that come too early. -/
private def manyAheadChecks : List Check := Id.run do
  let members := (List.range 6).map (· + 1)
  let (w, gid) := (World.new 7).createGroup 0 .closed "Early" "alice"
  let w := members.foldl (init := w) fun w i => w.inviteAndAccept gid 0 i s!"member {i}"
  let w := w.run 10_000
  let received (w : World) (i : Nat) : UInt64 :=
    (((w.chat? 0 gid).bind (·.peer? (w.selfKey i gid))).map (·.delivery.received)).getD 0
  let send (i : Nat) (w : World) (number : UInt64) : World :=
    match (w.chat? 0 gid).bind (·.peer? (w.selfKey i gid)) |>.bind (·.shared) with
    | none => w
    | some sk =>
      let packet := sealData sk (w.selfKey i gid) dataCustom number (text "a") number.toNat
      injectUdp w 0 (addrOf i) packet
  let after (w : World) (i first count : Nat) : World :=
    let next := received w i
    (List.range count).foldl (init := w) fun w n => send i w (next + (first + n).toUInt64)
  let wEarly := members.foldl (init := w.clearEvents) fun w i => after w i 2 2046
  let kept := ((wEarly.chat? 0 gid).map (·.aheadCount)).getD 0
  let wLast := after wEarly 6 1 1000
  let heard := (wLast.events 0).toList.countP fun | .custom .. => true | _ => false
  pure [ equal "all members confirmed" (w.countOf 0 gid) 7
    , holds s!"many members together only get room for some early packets ({kept})"
        (kept > 2 * deliveryWindow && kept ≤ groupAhead + 6 * unconfirmedAhead)
    , equal "messages of the last one still arrive" heard 1000 ]

private def review20bChecks : List Check := Id.run do
  -- (a) unreliableReject at clientWindow 0 disconnects immediately and queues the event.
  let (w, gid) := (World.new 2 (withContacts := false)).createGroup 0 .open_ "Rej" "alice"
  let w := w.call_ 0 (.setPassword gid (text "secret"))
  let k0 := w.selfKey 0 gid
  let w := w.call_ 1 (.join gid (text "bob") (text "wrong"))
  let w := (w.setRoom 1 0).clearEvents
  let anns := BoundedArray.truncate (cap := maxSentAnnounces)
    #[({ key := k0, addr := some (addrOf 0) } : GroupAnnounce ByteArray)]
  let w := (w.hear 1 (.inr (.inr (.inl (.groupAnnounces gid anns))))).run 1000
  let discState := (w.chat? 1 gid).map fun c =>
    (c.state, c.endpoint.isNone, c.peers.isEmpty, c.searching)
  let searchStopped := w.nodes[1]?.any fun nd => nd.lower.searches[gid]?.isNone
  let evsAtZero := (w.events 1).size
  let waitingAtZero := w.nodes[1]?.any fun nd => gLayer.buffered nd.state
  let wDrain := w.setRoom 1 10
  let (wDrain, _, dWk) := wDrain.runH 1 gLayer.drain
  let wDrain := wDrain.pump dWk
  let gotReject := has (wDrain.events 1) fun | .rejected g .password => g == gid | _ => false
  let waitingAfter := wDrain.nodes[1]?.any fun nd => gLayer.buffered nd.state
  -- (b) Pending nick, status, topic, and kick flush once ACKs free a full send window.
  let (wo, ogid) := mkThree
  let ok0 := wo.selfKey 0 ogid
  let ok2 := wo.selfKey 2 ogid
  let wo := (wo.setOnline 1 false).clearEvents
  let (wo, fillWk) := fillWindowCapture wo ogid 0 1
  let wo := wo.call_ 0 (.setNick ogid (text "alice2"))
  let wo := wo.call_ 0 (.setStatus ogid .busy)
  let wo := wo.call_ 0 (.setTopic ogid (text "pending-topic"))
  let wo := wo.call_ 0 (.kick ogid ok2)
  let wo := (wo.setOnline 1 true).clearEvents
  let wo := fillWk.foldl (init := wo) fun acc item => acc.pump #[item]
  let gotNick := has (wo.events 1) fun
    | .peerNick _ k n => k == ok0 && n == text "alice2" | _ => false
  let gotStatus := has (wo.events 1) fun
    | .peerStatus _ k .busy => k == ok0 | _ => false
  let gotTopic := has (wo.events 1) fun
    | .topic _ _ t => t == text "pending-topic" | _ => false
  let gotKick := has (wo.events 1) fun
    | .peerExited _ k .kicked _ _ => k == ok2 | _ => false
  -- We kick a member that has to confirm many packets. The oldest one got lost, so the kick has to
  -- wait for it. We keep the member until it has confirmed the kick as well.
  let (wk, kgid) := mkThree
  let kk := wk.selfKey 2 kgid
  let wk := (fillWindow (wk.setOnline 2 false) kgid 0 2).call_ 0 (.kick kgid kk)
  let peerOf (w : World) := (w.chat? 0 kgid).bind (·.peer? kk)
  let confirm (w : World) (number : UInt64) : World :=
    match (peerOf w).bind (·.shared) with
    | none => w
    | some sk => injectUdp w 0 (addrOf 2) <|
        sealData sk kk unreliableAck none ((ackCodec (β := ByteArray)).encode (0, number)) number.toNat
  let numbers := ((peerOf wk).map (·.delivery.unacked.toList.map (·.1))).getD []
  let wk := numbers.reverse.foldl confirm wk
  pure [ equal "20b unreliableReject at room 0 disconnects and cleans up"
        (discState, searchStopped) (some (.disconnected, true, true, false), true)
    , equal "20b unreliableReject at room 0 emits no event yet" evsAtZero 0
    , holds "20b unreliableReject at room 0 sets waiting" waitingAtZero
    , holds "20b drain emits queued reject and clears waiting"
        (gotReject && !waitingAfter && wDrain.healthy)
    , holds "20b pending nick delivered after ACK frees window" gotNick
    , holds "20b pending status delivered after ACK frees window" gotStatus
    , holds "20b pending topic delivered after ACK frees window" gotTopic
    , holds "20b pending kick delivered after ACK frees window" (gotKick && wo.healthy)
    , equal "we keep a kicked member until it has confirmed the kick"
        (decide (numbers.length > 1000), (peerOf wk).map (·.delivery.unacked.size)) (true, some 1) ]

private def reviewExtraChecks : List Check := Id.run do
  -- Item 14: incoming group invite does not spend clientWindow a second time.
  let (wi, igid) := (World.new 2).createGroup 0 .closed "Room" "alice"
  let wi := wi.setRoom 1 5
  let wi := wi.call_ 0 (.invite igid (identity 1))
  let roomAfterInvite := wi.nodes[1]?.map (·.ctx.clientWindow)
  let gotInvite := (wi.nodes[1]?.map (·.invites.size)).getD 0 == 1
  -- Item 15: filter matches the exact events handled by Group.
  let pid : Endpoint := ⟨1⟩
  let zDht := PublicKey.zero (β := ByteArray) .node
  let accepted : List (Group.Below ByteArray).Event :=
    [ .inl (.datagram .group PacketType.groupHandshake (addrOf 0) none .empty)
    , .inl (.groupRelayed pid (.relay zDht zeroMKey) .empty)
    , .inl (.groupPeerRoute pid zeroMKey (some .tcp))
    , .inl (.groupPeerWritable pid zeroMKey)
    , .inl (.selfAddr (some (addrOf 0)))
    , .inl (.groupRelays pid #[])
    , .inr (.inr (.inl (.groupAnnounces zeroGId .empty)))
    , .inr (.inr (.inr (.client (.contactConnection (identity 0) (some .udp)))))
    , .inr (.inr (.inr (.internal (.contactRemoved (identity 0)))))
    , .inr (.inr (.inr (.internal (.contactAddr (identity 0) (some (addrOf 0))))))
    , .inr (.inr (.inr (.internal (.contactPacket (identity 0) .group .empty)))) ]
  let rejected : List (Group.Below ByteArray).Event :=
    [ .inl (.datagram .session 0 (addrOf 0) none .empty)
    , .inl (.datagram .dht 0 (addrOf 0) none .empty)
    , .inl (.nodeRelayed (.relay zDht zDht) .empty)
    , .inl (.nodePeerRoute zDht none none)
    , .inl (.sharedRelays #[] #[])
    , .inl (.dhtReach {})
    , .inr (.inr (.inl (.announced true)))
    , .inr (.inr (.inl (.dataReady (identity 0) true)))
    , .inr (.inr (.inr (.internal (.contactPacket (identity 0) .conferenceInvite .empty))))
    , .inr (.inr (.inr (.client (.contactMessage (identity 0) false .empty))))
    , .inr (.inr (.inr (.client (.selfConnection none)))) ]
  -- Item 17c: full send window pauses key rotation without a 1 s poll and
  -- retries when unreliableAck frees room.
  let (wr, rgid) := (World.new 2).createGroup 0 .closed "RotFull" "alice"
  let wr := (wr.inviteAndAccept rgid 0 1 "bob").run 290000
  let initiator :=
    if ((wr.chat? 0 rgid).bind (·.peer? (wr.selfKey 1 rgid))).any (·.closer) then 0 else 1
  let responder := 1 - initiator
  let rKey := wr.selfKey responder rgid
  let wr := fillWindow wr rgid initiator responder
  let tRot := wr.now + Duration.seconds 15
  let (wr, _) := ({ wr with now := tRot }).wakeOneRaw initiator
  let pWait? := (wr.chat? initiator rgid).bind (·.peer? rKey)
  let waitingFlag := pWait?.any (·.keyRotationWaitingWindow)
  let rotDue := pWait?.bind fun p => (peerDeadlines ByteArray Sec).due .keyRotation p
  let rotEarly := wr.nodes[initiator]?.bind fun nd => gLayer.earliest nd.state
  let rotFireOk := wr.healthy && rotEarly.all (tRot < ·)
  let rotTriggered := match pWait? with
    | none => false
    | some p =>
      match p.shared, p.delivery.unacked.minEntry? with
      | some sk, some (oldest, _) =>
        let body := (ackCodec (β := ByteArray)).encode (0, oldest)
        let pkt := sealData sk rKey unreliableAck none body 5501
        let (wr', _, wk) := wr.runH initiator
          (gLayer.handleEvent (.inl (.datagram .group PacketType.groupUnreliable (addrOf responder) none pkt)))
        let pAfter? := (wr'.chat? initiator rgid).bind (·.peer? rKey)
        pAfter?.any (fun q => !q.keyRotationWaitingWindow && q.rotating.isSome)
          && !wk.isEmpty && wr'.healthy
      | _, _ => false
  -- Item 20b: pendingReject is cleared by rejoin, disconnect, and leave.
  let (wp, pgid) := (World.new 2 (withContacts := false)).createGroup 0 .open_ "Clr" "alice"
  let wp := wp.call_ 0 (.setPassword pgid (text "secret"))
  let pk0 := wp.selfKey 0 pgid
  let wp := (wp.call_ 1 (.join pgid (text "bob") (text "wrong"))).setRoom 1 0
  let anns := BoundedArray.truncate (cap := maxSentAnnounces)
    #[({ key := pk0, addr := some (addrOf 0) } : GroupAnnounce ByteArray)]
  let wp := (wp.hear 1 (.inr (.inr (.inl (.groupAnnounces pgid anns))))).run 1000
  let clearedBy (w : World) : Bool :=
    let w := (w.setRoom 1 10).clearEvents
    let (w, _, _) := w.runH 1 gLayer.drain
    let notWaiting := w.nodes[1]?.any fun nd => !gLayer.buffered nd.state
    let noRej := !has (w.events 1) fun | .rejected .. => true | _ => false
    notWaiting && noRej && w.healthy
  let wRej := (wp.runQ 1 (gLayer.call (.rejoin pgid (text "bob") (text "secret")))).1
  let wDisc := (wp.runQ 1 (gLayer.call (.disconnect pgid))).1
  let wLeave := (wp.runQ 1 (gLayer.call (.leave pgid .empty))).1
  -- Item 20b: kicking a moderator while a peer window is full orders pending
  -- sharedState, modList, and kick cleanly as single slots open.
  let modKickOrderOk := Id.run do
    let (wm, mgid) := mkThree
    let mk1 := wm.selfKey 1 mgid
    let mk2 := wm.selfKey 2 mgid
    let wm := wm.call_ 0 (.setRole mgid mk2 .moderator)
    let wm := fillWindow (wm.setOnline 1 false) mgid 0 1
    let wm := wm.call_ 0 (.kick mgid mk2)
    let some p0 := (wm.chat? 0 mgid).bind (·.peer? mk1) | return false
    if !(p0.pending.get .sharedState && p0.pending.get .modList && p0.pending.kicks.contains mk2) then return false
    let ackOne (w : World) (seed : Nat) : World :=
      match (w.chat? 0 mgid).bind (·.peer? mk1) with
      | none => w
      | some p =>
        match p.shared, p.delivery.unacked.minEntry? with
        | some sk, some (oldest, _) =>
          let body := (ackCodec (β := ByteArray)).encode (0, oldest)
          injectUdp w 0 (addrOf 1) (sealData sk mk1 unreliableAck none body seed)
        | _, _ => w
    let w1 := ackOne wm 5601
    let some p1 := (w1.chat? 0 mgid).bind (·.peer? mk1) | return false
    let w2 := ackOne w1 5602
    let some p2 := (w2.chat? 0 mgid).bind (·.peer? mk1) | return false
    let w3 := ackOne w2 5603
    let some p3 := (w3.chat? 0 mgid).bind (·.peer? mk1) | return false
    return (!p1.pending.get .sharedState && p1.pending.get .modList && !p1.pending.kicks.isEmpty)
      && (!p2.pending.get .modList && !p2.pending.kicks.isEmpty)
      && p3.pending.kicks.isEmpty && w3.healthy
  -- Item 23a: relay-only join via public announce works through Overlay.EndpointOp.send.
  let (wa, agid) := (World.new 2 (relayOnly := true) (udp := false) (withContacts := false)).createGroup
    0 .open_ "PubR" "alice"
  let ak0 := wa.selfKey 0 agid
  let wa := wa.call_ 1 (.join agid (text "bob") .empty)
  let rAnns := BoundedArray.truncate (cap := maxSentAnnounces)
    #[({ key := ak0, addr := none, relay := some (AnyNode.ofTcp sharedRelay) } : GroupAnnounce ByteArray)]
  let wa := (wa.hear 1 (.inr (.inr (.inl (.groupAnnounces agid rAnns))))).run 3000
  -- Item 11: joining member still receives a fragmented 512-byte topic while connecting.
  let longTopic := ByteArray.mk (Array.replicate maxTopic 0x74)
  let (wt, tgid) := (World.new 2).createGroup 0 .closed "FragT" "alice"
  let wt := wt.call_ 0 (.setTopic tgid longTopic)
  let wt := (wt.inviteAndAccept tgid 0 1 "bob").run 3000
  let gotLongTopic := (wt.chat? 1 tgid).map (·.topicBytes) == some longTopic
  -- Item 5: strangers can't keep others out with many handshakes.
  let joinsAnyway := Id.run do
    let (ws, sgid) := (World.new 2).createGroup 0 .open_ "Door" "alice"
    let some c0 := ws.chat? 0 sgid | return false
    let knock (w : World) (i : Nat) : World := Id.run do
      let e := FakeCrypto.entropyOfNat (8000 + i * 3)
      let (sSig, e) := e.signSecretKey (role := .member)
      let (sess, _) := e.secretKey (role := .session)
      let hs : Handshake ByteArray :=
        { response := false, session := sess.publicKey, sig := sSig.publicKey
          request := requestInvite, join := joinPublic, relay := none }
      let some pkt := sealHandshakeRaw (sSig.boxKey (β := ByteArray)) c0.selfKey.encryption hs (8001 + i * 3) | return w
      return injectUdp w 0 (v4 203 0 113 ((i % 200) + 1).toUInt8 4000) pkt
    -- Each second, 40 strangers send one. We soon have no room for more.
    let busy := (List.range 10).foldl (init := ws) fun w s =>
      ((List.range 40).foldl (fun w i => knock w (40 * s + i)) w).run 1000
    let key := ((FakeCrypto.entropyOfNat (8000 + 999 * 3)).signSecretKey (role := .member)).1
      |>.boxKey (β := ByteArray) |>.publicKey
    let after := knock busy 999
    return (after.chat? 0 sgid).any fun c =>
      (c.peer? key).isSome && c.unconfirmedCount == c.peerLimit + maxNewPeers
  pure [ holds "14 incoming invite does not double-charge clientWindow"
      (gotInvite && roomAfterInvite == some 5)
    , holds "15 filter accepts all handled events" (accepted.all gLayer.filter)
    , holds "15 filter rejects unhandled events" (rejected.all fun e => !gLayer.filter e)
    , holds "17c full window clears keyRotation deadline and satisfies fire law"
        (waitingFlag && rotDue.isNone && rotFireOk)
    , holds "17c unreliableAck triggers deferred key rotation" rotTriggered
    , holds "20b rejoin clears pendingReject" (clearedBy wRej)
    , holds "20b disconnect clears pendingReject" (clearedBy wDisc)
    , holds "20b leave clears pendingReject" (clearedBy wLeave)
    , holds "20b pending moderator kick flushes after sharedState and modList" modKickOrderOk
    , equal "23a relay-only public announce joins via Overlay send"
        (wa.countOf 0 agid, wa.countOf 1 agid, wa.healthy) (2, 2, true)
    , holds "11 connecting member receives fragmented 512-byte topic" gotLongTopic
    , holds "5 strangers can't keep others out of an open group" joinsAnyway ]

private def injectContactWork (w : World) (to sender : Nat) (pkt : ContactPacket ByteArray) :
    World × Array Work :=
  let ev : (Group.Below ByteArray).Event :=
    .inr (.inr (.inr (.internal (.contactPacket (identity sender) .group (Wire.encode pkt)))))
  let (w', _, wk) := w.runH to (gLayer.handleEvent ev)
  (w', wk)

/-- Check who hears that we are in a group. Node 2 is a contact that knows the ID of the group.
Node 1 made a probe for it and one for us, and it sends both. -/
private def probeChecks : List Check :=
  let (w, gid) := (World.new 3).createGroup 0 .closed "Group" "0"
  let w := (w.inviteAndAccept gid 0 1 "1").run 1000
  let w := w.call_ 2 (.join gid (text "2") .empty)
  let hears (w : World) (i to : Nat) : Bool :=
    !(injectContactWork w 0 2 (probeFrom w gid i to)).2.isEmpty
  let states :=
    [ w, (w.call_ 0 (.setPrivacy gid .open_)).run 1000
    , (w.call_ 0 (.kick gid (w.selfKey 1 gid))).run 1000
    , (w.setOnline 1 false).call_ 0 (.leave gid (text "bye")) ]
  -- Lose the invite.
  let invited := { w with unplugged := [2] }.call_ 0 (.invite gid (identity 2))
  [ equal "a contact only hears from us if it asks as a member, and asks us"
      (states.map fun w => [hears w 1 0, hears w 1 2, hears w 2 0])
      [[true, false, false], [true, false, false], [false, false, false], [false, false, false]]
  , equal "or if we invited it" (hears invited 2 0) true ]

private def modChat (w : World) (i : Nat) (gid : GId) (f : GChat → GChat) : World :=
  { w with nodes := w.nodes.modify i fun nd =>
      match nd.state.chats.get? gid with
      | none => nd
      | some c => { nd with state := nd.state.put (some c) (f c) } }

/-- Everybody has a list of observers from the moderator with Carol and the founder. -/
private def founderChecks : List Check :=
  let (w, gid) := mkThree
  let (founder, bob, carol) := (w.selfKey 0 gid, w.selfKey 1 gid, w.selfKey 2 gid)
  let start := (w.call_ 0 (.setRole gid bob .moderator)).run 500
  let w := (start.call_ 1 (.setRole gid carol .observer)).run 500
  let listed (w : World) (keys := [founder]) (who := List.range 3) : World :=
    let signed : Option (Moderation ByteArray) := do
      let nd ← w.nodes[1]?
      let c ← w.chat? 1 gid
      let sign (m : ByteArray) : Id (Option (Signature ByteArray)) := nd.ctx.keys.sign c.selfSign m
      keys.foldlM (init := c.moderation) fun m key => do
        let some (m, _) := m.makeObserver c.selfKey.signing sign key | none
        return m
    who.foldl (init := w) fun w i =>
      modChat w i gid fun c => { c with moderation := signed.getD c.moderation }
  let observers (w : World) : List (List Bool) := (List.range 3).map fun i =>
    [founder, carol].map fun key => (w.chat? i gid).any (·.moderation.isObserver key)
  let topics (w : World) : List (Option ByteArray) :=
    (List.range 3).map fun i => (w.chat? i gid).map (·.topicBytes)
  let unlocked := (w.call_ 0 (.setTopicLock gid false)).run 500
  let set := ((listed unlocked).call_ 0 (.setTopic gid (text "cats"))).run 500
  let unlock := ((listed w).call_ 0 (.setTopicLock gid false)).run 500
  let demoted := ((listed w).call_ 0 (.setRole gid bob .user)).run 500
  let lock := ((listed unlocked).call_ 0 (.setTopicLock gid true)).run 500
  let unheard := ((listed unlocked (who := [1, 2])).call_ 0 (.setTopic gid (text "cats"))).run 500
  let both := ((listed unlocked [bob]).call_ 1 (.setTopic gid (text "dogs"))).run 500
  let strangers := (List.range (maxSanctions - 1)).map fun n =>
    ((FakeCrypto.entropyOfNat n).secretKey (role := .member)).1.publicKey
  let founderFirst := modChat (listed start (founder :: strangers)) 0 gid fun c =>
    let (own, others) := c.moderation.sanctions.items.partition (·.target == founder)
    { c with moderation := { c.moderation with sanctions := .truncate (own ++ others) } }
  let full := (founderFirst.call_ 0 (.setRole gid carol .observer)).run 500
  let waiting : PendingSends ByteArray := { kinds := [.sanctions] }
  [ equal "the list has the founder" (observers (listed w)) (List.replicate 3 [true, true])
  , equal "everybody takes the founder's topic" (topics set) (List.replicate 3 (some (text "cats")))
  , equal "the founder is no observer after setting the topic" (observers set)
      (List.replicate 3 [false, true])
  , equal "the founder is no observer after unlocking the topic" (observers unlock)
      (List.replicate 3 [false, true])
  , equal "the founder is no observer after demoting the moderator" (observers demoted)
      (List.replicate 3 [false, true])
  , equal "the founder is no observer after locking the topic" (observers lock)
      (List.replicate 3 [false, true])
  , equal "everybody takes the founder's topic before he hears that he is on the list"
      (observers unheard, topics unheard)
      ([[false, true], [true, true], [true, true]], List.replicate 3 (some (text "cats")))
  , equal "everybody takes the topic of a moderator who is on both lists" (topics both)
      (List.replicate 3 (some (text "dogs")))
  , equal "the founder doesn't free himself to make room for another observer"
      (observers founderFirst, observers full)
      (List.replicate 3 [true, false], List.replicate 3 [true, true])
  , holds "a topic waits for the list of observers" (waiting.blockedBy .topic) ]

/-- Let two members forget the relays of each other. They also know none if a contact with toxcore
invited them both. -/
private def relayShareChecks : List Check :=
  let (w, gid) := (World.new 2 (relays := true)).createGroup 0 .closed "Relays" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 3000
  let others := [(0, w.selfKey 1 gid), (1, w.selfKey 0 gid)]
  let known (w : World) : List Nat := others.map fun (i, key) =>
    (((w.chat? i gid).bind (·.peer? key)).map (·.relays.size)).getD 99
  let forgot := others.foldl (init := w) fun w (i, key) =>
    modChat w i gid (·.modifyPeer key ({ · with relays := .empty, ownRelays := .empty }))
  let told := forgot.run 15_000
  [ equal "members know no relay of each other" (known forgot) [0, 0]
  , equal "members tell each other their relays soon" ((known told).map (· != 0)) [true, true]
  , holds "relay share invariants hold" told.healthy ]

/-- Let a member forget another one, as if nobody had introduced it. c-toxcore doesn't do that. -/
private def unmeet (w : World) (gid : GId) (i j : Nat) : World :=
  let key := w.selfKey j gid
  let (w, _) := runOnChat w i gid (Chat.removePeerQuiet key .timeout)
  modChat w i gid fun c =>
    { (c.forgetKicked key).clearSyncRetry with lastSyncRequest := none }

private def someKey (n : Nat) : MKey :=
  (((FakeCrypto.entropyOfNat n).signSecretKey (role := .member)).1.boxKey (β := ByteArray)).publicKey

/-- Alice and Bob are in a closed group with 100 others when Carol joins. There is no room for her
address in `saved`. -/
private def crowdChecks : List Check :=
  let (w, gid) := (World.new 3).createGroup 0 .closed "Crowd" "alice"
  let w := w.call_ 0 (.setPeerLimit gid 500)
  let w := (w.inviteAndAccept gid 0 1 "bob").run 5000
  let w := [0, 1].foldl (init := w) fun w i =>
    (runOnChat w i gid do
      for n in [0 : maxSavedPeers] do
        let key := someKey (17000 + n)
        discard <| Chat.addPeer key (some (addrOf 9))
        Chat.updatePeer key ({ · with handshaked := true, confirmed := true })
        Chat.remember key).1
  let w := (w.inviteAndAccept gid 0 2 "carol").run 5000
  let carol := w.selfKey 2 gid
  let start (w : World) : World := (w.setOnline 2 true).restart 2 |>.run 30_000
  let knows (w : World) : List Bool := [0, 1].map fun i =>
    (w.chat? i gid).any (·.isKnownPeer carol w.now)
  -- Everybody hears that Carol closes her client.
  let closed :=
    let (w, _, work) := w.runQ 2 gLayer.stop
    ((w.pump work).setOnline 2 false).run 20_000
  -- Carol crashes. The others give up after 58 seconds, and stop looking for her after 15 minutes.
  let crashed := (w.setOnline 2 false).run 1_000_000
  -- Alice kicks her.
  let kicked := (w.call_ 0 (.kick gid carol)).run 1000
  -- An open group takes everybody.
  let opened := (w.call_ 0 (.setPrivacy gid .open_)).run 1000
  let shut := (opened.call_ 0 (.setPrivacy gid .closed)).run 1000
  [ equal "Carol is in the group" (w.countOf 0 gid, w.countOf 1 gid, w.countOf 2 gid) (103, 103, 3)
  , equal "we remember her" (knows closed) [true, true]
  , equal "she can come back" ((start closed).countOf 2 gid) 3
  , equal "also after a long time" ((start crashed).countOf 2 gid) 3
  , equal "and if the others restart in the meantime"
      ((start ((closed.restart 0).restart 1)).countOf 2 gid) 3
  , equal "but not after a kick" (knows kicked, knows ((kicked.restart 0).restart 1))
      ([false, false], [false, false])
  , equal "we also remember who was there when a group closes" (knows shut) [true, true]
  , holds "crowd invariants hold" (closed.healthy && crashed.healthy && shut.healthy) ]

/-- Carol is a new member. Bob and Dave haven't heard of her, but she knows Bob. -/
private def strangerChecks : List Check :=
  let (w, gid) := (World.new 4).createGroup 0 .closed "Strangers" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
  let w := (w.inviteAndAccept gid 0 2 "carol").run 1000
  let w := (w.inviteAndAccept gid 0 3 "dave").run 30_000
  let (alice, bob) := (w.selfKey 0 gid, w.selfKey 1 gid)
  -- Drop all pings. They would also show that somebody is missing.
  let apart := [(1, 2), (3, 2), (2, 1), (2, 3)].foldl (fun w (i, j) => unmeet w gid i j)
    { w with passes := fun _ _ bytes => !(plain? bytes).any (·.type == unreliablePing) }
  let meet (w : World) (key : MKey) (i : Nat) : World :=
    let (w, _, work) := runOnChat w i gid (Chat.addDiscoveredPeer key (some (addrOf 1)) none requestPeerInfo)
    w.pump work
  let counts (w : World) := (List.range 4).map (w.countOf · gid)
  let wantsList (bytes : ByteArray) : Bool := (plain? bytes).any fun p => p.type == dataSyncRequest
    && ((Codec.u16 (β := ByteArray)).getFrom p.data 0).any fun (flags, _) => flags &&& syncPeers != 0
  let first := (meet apart bob 2).run 2000
  let again := first.run 1500
  -- Nobody knows Carol. She keeps trying.
  let alone := [0, 1, 3].foldl (fun w i => unmeet w gid i 2) w
  let try' (w : World) : World := (meet (unmeet w gid 2 1) bob 2).run 11_500
  let once := try' { alone with tapped := some 0, tape := #[] }
  let (_, canAsk, _) := runOnChat once 1 gid (Chat.sendSyncRequest alice syncState)
  let stubborn := (List.range 4).foldl (fun w _ => try' w) once
  -- Bob is in a group with 100 members. Another stranger comes 20 times.
  let (crowd, _, _) := runOnChat w 1 gid do
    for n in [0 : 96] do
      discard <| Chat.addPeer (someKey (15000 + n)) (some (addrOf 9))
      Chat.updatePeer (someKey (15000 + n)) ({ · with handshaked := true, confirmed := true })
  let (_, asked) := (List.range 20).foldl (init := (crowd, 0)) fun (w, asked) n =>
    let (w, more, _) := runOnChat w 1 gid do
      modify ({ · with strangers := .empty, questions := .empty })
      Chat.askWho (someKey (16000 + n))
      Chat.askWho (someKey (16000 + n))
      return (← get).questions.size
    (w, asked + more.getD 0)
  -- Cut the connection between Bob and Carol. They know each other.
  let cut (w : World) : World :=
    { w with passes := fun i j _ => !((i == 1 && j == 2) || (i == 2 && j == 1)), tapped := some 0, tape := #[] }
  let introduce (w : World) (i j : Nat) : World := modChat (unmeet w gid i j) i gid
    (·.recordIntroduced { key := w.selfKey j gid, addr := some (addrOf j) } w.now)
  let known := cut (introduce (introduce w 1 2) 2 1)
  let tried := known.run 40_000
  let back := { tried with passes := fun _ _ _ => true }.run 14_000
  -- Carol is on c-toxcore. She answered a handshake from Bob and waits for his password.
  let carol := w.selfKey 2 gid
  let (waiting, _, _) := runOnChat known 1 gid do
    discard <| Chat.addDiscoveredPeer carol (some (addrOf 2)) none requestPeerInfo
    Chat.updatePeer carol ({ · with handshaked := true, inviteWithheld := true })
    discard <| Chat.removePeerQuiet carol .timeout
  let waiting := waiting.run 14_000
  -- Drop everything from Bob to Alice.
  let deaf := ({ w with passes := fun i j _ => !(i == 1 && j == 0) }.call_ 0
    (.sendMessage gid false (text "slow"))).run 34_000
  let heard := { deaf with passes := fun _ _ _ => true }.run 40_000
  [ equal "nobody answers a stranger" (counts first) [4, 3, 2, 3]
  , equal "members ask about a stranger that tries again, and tell the others" (counts again) [4, 4, 4, 4]
  , equal "but they don't ask all the time"
      (stubborn.countOf 1 gid, (stubborn.tape.filter wantsList).size, canAsk) (3, 3, some true)
  , holds "and in a big group, only some of them ask" (crowd.countOf 1 gid == 100 && asked < 10)
  , equal "we don't ask for a list of members that we know" (tried.tape.filter wantsList).size 0
  , equal "but we try to reach them again" (counts back) [4, 4, 4, 4]
  , holds "but a member that waits for our password has to contact us" ((waiting.chat? 1 gid).any
      fun c => !c.peers.contains carol && c.isKnownPeer carol waiting.now)
  , equal "a silent member that talks again gets everything that it didn't acknowledge"
      (((heard.chat? 0 gid).bind (·.peer? bob)).map (·.delivery.allAcknowledged)) (some true)
  , holds "it isn't lost" (!has (heard.events 0) fun | .peerExited .. => true | _ => false)
  , holds "stranger invariants hold" (again.healthy && back.healthy && heard.healthy
      && stubborn.healthy && (again.chat? 1 gid).any (·.strangers.isEmpty)) ]

/-- Bob has direct routes to all members, so his relays can sleep. He misses Carol. If she has no UDP,
she can only reach him there. -/
private def listeningChecks : List Check :=
  let (w, gid) := (World.new 3 (relays := true)).createGroup 0 .closed "Listening" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
  let w := (w.inviteAndAccept gid 0 2 "carol").run 60_000
  let listening (w : World) : Nat := ((w.nodes[1]?).map (·.lower.listening.size)).getD 99
  let apart := { unmeet (unmeet w gid 1 2) gid 2 1 with
    passes := fun i j _ => !((i == 1 && j == 2) || (i == 2 && j == 1)) }
  [ equal "we don't listen on relays if everybody is here" (listening (w.run 26_000)) (listening w)
  , holds "we listen while somebody is missing" (listening (apart.run 13_000) > listening w)
  , holds "relays that sleep are remembered" (((modChat w 1 gid (·.setEndpointRelays #[])).chat? 1 gid).any
      (!·.lastRelays.isEmpty)) ]

/-- Two members can only reach each other through a relay. One gets a new address. The other one
misses the first ping after that. -/
private def newAddressChecks : List Check :=
  let (w, gid) := (World.new 2 (relayOnly := true)).createGroup 0 .closed "Address" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 30_000
  let bob := w.selfKey 1 gid
  let known (w : World) : Option SocketAddr := ((w.chat? 0 gid).bind (·.peer? bob)).bind (·.addr)
  let moved := v4 198 51 100 42 33445
  let told := (w.hear 1 (.inl (.selfAddr (some moved)))).run 13_000
  let missed := modChat told 0 gid (·.modifyPeer bob ({ · with addr := none }))
  [ equal "members don't know the new address yet" (known w == some moved) false
  , equal "the next ping tells a new address" (known told) (some moved)
  , equal "a ping that gets lost doesn't matter" (known (missed.run 13_000)) (some moved)
  , holds "new address invariants hold" told.healthy ]

/-- Two contacts are in a group over a relay. Later, they find each other at home. Their public
addresses don't work there. -/
private def homeChecks : List Check :=
  let (w, gid) := (World.new 2 (relayOnly := true)).createGroup 0 .closed "Home" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 30_000
  let outside := v4 198 51 100 42 33445
  let w := ([0, 1].foldl (fun w i => w.hear i (.inl (.selfAddr (some outside)))) w).run 13_000
  let moveHome (nd : Node) :=
    { nd with lower := { nd.lower with relayOnly := false, knocks := true } }
  let atHome := { w with nodes := w.nodes.map moveHome }
  let other (w : World) (i : Nat) := (w.chat? i gid).bind (·.peer? (w.selfKey (1 - i) gid))
  let found := atHome.run 25_000
  [ equal "both use the relay and know a public address"
      ([0, 1].map fun i => (other w i).map fun p => (p.addr, p.route))
      [some (some outside, some .tcp), some (some outside, some .tcp)]
  , equal "both reach the address of the contact"
      ([0, 1].map fun i => (other found i).map fun p => (p.addr, p.route))
      ([1, 0].map fun i => some (some (addrOf i), some .udp))
  , holds "home invariants hold" found.healthy ]

/-- Alice invites Bob and Carol, who aren't contacts of each other. They only reach each other in
their own network. Get their routes to each other if they tell public addresses with these numbers.
-/
private def routesAtHome (privacy : Privacy) (hosts : List UInt8) : List (Option Transport) :=
  let (w, gid) := (World.new 3 (relayOnly := true)).createGroup 0 .closed "Home" "alice"
  let w := ((w.inviteAndAccept gid 0 1 "bob").run 10_000).inviteAndAccept gid 0 2 "carol"
  let w := ((w.run 20_000).call_ 0 (.setPrivacy gid privacy)).run 10_000
  let told := hosts.map fun host => some (v4 198 51 100 host 33445)
  let w := ([1, 2].zip told).foldl (init := w) fun w (i, addr) =>
    w.hear i (.inl (.selfAddr addr))
  let w := w.run 13_000
  -- There are more nodes in the network than we can knock at.
  let others := (Array.range 6).map fun k => v4 192 168 1 (100 + k).toUInt8 33
  let moveHome (i : Nat) (nd : Node) : Node :=
    if i == 0 then nd
    else { nd with lower := { nd.lower with
      relayOnly := false, knocks := true, lanAddrs := others.push (addrOf (3 - i)) } }
  let found := { w with nodes := w.nodes.mapIdx moveHome }.run 25_000
  [1, 2].map fun i => ((found.chat? i gid).bind (·.peer? (w.selfKey (3 - i) gid))).bind (·.route)

private def strangersAtHomeChecks : List Check :=
  [ equal "members of a closed group reach each other at home" (routesAtHome .closed [42, 42])
      [some .udp, some .udp]
  , equal "but we don't show everybody at home who we are in an open group"
      (routesAtHome .open_ [42, 42]) [some .tcp, some .tcp]
  , equal "or to anybody if the member is somewhere else" (routesAtHome .closed [42, 43])
      [some .tcp, some .tcp] ]

private def endpointPeerRelays (w : World) (i : Nat) (gid : GId) (peer : MKey) :
    Array (NodeInfo ByteArray) :=
  (do
    let nd ← w.nodes[i]?
    let c ← nd.state.chats.get? gid
    let pid ← c.endpoint
    let sp ← nd.lower.endpoints[pid]?
    let p ← sp.peers.get? peer
    some p.relays).getD #[]

private def mkHandshakedUnconfirmed (password : String := "") (lan : Bool := false) :
    Option (World × GId × MKey × SharedKey Sec) := do
  let (w, gid) := (World.new 2 (lan := lan)).createGroup 0 .closed "HU" "alice"
  let w := if password.isEmpty then w else w.call_ 0 (.setPassword gid (text password))
  let w := w.inviteAndAccept gid 0 1 "bob" ""
  let k1 := w.selfKey 1 gid
  let (w, reqWk) := w.wakeOneRaw 1
  let .datagram 0 src1 reqBytes ← (reqWk[0]? : Option Work) | none
  let (w, respWk) := injectUdpWork w 0 src1 reqBytes
  let .datagram 1 src0 respBytes ← (respWk[0]? : Option Work) | none
  let (w, ackAndInv) := injectUdpWork w 1 src0 respBytes
  let .datagram 0 src1' ackBytes ← (ackAndInv[0]? : Option Work) | none
  let w := injectUdp w 0 src1' ackBytes
  let p1 ← (w.chat? 0 gid).bind (·.peer? k1)
  guard (p1.handshaked && !p1.confirmed)
  let sk ← p1.shared
  some (w, gid, k1, sk)

/-- A member is at the address of its newest knock. If alice doesn't get packets from bob directly,
she only knocks there. -/
private def knockChecks : List Check := Id.run do
  let (w, gid) := (World.new 2 (relays := true)).createGroup 0 .closed "Knock" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
  let alice := w.selfKey 0 gid
  let some sk := ((w.chat? 1 gid).bind (·.peer? alice)).bind (·.shared)
    | return [holds "bob has a session with alice" false]
  let elsewhere (host : UInt8) := v4 203 0 113 host 4444
  let knock (w : World) (host : UInt8) (number : UInt64) : World :=
    injectUdp w 1 (elsewhere host)
      (sealData sk alice unreliablePing none (knockCodec.encode number) (3200 + host.toNat))
  let first := knock w 1 5
  let repeated := knock first 2 5
  let overtaken := knock repeated 3 4
  let next := knock overtaken 4 6
  let found (w : World) := addrPair w 1 gid alice
  let told (host : UInt8) := (some (elsewhere host), some (elsewhere host))
  let pings (w : World) : Bool := (w.wakeOneRaw 1).2.any fun
    | .datagram _ _ bytes => (plain? bytes).any (·.type == unreliablePing)
    | _ => false
  let unconfirmed := match mkHandshakedUnconfirmed with
    | none => none
    | some (w, gid, bob, sk) =>
      let packet := sealData sk bob unreliablePing none (knockCodec.encode 1) 3210
      some ((addrPair (injectUdp w 0 (elsewhere 1) packet) 0 gid bob).1 == (addrPair w 0 gid bob).1)
  let answers (w : World) (host : UInt8) (number : UInt64) :=
    let seed := 3300 + host.toNat
    let packet := sealData sk alice unreliablePing none (knockCodec.encode number) seed
    ((injectUdpWork w 1 (elsewhere host) packet).2.filterMap (decodePlain? sk)).map fun p =>
      (p.type, knockCodec.decode p.data)
  let silent := { w with nodes := w.nodes.modify 0 fun nd =>
    { nd with lower := { nd.lower with knocks := true } } }
  let say (w : World) (t : String) := w.runQ 0 (gLayer.call (.sendMessage gid false (text t)))
  let (silent, _, one) := say silent "one"
  let (silent, _, two) := say silent "two"
  let direct := ((one ++ two).filterMap (decodePlain? sk)).map fun p =>
    (p.type, p.number, knockCodec.decode p.data)
  let heard := (silent.pump (one ++ two)).events 1
  pure
    [ equal "a knock tells a new address" (found first) (told 1)
    , equal "a repeated knock doesn't count" (found repeated) (told 1)
    , equal "an overtaken knock doesn't count" (found overtaken) (told 1)
    , equal "the next knock counts" (found next) (told 4)
    , equal "a knock doesn't count before the member is confirmed" unconfirmed (some true)
    , equal "a member that moved gets a ping at once"
        ([w, first, knock (first.wakeOneRaw 1).1 2 5].map pings) [false, true, false]
    , equal "a knock from a new address gets one back" (answers w 1 5) #[(unreliablePing, some 1)]
    , equal "a knock from the same address doesn't" (answers first 1 6) #[]
    , equal "only knocks go directly to a member that we don't hear there" direct
        #[(unreliablePing, none, some 1), (unreliablePing, none, some 2)]
    , holds "messages go through the relay" (["one", "two"].all fun t => has heard (isMessage (text t)))
    , holds "knock invariants hold" (next.healthy && silent.healthy) ]

private def sealHandshake (nd : Node) (box : BoxHandle .member) (sender target : MKey)
    (hs : Handshake ByteArray) (seed : Nat) : Option ByteArray :=
  match nd.ctx.keys.sealFresh box target (Wire.encode hs) (FakeCrypto.entropyOfNat seed) with
  | (some (nonce, cipher), _, _) => some (Wire.encode (Packet.handshake sender target nonce cipher))
  | _ => none

private def mkSignedTopic (sk : SignSecretKey Sec .member) (version : UInt32) (body : String) :
    ByteArray :=
  let t := text body
  let info : TopicInfo ByteArray :=
    { version, checksum := topicChecksum (β := ByteArray) t, topic := t, setter := sk.publicKey }
  let raw := Wire.encode info
  SignedTopic.codec.encode ⟨info, sk.sign raw, raw⟩

private def auditHighChecks : List Check := Id.run do
  -- H1: skip self-sender handshake before keyOpen and reject zero-key ack.
  let h1SelfOk := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .open_ "H1" "alice"
    let some c0 := w.chat? 0 gid | return false
    let some nd0 := w.nodes[0]? | return false
    let (sess, _) := (FakeCrypto.entropyOfNat 9101).secretKey (role := .session)
    let hs : Handshake ByteArray :=
      { response := false, session := sess.publicKey, sig := c0.selfKey.signing
        request := requestInvite, join := joinPublic, relay := none }
    let some pkt := sealHandshake nd0 c0.selfBox c0.selfKey.encryption c0.selfKey.encryption hs 9102
      | return false
    let cacheBefore := nd0.ctx.keys.cacheSize
    let (w1, wk1) := injectUdpWork w 0 (addrOf 1) pkt
    let badPkt := Wire.encode (Packet.handshake c0.selfKey.encryption c0.selfKey.encryption Nonce.zero (text "x"))
    let (w2, wk2) := injectUdpWork w1 0 (addrOf 1) badPkt
    let some c2 := w2.chat? 0 gid | return false
    let some nd2 := w2.nodes[0]? | return false
    return nd2.ctx.keys.cacheSize == cacheBefore
      && c2.peers.isEmpty && wk1.isEmpty && wk2.isEmpty
  let h1ZeroOk := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "H1Z" "alice"
    let w := w.inviteAndAccept gid 0 1 "bob"
    let k0 := w.selfKey 0 gid
    let k1 := w.selfKey 1 gid
    let zeroSk : SharedKey Sec := ⟨⟨Fixed.zero 32⟩⟩
    let selfAck := sealData zeroSk k0 dataHandshakeAck (some 1) .empty 9103
    let peerAck := sealData zeroSk k1 dataHandshakeAck (some 1) .empty 9104
    let (w1, wk1) := injectUdpWork w 0 (addrOf 1) selfAck
    let (w2, wk2) := injectUdpWork w1 0 (addrOf 1) peerAck
    let some c2 := w2.chat? 0 gid | return false
    let some p1 := c2.peer? k1 | return false
    return (c2.peer? k0).isNone && !p1.handshaked && p1.shared.isNone && wk1.isEmpty && wk2.isEmpty
  -- H2: truncated or missing sanction credentials and trailing bytes rejected.
  let h2Ok := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "H2" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
    let some c0 := w.chat? 0 gid | return false
    let some c1 := w.chat? 1 gid | return false
    let some nd0 := w.nodes[0]? | return false
    let some p0 := c1.peer? c0.selfKey.encryption | return false
    let some sk := p0.shared | return false
    let signFn (m : ByteArray) : Id (Option (Signature ByteArray)) := nd0.ctx.keys.sign c0.selfSign m
    let some (mod2, sanc) := c0.moderation.makeObserver c0.selfKey.signing signFn c1.selfKey.encryption
      | return false
    let some creds2 := mod2.credentials | return false
    let validPkt := SanctionList.packetCodec.encode ⟨mod2.sanctions, creds2⟩
    let emptyNoCreds := (Codec.u16 (β := ByteArray)).encode 0
    let emptyShortCreds := emptyNoCreds ++ ByteArray.mk (Array.replicate (credentialsSize - 1) 0)
    let oneNoCreds := validPkt.extract 0 (2 + sanctionSize)
    let oneShortCreds := validPkt.extract 0 (validPkt.size - 1)
    let oneTrailing := validPkt.push 0
    let codecOk :=
      [emptyNoCreds, emptyShortCreds, oneNoCreds, oneShortCreds, oneTrailing].all fun b =>
        (SanctionList.packetCodec.decode b).isNone
    let wNoCred := modChat w 1 gid fun c => { c with moderation := { c.moderation with credentials := none } }
    let r := p0.delivery.received
    let sendSanc (cur : World) (seq : UInt64) (body : ByteArray) (seed : Nat) : World :=
      injectUdp cur 1 (addrOf 0) (sealData sk c0.selfKey.encryption dataSanctions (some seq) body seed)
    let wt := sendSanc wNoCred (r + 1) emptyNoCreds 9201
    let wt := sendSanc wt (r + 2) oneNoCreds 9202
    let wt := sendSanc wt (r + 3) oneShortCreds 9203
    let wt := sendSanc wt (r + 4) oneTrailing 9204
    let stillNone := (wt.chat? 1 gid).any fun c => !c.moderation.hasCredentials
    let obsHead := Wire.codec.put c1.selfKey (ByteArray.mk #[1])
    let obsNoCreds := ByteArray.mk #[castSetObserver] ++ obsHead ++ Wire.encode sanc
    let wt := injectUdp wt 1 (addrOf 0)
      (sealData sk c0.selfKey.encryption dataBroadcast (some (r + 5)) obsNoCreds 9205)
    let notObs := (wt.chat? 1 gid).any fun c => !c.moderation.isObserver c1.selfKey.encryption
    let wtOk := sendSanc wt (r + 6) validPkt 9206
    let accepted := (wtOk.chat? 1 gid).any fun c => c.moderation.isObserver c1.selfKey.encryption
    return codecOk && stillNone && notObs && accepted
  -- H4: non-public relays filtered when lan is false; handleRelays checks confirmed and tcp.
  let (h4Blocked, h4Allowed, h4Gate) := Id.run do
    let badIps : Array Ip :=
      #[ (v4 127 0 0 1 33445).ip, (v4 10 0 0 99 33445).ip, (v4 172 16 0 1 33445).ip
       , (v4 192 168 1 1 33445).ip, (v4 169 254 169 254 33445).ip, (v4 0 0 0 1 33445).ip
       , .v6 ⟨⟨#[0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩, rfl⟩ ]
    let mkR (idx : Nat) (ip : Ip) : NodeInfo ByteArray :=
      ⟨⟨ip, 33445⟩, (relayOf 8 idx).key⟩
    let sendRelays (w : World) (gid : GId) (nodes : Array (AnyNode ByteArray)) (seed : Nat) : World :=
      match (w.chat? 0 gid).bind (·.peer? (w.selfKey 1 gid)) with
      | none => w
      | some p1 =>
        match p1.shared with
        | none => w
        | some sk =>
          let body := (relaysCodec (β := ByteArray)).encode (BoundedArray.truncate nodes)
          injectUdp w 0 (addrOf 1)
            (sealData sk (w.selfKey 1 gid) dataRelays (some (p1.delivery.received + 1)) body seed)
    let (w, gid) := (World.new 2 (lan := false)).createGroup 0 .closed "H4" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
    let k1 := w.selfKey 1 gid
    let mut wb := w
    for h : i in [:badIps.size] do
      wb := sendRelays wb gid #[AnyNode.ofTcp (mkR i badIps[i])] (9400 + i)
    let blocked := ((wb.chat? 0 gid).bind (·.peer? k1)).any (fun p =>
      p.relays.isEmpty && p.ownRelays.isEmpty) && (endpointPeerRelays wb 0 gid k1).isEmpty
    let (wLan, gLan) := (World.new 2 (lan := true)).createGroup 0 .closed "H4L" "alice"
    let wLan := (wLan.inviteAndAccept gLan 0 1 "bob").run 1000
    let loRelay := mkR 0 (v4 127 0 0 1 33445).ip
    let wLan := sendRelays wLan gLan #[AnyNode.ofTcp loRelay] 9420
    let lanOk := ((wLan.chat? 0 gLan).bind (·.peer? (wLan.selfKey 1 gLan))).any fun p =>
      p.ownRelays.any (·.key == loRelay.key)
    let pubRelay := relayOf 7 0
    let wEndpoint := match (w.chat? 0 gid).bind (·.endpoint) with
      | some pid => w.hear 0 (.inl (.groupRelays pid #[loRelay, pubRelay]))
      | none => w
    let spoofedPub : NodeInfo ByteArray := ⟨v4 127 0 0 1 9999, pubRelay.key⟩
    let wEndpoint := sendRelays wEndpoint gid #[AnyNode.ofTcp loRelay, AnyNode.ofTcp spoofedPub] 9421
    let endpointOk := ((wEndpoint.chat? 0 gid).bind (·.peer? k1)).any fun p =>
      p.ownRelays.any (fun r => r.key == loRelay.key && r.addr == loRelay.addr)
        && p.ownRelays.any (fun r => r.key == pubRelay.key && r.addr == pubRelay.addr)
    let wUdp := sendRelays w gid #[AnyNode.ofUdp pubRelay] 9422
    let udpRejected := ((wUdp.chat? 0 gid).bind (·.peer? k1)).any (·.relays.isEmpty)
    let unconfRejected := match mkHandshakedUnconfirmed with
      | none => false
      | some (wu, ugid, uk1, _) =>
        let wu := sendRelays wu ugid #[AnyNode.ofTcp pubRelay] 9423
        ((wu.chat? 0 ugid).bind (·.peer? uk1)).any (·.relays.isEmpty)
    pure (blocked, lanOk && endpointOk, udpRejected && unconfRejected)
  -- H5: maxPeers 65535 clamped to maxPeersCap and cfg.maxPeers.
  let h5Ok := Id.run do
    let (wBig, gBig) := (World.new 1 (maxPeers := 65535)).createGroup 0 .open_ "H5" "alice"
    let wBig := wBig.call_ 0 (.setPeerLimit gBig 65535)
    let bigOk := (wBig.chat? 0 gBig).any fun c =>
      c.localCap == maxPeersCap && c.peerLimit == maxPeersCap
    let (wSmall, gSmall) := (World.new 1 (maxPeers := 2)).createGroup 0 .open_ "H5S" "alice"
    let wSmall := wSmall.call_ 0 (.setPeerLimit gSmall 65535)
    let mkAnn (i : Nat) : GroupAnnounce ByteArray :=
      let k := ((FakeCrypto.entropyOfNat (9500 + i)).secretKey (role := .member)).1.publicKey
      { key := k, addr := some (v4 198 51 100 (10 + i).toUInt8 33445) }
    let anns := BoundedArray.truncate (cap := maxSentAnnounces) ((Array.range 4).map mkAnn)
    let (wSmall, _, _) := wSmall.runH 0 (gLayer.handleEvent (.inr (.inr (.inl (.groupAnnounces gSmall anns)))))
    let sizes := (wSmall.nodes[0]?.map fun nd => gLayer.sizes nd.state).getD []
    let peerLim := (sizes.find? (·.name == "group.peers")).bind (·.limit)
    let exitLim := (sizes.find? (·.name == "group.pendingExited")).bind (·.limit)
    return bigOk && (wSmall.chat? 0 gSmall).any (·.peers.size == 2)
      && peerLim == some 2 && exitLim == some 2 && wSmall.healthy
  -- H6: num_mods = 0 with valid trailing bytes and extra trailing byte rejected.
  let h6Ok := Id.run do
    let (w, gid) := mkThree
    let k0 := w.selfKey 0 gid
    let k1 := w.selfKey 1 gid
    let w := (w.call_ 0 (.setRole gid k1 .moderator)).run 500
    let some c1 := w.chat? 1 gid | return false
    let some c2 := w.chat? 2 gid | return false
    let some p0 := c2.peer? k0 | return false
    let some sk := p0.shared | return false
    let r := p0.delivery.received
    let wipe := (Codec.u16 (β := ByteArray)).encode 0 ++ c1.selfKey.signing.bytes.data
    let wWipe := injectUdp w 2 (addrOf 0) (sealData sk k0 dataModList (some (r + 1)) wipe 9601)
    let keptMod := (wWipe.chat? 2 gid).any fun c => c.moderation.moderators.contains c1.selfKey.signing
    let wEmpty := modChat w 2 gid fun c => { c with moderation := { c.moderation with moderators := .empty } }
    let valid := (modListCodec (β := ByteArray)).encode (BoundedArray.truncate #[c1.selfKey.signing])
    let wTrail := injectUdp wEmpty 2 (addrOf 0)
      (sealData sk k0 dataModList (some (r + 1)) (valid.push 0) 9602)
    let trailRejected := (wTrail.chat? 2 gid).any (·.moderation.moderators.isEmpty)
    let wGood := injectUdp wTrail 2 (addrOf 0)
      (sealData sk k0 dataModList (some (r + 2)) valid 9603)
    let goodAccepted := (wGood.chat? 2 gid).any fun c =>
      c.moderation.moderators.contains c1.selfKey.signing
    return keptMod && trailRejected && goodAccepted
  pure
    [ holds "H1 self-sender handshake skipped before keyOpen" h1SelfOk
    , holds "H1 zero-key dataHandshakeAck rejected" h1ZeroOk
    , holds "H2 truncated sanction creds and trailing bytes rejected" h2Ok
    , holds "H4 non-public relays rejected when lan is false" h4Blocked
    , holds "H4 non-public relays allowed with lan or known endpointRelays key" h4Allowed
    , holds "H4 handleRelays requires confirmed peer and tcp transport" h4Gate
    , holds "H5 maxPeers 65535 clamped and reported in sizes" h5Ok
    , holds "H6 modList rejects num_mods 0 with trailing bytes and extra tail" h6Ok ]

private def auditMediumChecks : List Check := Id.run do
  let spoof := v4 203 0 113 77 4444
  -- M1: staged re-handshake and GH_RESPONSE replay protection.
  let (m1ReplayOk, m1PubOk, m1RespOk, m1RestartOk) := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "M1" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
    let some c0 := w.chat? 0 gid | return (false, false, false, false)
    let some c1 := w.chat? 1 gid | return (false, false, false, false)
    let some nd1 := w.nodes[1]? | return (false, false, false, false)
    let k0 := c0.selfKey.encryption
    let k1 := c1.selfKey.encryption
    let some p1Before := c0.peer? k1 | return (false, false, false, false)
    let some oldSk := p1Before.shared | return (false, false, false, false)
    let (oldSess, _) := (FakeCrypto.entropyOfNat 10101).secretKey (role := .session)
    let badRelay := relayOf 6 0
    let replayHs : Handshake ByteArray :=
      { response := false, session := oldSess.publicKey, sig := c1.selfKey.signing
        request := requestInvite, join := joinPrivate, relay := some (AnyNode.ofTcp badRelay) }
    let some replayPkt := sealHandshake nd1 c1.selfBox k1 k0 replayHs 10102
      | return (false, false, false, false)
    let (wRep, repWk) := injectUdpWork w 0 spoof replayPkt
    let some p1Rep := (wRep.chat? 0 gid).bind (·.peer? k1) | return (false, false, false, false)
    let (staleA, _) := (FakeCrypto.entropyOfNat 10103).secretKey (role := .session)
    let some staleSk := staleA.shared (oldSess.publicKey (β := ByteArray)) | return (false, false, false, false)
    let staleAck := sealData staleSk k1 dataHandshakeAck (some 2) .empty 10104
    let wRep := injectUdp wRep 0 spoof staleAck
    let wRepMsg := (wRep.clearEvents.call_ 0 (.sendMessage gid false (text "a2b")))
      |>.call_ 1 (.sendMessage gid false (text "b2a"))
    let replayOk := p1Rep.handshaked && p1Rep.peerSession == p1Before.peerSession
      && p1Rep.pendingRehandshake.isSome && !repWk.isEmpty
      && addrPair wRep 0 gid k1 == (some (addrOf 1), some (addrOf 1))
      && p1Rep.relays.isEmpty && (endpointPeerRelays wRep 0 gid k1).isEmpty
      && has (wRepMsg.events 1) (isMessage (text "a2b"))
      && has (wRepMsg.events 0) (isMessage (text "b2a"))
    let pubHs := { replayHs with join := joinPublic }
    let some pubPkt := sealHandshake nd1 c1.selfBox k1 k0 pubHs 10105
      | return (replayOk, false, false, false)
    let (wPub, pubWk) := injectUdpWork w 0 spoof pubPkt
    let pubOk := ((wPub.chat? 0 gid).bind (·.peer? k1)).any (fun p =>
      p.handshaked && p.confirmed && p.pendingRehandshake.isNone) && pubWk.isEmpty
    let some curSess := p1Before.peerSession | return (replayOk, pubOk, false, false)
    let dupResp : Handshake ByteArray :=
      { response := true, session := curSess, sig := c1.selfKey.signing
        request := requestInvite, join := joinPublic, relay := none }
    let newResp := { dupResp with session := oldSess.publicKey }
    let some dupPkt := sealHandshake nd1 c1.selfBox k1 k0 dupResp 10106
      | return (replayOk, pubOk, false, false)
    let some newPkt := sealHandshake nd1 c1.selfBox k1 k0 newResp 10107
      | return (replayOk, pubOk, false, false)
    let (wR1, wkR1) := injectUdpWork w 0 spoof dupPkt
    let (wR2, wkR2) := injectUdpWork wR1 0 spoof newPkt
    let respOk := wkR1.isEmpty && wkR2.isEmpty
      && addrPair wR2 0 gid k1 == (some (addrOf 1), some (addrOf 1))
      && ((wR2.chat? 0 gid).bind (·.peer? k1)).any (fun p =>
        p.handshaked && p.peerSession == some curSess && (p.shared.map (·.secret)) == some oldSk.secret)
    -- Real restart over UDP after a staged replay, and over relay-only.
    let saved1 := gLayer.save nd1.state unixStart
    let restarted := mkNode 1 2 (saved := saved1) (keys := nd1.ctx.keys) (now := wRep.now) (seed := 10199)
    let wUp := ({ wRep with nodes := setAt wRep.nodes 1 restarted }.clearEvents).run 3000
    let wUp := (wUp.call_ 1 (.sendMessage gid false (text "udp-back")))
      |>.call_ 0 (.sendMessage gid false (text "udp-ack"))
    let udpOk := (wUp.chat? 1 gid).any (·.state == .connected)
      && ((wUp.chat? 0 gid).bind (·.peer? k1)).any (·.pendingRehandshake.isNone)
      && has (wUp.events 0) (isMessage (text "udp-back"))
      && has (wUp.events 1) (isMessage (text "udp-ack"))
    let (wr, rgid) := (World.new 2 (relayOnly := true) (udp := false)).createGroup 0 .closed "M1R" "alice"
    let wr := (wr.inviteAndAccept rgid 0 1 "bob").run 3000
    let some rnd1 := wr.nodes[1]? | return (replayOk, pubOk, respOk, false)
    let rSaved := gLayer.save rnd1.state unixStart
    let rNode := mkNode 1 2 (relayOnly := true) (udp := false) (saved := rSaved)
      (keys := rnd1.ctx.keys) (now := wr.now) (seed := 10299)
    let wr := ({ wr with nodes := setAt wr.nodes 1 rNode }.clearEvents).run 3000
    let wr := wr.call_ 1 (.sendMessage rgid false (text "tcp-back"))
    let tcpOk := (wr.chat? 1 rgid).any (·.state == .connected)
      && has (wr.events 0) (isMessage (text "tcp-back")) && wr.healthy
    pure (replayOk, pubOk, respOk, udpOk && tcpOk && wUp.healthy)
  -- M2: join <= 1 and closed group rejects uninvited joinPrivate.
  let (m2WireOk, m2ClosedOk) := Id.run do
    let e := FakeCrypto.entropyOfNat 10201
    let (sSig, e) := e.signSecretKey (role := .member)
    let sBox := sSig.boxKey (β := ByteArray)
    let (sSess, _) := e.secretKey (role := .session)
    let mkHs (j : UInt8) : Handshake ByteArray :=
      { response := false, session := sSess.publicKey, sig := sSig.publicKey
        request := requestInvite, join := j, relay := none }
    let dec (j : UInt8) :=
      (Wire.decode (β := ByteArray) (α := Handshake ByteArray)
        (Wire.encode (β := ByteArray) (mkHs j))).isSome
    let wireOk := dec 0 && dec 1 && !dec 2 && !dec 255
    let (w, gid) := (World.new 2).createGroup 0 .closed "M2" "alice"
    let k0 := w.selfKey 0 gid
    let some pkt := sealHandshakeRaw sBox k0 (mkHs joinPrivate) 10202 | return (wireOk, false)
    let (wRej, wkRej) := injectUdpWork w 0 (addrOf 1) pkt
    let rejected := (wRej.chat? 0 gid).any (·.peers.isEmpty) && wkRej.isEmpty
    let wSaved := modChat w 0 gid fun c =>
      { c with saved := (c.saved.push { key := sBox.publicKey, addr := some (addrOf 1) }).1 }
    let (wSaved, wkSaved) := injectUdpWork wSaved 0 (addrOf 1) pkt
    let savedOk := (wSaved.chat? 0 gid).any (·.peers.contains sBox.publicKey) && !wkSaved.isEmpty
    let wTo := modChat w 0 gid fun c =>
      let entry : TimedOut ByteArray :=
        { peer := { key := sBox.publicKey, addr := some (addrOf 1) }
          lastSeen := w.now, nextTry := Interval.at (w.now + reconnectInterval) }
      { c with timedOut := (c.timedOut.push entry).1 }
    let (wTo, wkTo) := injectUdpWork wTo 0 (addrOf 1) pkt
    let toOk := (wTo.chat? 0 gid).any (·.peers.contains sBox.publicKey) && !wkTo.isEmpty
    let (wo, ogid) := (World.new 2).createGroup 0 .open_ "M2O" "alice"
    let some oPkt := sealHandshakeRaw sBox (wo.selfKey 0 ogid) (mkHs joinPublic) 10203
      | return (wireOk, false)
    let (wo, wkO) := injectUdpWork wo 0 (addrOf 1) oPkt
    let openOk := (wo.chat? 0 ogid).any (·.peers.contains sBox.publicKey) && !wkO.isEmpty
    pure (wireOk, rejected && savedOk && toOk && openOk)
  -- M3: unconfirmed custom packets rejected (unreliable and reliable).
  let m3Ok := match mkHandshakedUnconfirmed "secret" with
    | none => false
    | some (w, gid, k1, sk) =>
      let t0 := (((w.chat? 0 gid).bind (·.peer? k1)).map (·.lastReceived)).getD start
      let w := { w.clearEvents with now := t0 + Duration.seconds 4 }
      let w := injectUdp w 0 (addrOf 1) (sealData sk k1 dataCustom none (text "l1") 10301)
      let w := injectUdp w 0 (addrOf 1) (sealData sk k1 dataCustomPrivate none (text "l2") 10302)
      let tAfterUnreliable := ((w.chat? 0 gid).bind (·.peer? k1)).map (·.lastReceived)
      let r := (((w.chat? 0 gid).bind (·.peer? k1)).map (·.delivery.received)).getD 0
      let w := injectUdp w 0 (addrOf 1) (sealData sk k1 dataCustom (some (r + 1)) (text "s1") 10303)
      let w := injectUdp w 0 (addrOf 1) (sealData sk k1 dataCustomPrivate (some (r + 2)) (text "s2") 10304)
      let noEv := !has (w.events 0) fun | .custom .. | .customPrivate .. => true | _ => false
      noEv && tAfterUnreliable == some t0
  -- M5: re-created group has empty invited list.
  let m5Ok := Id.run do
    let (w, g1) := (World.new 2).createGroup 1 .closed "M5a" "bob"
    let w := w.call_ 1 (.invite g1 (identity 0))
    let w := w.call_ 1 (.leave g1 .empty)
    let (w, g2) := w.createGroup 1 .closed "M5b" "bob"
    let emptyInv := (w.chat? 1 g2).any (·.invited.isEmpty)
    let (sSk, _) := (FakeCrypto.entropyOfNat 10501).secretKey (role := .member)
    let (w, wk) := injectContactWork w 1 0 (.accepted g2 sSk.publicKey)
    return emptyInv && (w.chat? 1 g2).any (·.peers.isEmpty) && wk.isEmpty
  -- M9: ignore GP_PING addr on UDP and rate-limit GR_ACK_REQ.
  let (m9AddrOk, m9Answers) : Bool × List Nat := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "M9" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
    let k0 := w.selfKey 0 gid
    let k1 := w.selfKey 1 gid
    let some p0 := (w.chat? 1 gid).bind (·.peer? k0) | return (false, [])
    let some sk := p0.shared | return (false, [])
    let ping : Ping :=
      { peersChecksum := 0, peerCount := 2, stateVersion := 1, credentialsVersion := 0
        rolesChecksum := 0, topicVersion := 1, topicChecksum := 0, addr := some spoof }
    let wPing := injectUdp w 1 (addrOf 0) (sealData sk k0 unreliablePing none (Wire.encode ping) 10901)
    let savedAddr := (wPing.chat? 1 gid).bind fun c =>
      (c.saved.find? (·.key == k0)).bind (·.addr)
    let (wSet, _, _) := runOnChat w 1 gid (Chat.setPeerAddr k0 spoof true)
    let addrOk := addrPair wPing 1 gid k0 == (some (addrOf 0), some (addrOf 0))
      && savedAddr == some (addrOf 0)
      && addrPair wSet 1 gid k0 == (some (addrOf 0), some (addrOf 0))
    let mut wn := w
    for i in [0:70] do
      wn := (wn.runQ 0 (gLayer.call (.sendMessage gid false (text s!"n{i}")))).1
    let some p1 := (wn.chat? 0 gid).bind (·.peer? k1) | return (addrOk, [])
    let seqs := p1.delivery.unacked.foldl (init := #[]) fun acc n _ => acc.push n
    let some firstSeq := seqs[0]? | return (addrOk, [])
    let nack (cur : World) (seq : UInt64) (seed : Nat) : World × Nat :=
      let body := (ackCodec (β := ByteArray)).encode (1, seq)
      let (cur', wk) := injectUdpWork cur 0 (addrOf 1) (sealData sk k1 unreliableAck none body seed)
      (cur', wk.size)
    let t0 := wn.now
    let mut ws := { wn with now := t0 + Duration.millis 1 }
    let mut sameHits := 0
    for i in [0:5] do
      let (ws', c) := nack ws firstSeq (10910 + i)
      ws := ws'; sameHits := sameHits + c
    let (ws1, tooSoon) := nack { ws with now := t0 + Duration.millis 500 } firstSeq 11020
    let (_, again) := nack { ws1 with now := t0 + Duration.millis 501 } firstSeq 11021
    let mut wb := wn
    let mut burstHits := 0
    for h : i in [:seqs.size] do
      let (wb', c) := nack wb seqs[i] (10930 + i)
      wb := wb'; burstHits := burstHits + c
    let (wb1, before) := nack { wb with now := t0 + Duration.millis 9 } (seqs[68]?.getD 0) 11030
    let (wb2, next) := nack { wb1 with now := t0 + Duration.millis 10 } (seqs[68]?.getD 0) 11031
    let (_, after) := nack wb2 (seqs[69]?.getD 0) 11032
    pure (addrOk, [seqs.size, sameHits, tooSoon, again, burstHits, before, next, after])
  -- M11: unlocked-topic observer bypass.
  let m11Ok := Id.run do
    let (w, gid) := mkThree
    let w := (w.call_ 0 (.setTopicLock gid false)).run 500
    let k1 := w.selfKey 1 gid
    let k2 := w.selfKey 2 gid
    let w := (w.call_ 0 (.setRole gid k1 .observer)).run 500
    let some c0 := w.chat? 0 gid | return false
    let some c1 := w.chat? 1 gid | return false
    let some nd1 := w.nodes[1]? | return false
    let some obsSk := nd1.ctx.keys.exportSign? c1.selfSign | return false
    let some p1 := c0.peer? k1 | return false
    let some sk1 := p1.shared | return false
    let some p2 := c0.peer? k2 | return false
    let some sk2 := p2.shared | return false
    let tv := c0.topicLockValue
    let (freshSk, _) := (FakeCrypto.entropyOfNat 11101).signSecretKey (role := .member)
    let zeroSignSk : SignSecretKey Sec .member := ⟨⟨Fixed.zero 32⟩⟩
    let wObs := injectUdp w 0 (addrOf 1)
      (sealData sk1 k1 dataTopic (some (p1.delivery.received + 1)) (mkSignedTopic freshSk tv "bad1") 11102)
    let obsRej := (wObs.chat? 0 gid).any (·.topicBytes.isEmpty)
    let wZero := injectUdp w 0 (addrOf 2)
      (sealData sk2 k2 dataTopic (some (p2.delivery.received + 1)) (mkSignedTopic zeroSignSk tv "bad2") 11103)
    let zeroRej := (wZero.chat? 0 gid).any (·.topicBytes.isEmpty)
    let wGone := modChat w 0 gid fun c => c.erasePeer k1
    let wDep := injectUdp wGone 0 (addrOf 2)
      (sealData sk2 k2 dataTopic (some (p2.delivery.received + 1)) (mkSignedTopic obsSk tv "bad3") 11104)
    let depObsRej := (wDep.chat? 0 gid).any (·.topicBytes.isEmpty)
    let wGood := injectUdp w 0 (addrOf 2)
      (sealData sk2 k2 dataTopic (some (p2.delivery.received + 1)) (mkSignedTopic freshSk tv "ok") 11105)
    let goodOk := (wGood.chat? 0 gid).any (·.topicBytes == text "ok")
    let unconfRej := match mkHandshakedUnconfirmed with
      | none => false
      | some (wu, ugid, uk1, usk) =>
        let wu := wu.call_ 0 (.setTopicLock ugid false)
        let utv := ((wu.chat? 0 ugid).map (·.topicLockValue)).getD 1
        let ur := (((wu.chat? 0 ugid).bind (·.peer? uk1)).map (·.delivery.received)).getD 0
        let wu := injectUdp wu 0 (addrOf 1)
          (sealData usk uk1 dataTopic (some (ur + 1)) (mkSignedTopic freshSk utv "bad4") 11106)
        (wu.chat? 0 ugid).any (·.topicBytes.isEmpty)
    return obsRej && zeroRej && depObsRej && goodOk && unconfRej
  -- M12: unlocked-topic UINT32_MAX lock-out and version-wrap guards.
  let m12Ok := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "M12" "alice"
    let w := w.call_ 0 (.setTopicLock gid false)
    let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
    let some c0 := w.chat? 0 gid | return false
    let some c1 := w.chat? 1 gid | return false
    let some nd0 := w.nodes[0]? | return false
    let some fSk := nd0.ctx.keys.exportSign? c0.selfSign | return false
    let (uSk, _) := (FakeCrypto.entropyOfNat 11201).signSecretKey (role := .member)
    let k0 := c0.selfKey.encryption
    let k1 := c1.selfKey.encryption
    let some p0 := c1.peer? k0 | return false
    let some sk := p0.shared | return false
    let some p1 := c0.peer? k1 | return false
    let tv := c1.topicLockValue
    let sendTo1 (cur : World) (body : ByteArray) (seed : Nat) : World :=
      let r := (((cur.chat? 1 gid).bind (·.peer? k0)).map (·.delivery.received)).getD 0
      injectUdp cur 1 (addrOf 0) (sealData sk k0 dataTopic (some (r + 1)) body seed)
    let w1 := sendTo1 w (mkSignedTopic uSk 0xffffffff "max") 11202
    let w1 := sendTo1 w1 (mkSignedTopic fSk (tv + 2) "plus2") 11203
    let w1 := sendTo1 w1 (mkSignedTopic uSk (tv + 1) "nonfounder-sig") 11204
    let rej1 := (w1.chat? 1 gid).any fun c => c.topicVersion == tv && c.topicBytes.isEmpty
    let wNonF := injectUdp w 0 (addrOf 1)
      (sealData sk k1 dataTopic (some (p1.delivery.received + 1)) (mkSignedTopic fSk (tv + 1) "nf") 11205)
    let rejNonF := (wNonF.chat? 0 gid).any (·.topicVersion == tv)
    let wWrap := modChat w 1 gid fun c =>
      { c with shared := c.shared.map fun ss => { ss with state := { ss.state with topicLock := 0xffffffff } } }
    let wWrap := sendTo1 wWrap (mkSignedTopic fSk 0 "wrap") 11206
    let rejWrap := (wWrap.chat? 1 gid).any (·.topicBytes.isEmpty)
    let wPlus1 := sendTo1 w1 (mkSignedTopic fSk (tv + 1) "relock") 11207
    let okPlus1 := (wPlus1.chat? 1 gid).any fun c => c.topicVersion == tv + 1 && c.topicBytes == text "relock"
    let (_, stillSet) := w1.call 1 (.setTopic gid (text "fine"))
    let wMaxT := modChat w 0 gid fun c =>
      { c with topic := c.topic.map fun st => { st with info := { st.info with version := 0xffffffff } } }
    let (_, errT) := wMaxT.call 0 (.setTopic gid (text "no"))
    let (_, errLock) := wMaxT.call 0 (.setTopicLock gid true)
    let wMaxS := modChat w 0 gid fun c =>
      { c with shared := c.shared.map fun ss => { ss with state := { ss.state with version := 0xffffffff } } }
    let (_, errS) := wMaxS.call 0 (.setPeerLimit gid 50)
    return rej1 && rejNonF && rejWrap && okPlus1 && stillSet.any isOk
      && errT.bind err? == some .full && errLock.bind err? == some .full
      && errS.bind err? == some .full
  pure
    [ holds "M1 replayed GH_REQUEST keeps active session intact" m1ReplayOk
    , holds "M1 replayed joinPublic GH_REQUEST does not drop peer" m1PubOk
    , holds "M1 unsolicited and duplicate GH_RESPONSE ignored" m1RespOk
    , holds "M1 real restart rejoins over UDP and relay-only" m1RestartOk
    , holds "M2 Handshake codec rejects join > 1" m2WireOk
    , holds "M2 closed group rejects uninvited joinPrivate" m2ClosedOk
    , holds "M3 unconfirmed custom packets rejected (unreliable and reliable)" m3Ok
    , holds "M5 recreated group has empty invited list" m5Ok
    , holds "M9 GP_PING addr and setPeerAddr ignored on active UDP" m9AddrOk
    -- It asks for one packet several times, and then for all of them.
    , equal "M9 a member can't make us send much again" m9Answers [70, 1, 0, 1, 64, 0, 1, 0]
    , holds "M11 unlocked topic observer bypass rejected" m11Ok
    , holds "M12 unlocked topic UINT32_MAX and version wrap rejected" m12Ok ]

private def auditLowAndBugChecks : List Check := Id.run do
  let spoof := v4 203 0 113 88 5555
  -- L1: invalid sig key leaves peer state untouched.
  let l1Ok := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .open_ "L1" "alice"
    let w := w.inviteAndAccept gid 0 1 "bob"
    let some c0 := w.chat? 0 gid | return false
    let some c1 := w.chat? 1 gid | return false
    let some nd1 := w.nodes[1]? | return false
    let k0 := c0.selfKey.encryption
    let k1 := c1.selfKey.encryption
    let e := FakeCrypto.entropyOfNat 12101
    let (badSig, e) := e.signSecretKey (role := .member)
    let (sess, _) := e.secretKey (role := .session)
    let zeroSig : SignPublicKey ByteArray .member := ⟨Fixed.zero 32⟩
    let tryBad (cur : World) (resp : Bool) (sig : SignPublicKey ByteArray .member) (seed : Nat) : World :=
      let hs : Handshake ByteArray :=
        { response := resp, session := sess.publicKey, sig
          request := requestInvite, join := joinPrivate, relay := some (AnyNode.ofTcp (relayOf 5 0)) }
      match sealHandshake nd1 c1.selfBox k1 k0 hs seed with
      | some pkt => injectUdp cur 0 spoof pkt
      | none => cur
    let wu := tryBad (tryBad (tryBad w false badSig.publicKey 12102) true badSig.publicKey 12103)
      false zeroSig 12104
    let unhsOk := ((wu.chat? 0 gid).bind (·.peer? k1)).any fun p =>
      p.shared.isNone && p.peerSession.isNone && p.sig.isNone && !p.handshaked
        && p.relays.isEmpty && p.addr == some (addrOf 1)
    let wConn := w.run 1000
    let some pBefore := (wConn.chat? 0 gid).bind (·.peer? k1) | return false
    let wc := tryBad (tryBad wConn false badSig.publicKey 12105) true badSig.publicKey 12106
    let connOk := ((wc.chat? 0 gid).bind (·.peer? k1)).any fun p =>
      p.handshaked && p.peerSession == pBefore.peerSession && p.sig == pBefore.sig
        && p.pendingRehandshake.isNone && p.relays.isEmpty && p.addr == some (addrOf 1)
    return unhsOk && connOk
  -- L2: shortening password or nick leaves zero trailing padding bytes.
  let l2Ok := Id.run do
    let (w, gid) := (World.new 1).createGroup 0 .closed "L2" "very-long-initial-nick"
    let w := w.call_ 0 (.setPassword gid (text "very-long-secret-password"))
    let w := w.call_ 0 (.setPassword gid (text "ab"))
    let w := w.call_ 0 (.setNick gid (text "xy"))
    let some c := w.chat? 0 gid | return false
    let info := Chat.selfInfo c
    let pwPad := info.extract (2 + 2) (2 + maxPassword)
    let nickStart := 2 + maxPassword + 2
    let nickPad := info.extract (nickStart + 2) (nickStart + maxNick)
    return pwPad.data.all (· == 0) && nickPad.data.all (· == 0)
  -- L9: no probe reply while leaving.
  let l9Ok := Id.run do
    let (w, gid) := (World.new 3).createGroup 0 .closed "L9" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
    let probe := probeFrom w gid 1 0
    let (_, wkConn) := injectContactWork w 0 1 probe
    let wLeave := (w.setOnline 1 false).call_ 0 (.leave gid (text "bye"))
    let isLeaving := (wLeave.chat? 0 gid).any (·.state == .leaving)
    let (_, wkLeave) := injectContactWork wLeave 0 1 probe
    return !wkConn.isEmpty && isLeaving && wkLeave.isEmpty
  -- L12: failed key rotation sets separate cooldown for flag 0 and flag 1.
  let l12Ok := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "L12" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 160000
    let initIdx :=
      if ((w.chat? 0 gid).bind (·.peer? (w.selfKey 1 gid))).any (·.closer) then 0 else 1
    let respIdx := 1 - initIdx
    let kInit := w.selfKey initIdx gid
    let kResp := w.selfKey respIdx gid
    let some pInit := (w.chat? respIdx gid).bind (·.peer? kInit) | return false
    let some sk := pInit.shared | return false
    let oldRot := pInit.lastKeyRotation
    let tFail := w.now
    let zeroSess := PublicKey.zero (β := ByteArray) .session
    let (goodSess, _) := (FakeCrypto.entropyOfNat 12201).secretKey (role := .session)
    let badReq := (keyRotationCodec (β := ByteArray)).encode (0, zeroSess)
    let goodReq := (keyRotationCodec (β := ByteArray)).encode (0, goodSess.publicKey)
    let r := pInit.delivery.received
    let (w1, wk1) := injectUdpWork w respIdx (addrOf initIdx)
      (sealData sk kInit dataKeyRotation (some (r + 1)) badReq 12202)
    let some p1 := (w1.chat? respIdx gid).bind (·.peer? kInit) | return false
    let entBefore := (w1.nodes[respIdx]?.map (·.ctx.entropy.index)).getD 0
    let w2 := { w1 with now := tFail + Duration.seconds 1 }
    let (w2, wk2) := injectUdpWork w2 respIdx (addrOf initIdx)
      (sealData sk kInit dataKeyRotation (some (r + 2)) goodReq 12203)
    let entAfter := (w2.nodes[respIdx]?.map (·.ctx.entropy.index)).getD 0
    let some p2 := (w2.chat? respIdx gid).bind (·.peer? kInit) | return false
    let rotDue := (peerDeadlines ByteArray Sec).due .keyRotation p2
    let wFull := fillWindow w1 gid respIdx initIdx
    let some pFull := (wFull.chat? respIdx gid).bind (·.peer? kInit) | return false
    let notBlocked := !Chat.keyRotationBlocked pFull pFull.delivery goodReq (tFail + Duration.seconds 1)
    let flag0Ok := p1.lastKeyRotation == oldRot && p1.lastKeyRotationAttempt == some tFail
      && wk1.size == 1 && wk2.size == 1 && entAfter == entBefore + 1
      && (p2.shared.map (·.secret)) == some sk.secret
      && rotDue == none
      && notBlocked
    -- flag == 1 on initiator while rotating.
    let (wr, _, _) := runOnChat w initIdx gid (Chat.tryStartKeyRotation kResp)
    let some pResp := (wr.chat? initIdx gid).bind (·.peer? kResp) | return false
    let initRot := pResp.lastKeyRotation
    let rr := pResp.delivery.received
    let badResp := (keyRotationCodec (β := ByteArray)).encode (1, zeroSess)
    let goodResp := (keyRotationCodec (β := ByteArray)).encode (1, goodSess.publicKey)
    let wr1 := injectUdp wr initIdx (addrOf respIdx)
      (sealData sk kResp dataKeyRotation (some (rr + 1)) badResp 12204)
    let some pr1 := (wr1.chat? initIdx gid).bind (·.peer? kResp) | return false
    let wr2 := injectUdp { wr1 with now := tFail + Duration.seconds 1 } initIdx (addrOf respIdx)
      (sealData sk kResp dataKeyRotation (some (rr + 2)) goodResp 12205)
    let some pr2 := (wr2.chat? initIdx gid).bind (·.peer? kResp) | return false
    let flag1Ok := pr1.lastKeyRotation == initRot && pr1.lastKeyRotationAttempt == some tFail
      && pr1.rotating.isSome && pr2.rotating.isSome
    return flag0Ok && flag1Ok
  -- A packet before the answer to our key rotation is lost. The peer sends it again with its new key.
  let lostBeforeAnswer := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "Rotation" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 160000
    let initIdx :=
      if ((w.chat? 0 gid).bind (·.peer? (w.selfKey 1 gid))).any (·.closer) then 0 else 1
    let respIdx := 1 - initIdx
    let kResp := w.selfKey respIdx gid
    let (w, _, _) := runOnChat w initIdx gid (Chat.tryStartKeyRotation kResp)
    let some p := (w.chat? initIdx gid).bind (·.peer? kResp) | return false
    let some old := p.shared | return false
    let (theirs, _) := (FakeCrypto.entropyOfNat 12401).secretKey (role := .session)
    let theirsPub : PublicKey ByteArray .session := theirs.publicKey
    let some new := p.rotating.bind (·.shared theirsPub) | return false
    let r := p.delivery.received
    let answer := (keyRotationCodec (β := ByteArray)).encode (1, theirsPub)
    let w := injectUdp w initIdx (addrOf respIdx)
      (sealData old kResp dataKeyRotation (some (r + 2)) answer 12402)
    let w := injectUdp w initIdx (addrOf respIdx)
      (sealData new kResp dataBroadcast (some (r + 1)) (.mk #[castStatus, 0]) 12403)
    return ((w.chat? initIdx gid).bind (·.peer? kResp)).any (·.delivery.received == r + 2)
  -- We answer a key rotation. The answer can get lost, so we keep the old key until the peer uses
  -- the new one.
  let (keyAfterAnswer, answerAgain) := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "Rotation" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 160000
    let initIdx :=
      if ((w.chat? 0 gid).bind (·.peer? (w.selfKey 1 gid))).any (·.closer) then 0 else 1
    let respIdx := 1 - initIdx
    let kInit := w.selfKey initIdx gid
    let some p := (w.chat? respIdx gid).bind (·.peer? kInit) | return (false, false)
    let some old := p.shared | return (false, false)
    let (theirs, _) := (FakeCrypto.entropyOfNat 12404).secretKey (role := .session)
    let theirsPub : PublicKey ByteArray .session := theirs.publicKey
    let request := (keyRotationCodec (β := ByteArray)).encode (0, theirsPub)
    let r := p.delivery.received
    let w := injectUdp w respIdx (addrOf initIdx)
      (sealData old kInit dataKeyRotation (some (r + 1)) request 12405)
    let some p1 := (w.chat? respIdx gid).bind (·.peer? kInit) | return (false, false)
    let some new := p1.session.shared theirsPub | return (false, false)
    let w := injectUdp w respIdx (addrOf initIdx)
      (sealData new kInit dataBroadcast (some (r + 2)) (.mk #[castStatus, 0]) 12406)
    let some p2 := (w.chat? respIdx gid).bind (·.peer? kInit) | return (false, false)
    -- The acknowledgement of our answer got lost. c-toxcore can't read the old key any more.
    let mut late := w
    let mut again := #[]
    for _ in [0:20] do
      let some due := late.nodes[respIdx]?.bind fun n => gLayer.latest n.state | break
      if due > w.now + Duration.seconds 10 then break
      let (next, work) := { late with now := Time.max late.now due }.wakeOneRaw respIdx
      late := next
      for item in work do
        if (decodePlain? old item).any (·.type == dataKeyRotation) then again := again.push "old"
        if (decodePlain? new item).any (·.type == dataKeyRotation) then again := again.push "new"
    return ((p1.shared.map (·.secret)) == some old.secret
      && (p2.shared.map (·.secret)) == some new.secret, !again.isEmpty && again.all (· == "new"))
  -- L13: self key rejected in invite accept (keeping invite) and confirm.
  let l13Ok := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "L13" "alice"
    let k0 := w.selfKey 0 gid
    let (w, _, _) := w.runQ 0 (gLayer.call (.invite gid (identity 1)))
    let (w1, wk1) := injectContactWork w 0 1 (.accepted gid k0)
    let keptInv := (w1.chat? 0 gid).any fun c =>
      c.invited.contains (identity 1) && (c.peer? k0).isNone
    let (otherSk, _) := (FakeCrypto.entropyOfNat 12301).secretKey (role := .member)
    let (w2, wk2) := injectContactWork w1 0 1 (.accepted gid otherSk.publicKey)
    let okAfter := (w2.chat? 0 gid).any (·.peers.contains otherSk.publicKey) && !wk2.isEmpty
    let rs := BoundedArray.truncate (cap := sharedRelays) #[AnyNode.ofTcp (relayOf 4 0)]
    let (w3, wk3) := injectContactWork w1 0 1 (.confirmed gid k0 rs)
    let confOk := (w3.chat? 0 gid).any (fun c => (c.peer? k0).isNone) && wk3.isEmpty
    return keptInv && wk1.isEmpty && okAfter && confOk
  -- B1: GR_ACK_REQ for seq 0 sends nothing.
  let b1Ok := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "B1" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
    let k1 := w.selfKey 1 gid
    let some p1 := (w.chat? 0 gid).bind (·.peer? k1) | return false
    let some sk := p1.shared | return false
    let t0 := p1.lastReceived
    let body := (ackCodec (β := ByteArray)).encode (1, 0)
    let (w', wk) := injectUdpWork { w with now := t0 + Duration.seconds 3 } 0 (addrOf 1)
      (sealData sk k1 unreliableAck none body 12401)
    let t1 := ((w'.chat? 0 gid).bind (·.peer? k1)).map (·.lastReceived)
    return wk.isEmpty && t1 == some t0
  -- Clear onlineContacts on contactRemoved and stop loadPeers wake when empty.
  let contactRemovedOk := Id.run do
    let (w, gid) := (World.new 3).createGroup 0 .closed "FR" "alice"
    let w1 := w.hear 0 (.inr (.inr (.inr (.internal (.contactRemoved (identity 1))))))
    let stillHas := (w1.chat? 0 gid).any (·.hasOnlineContact)
      && (w1.nodes[0]?.any fun nd => !nd.state.onlineContacts.contains (identity 1))
    let w2 := w1.hear 0 (.inr (.inr (.inr (.internal (.contactRemoved (identity 2))))))
    let nowEmpty := (w2.chat? 0 gid).any (fun c => !c.hasOnlineContact)
      && (w2.nodes[0]?.bind fun nd => gLayer.latest nd.state).isNone
    return stillHas && nowEmpty && w2.healthy
  -- setTopic rejects disconnected; rejoin updates nick and keeps the founder's password; setIgnored checks confirmed.
  let actionBugsOk := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "Act" "alice"
    let w := w.call_ 0 (.setPassword gid (text "secret"))
    let wDisc := w.call_ 0 (.disconnect gid)
    let (_, discErr) := wDisc.call 0 (.setTopic gid (text "nope"))
    let (wJ1, _, _) := wDisc.runQ 0 (gLayer.call (.rejoin gid (text "alice2") (text "tmp")))
    let j1Ok := (wJ1.chat? 0 gid).any fun c =>
      c.nick == text "alice2" && c.password == text "secret"
    let (wJ2, _, _) := wJ1.runQ 0 (gLayer.call (.rejoin gid .empty .empty))
    let j2Ok := (wJ2.chat? 0 gid).any fun c =>
      c.nick == text "alice2" && c.joinPassword.isNone && c.sharedPassword == text "secret"
    let (_, tooLong, _) := wJ2.runQ 0
      (gLayer.call (.rejoin gid (ByteArray.mk (Array.replicate (maxNick + 1) 0x61)) .empty))
    let wInv := w.inviteAndAccept gid 0 1 "bob" "secret"
    let (_, ignErr) := wInv.call 0 (.setIgnored gid (wInv.selfKey 1 gid) true)
    return discErr.bind err? == some .disconnected && j1Ok && j2Ok
      && tooLong.bind err? == some .badNick && ignErr.bind err? == some .unknownMember
  -- Send our settings to members that missed a password change.
  let staleMemberOk := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "IH" "alice"
    let w := w.call_ 0 (.setPassword gid (text "secret"))
    let w := (w.inviteAndAccept gid 0 1 "bob" "secret").run 1000
    let k1 := w.selfKey 1 gid
    let some p1 := (w.chat? 0 gid).bind (·.peer? k1) | return false
    let some sk := p1.shared | return false
    let r := p1.delivery.received
    let badInv := sealData sk k1 dataInviteRequest (some (r + 1))
      ((paddedRaw (β := ByteArray) maxPassword).encode (text "wrong")) 12501
    let (w, work) := injectUdpWork w.clearEvents 0 (addrOf 1) badInv
    let sent := (work.toList.filterMap (decodePlain? sk)).map (·.type)
    return (w.roleOf 0 1 gid).isSome && (w.events 0).isEmpty
      && sent.contains dataSharedState && !sent.contains unreliableReject
  -- readyAhead clears waiting when head dataKeyRotation is blocked on send room.
  let readyAheadOk := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "RA" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 160000
    let initIdx :=
      if ((w.chat? 0 gid).bind (·.peer? (w.selfKey 1 gid))).any (·.closer) then 0 else 1
    let respIdx := 1 - initIdx
    let kInit := w.selfKey initIdx gid
    let w := fillWindow w gid respIdx initIdx
    let some pInit := (w.chat? respIdx gid).bind (·.peer? kInit) | return false
    let some sk := pInit.shared | return false
    let r := pInit.delivery.received
    let (sess, _) := (FakeCrypto.entropyOfNat 12601).secretKey (role := .session)
    let rotBody := (keyRotationCodec (β := ByteArray)).encode (0, sess.publicKey)
    let w := injectUdp w respIdx (addrOf initIdx)
      (sealData sk kInit dataKeyRotation (some (r + 2)) rotBody 12602)
    let w := injectUdp w respIdx (addrOf initIdx)
      (sealData sk kInit dataCustom (some (r + 1)) (text "gap") 12603)
    let some pBlocked := (w.chat? respIdx gid).bind (·.peer? kInit) | return false
    let notWaiting := w.nodes[respIdx]?.any fun nd => !gLayer.buffered nd.state
    let some (oldest, _) := pBlocked.delivery.unacked.minEntry? | return false
    let ackBody := (ackCodec (β := ByteArray)).encode (0, oldest)
    let wAfter := injectUdp w respIdx (addrOf initIdx)
      (sealData sk kInit unreliableAck none ackBody 12604)
    let some pAfter := (wAfter.chat? respIdx gid).bind (·.peer? kInit) | return false
    return pBlocked.delivery.hasReadyAhead && notWaiting && !pAfter.delivery.hasReadyAhead
      && pAfter.peerSession == some sess.publicKey && wAfter.healthy
  -- Unconfirmed unacked cap (64) and syncPeerCursor drain.
  let syncCursorOk := match mkHandshakedUnconfirmed with
    | none => false
    | some (w, gid, k1, sk) => Id.run do
      let some pTemplate := (w.chat? 0 gid).bind (·.peer? k1) | return false
      let mut extraKeys : Array MKey := #[]
      let mut wc := w
      for i in [0:75] do
        let ek := ((FakeCrypto.entropyOfNat (12700 + i)).secretKey (role := .member)).1.publicKey
        extraKeys := extraKeys.push ek
        let ep : Peer ByteArray Sec :=
          { pTemplate with
            key := ek, confirmed := true, handshaked := true
            addr := some (v4 198 51 100 (20 + i).toUInt8 33445), delivery := {} }
        wc := modChat wc 0 gid fun c => (c.insertPeer ep).getD c
      let r := pTemplate.delivery.received
      let req := (Codec.u16 (β := ByteArray)).encode syncPeers
      let (wc1, wk0) := injectUdpWork wc 0 (addrOf 1)
        (sealData sk k1 dataSyncRequest (some (r + 1)) req 12800)
      let some pMid := (wc1.chat? 0 gid).bind (·.peer? k1) | return false
      let bounded := pMid.delivery.unacked.size == unconfirmedUnacked
        && pMid.pending.get .syncPeers && pMid.pending.syncPeerCursor.isSome
      let collect (wks : Array Work) : Array MKey :=
        wks.filterMap fun item => do
          let pl ← decodePlain? sk item
          guard (pl.type == dataSyncResponse)
          let ann ← GroupAnnounce.codec.decode pl.data
          some ann.key
      let mut seen := collect wk0
      let mut cur := wc1
      for i in [0:30] do
        let some p := (cur.chat? 0 gid).bind (·.peer? k1) | break
        if !p.pending.get .syncPeers then break
        let some (oldest, _) := p.delivery.unacked.minEntry? | break
        let ackBody := (ackCodec (β := ByteArray)).encode (0, oldest)
        let (cur', wk) := injectUdpWork cur 0 (addrOf 1)
          (sealData sk k1 unreliableAck none ackBody (12810 + i))
        cur := cur'
        seen := seen ++ collect wk
      let some pEnd := (cur.chat? 0 gid).bind (·.peer? k1) | return false
      return bounded && !pEnd.pending.get .syncPeers && pEnd.pending.syncPeerCursor.isNone
        && seen.size == 75 && extraKeys.all seen.contains && cur.healthy
  -- Pending inviteRequest, inviteResponse, peerInfo, relayShare, and relayShare due guard.
  let pendingExtraOk := Id.run do
    let (w, gid) := (World.new 2 (relays := true)).createGroup 0 .closed "OE" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
    let k1 := w.selfKey 1 gid
    let some pid := (w.chat? 0 gid).bind (·.endpoint) | return false
    let dueWith := ((w.chat? 0 gid).bind (·.peer? k1)).bind fun p =>
      (peerDeadlines ByteArray Sec).due .relayShare p
    let wNoR := w.hear 0 (.inl (.groupRelays pid #[]))
    let dueWithout := ((wNoR.chat? 0 gid).bind (·.peer? k1)).bind fun p =>
      (peerDeadlines ByteArray Sec).due .relayShare p
    let wf := fillWindow w gid 0 1
    let (wf, _, _) := runOnChat wf 0 gid (Chat.sendInviteRequest k1)
    let (wf, _, _) := runOnChat wf 0 gid (Chat.introduce k1)
    let some pf := (wf.chat? 0 gid).bind (·.peer? k1) | return false
    let some sk := pf.shared | return false
    let wf := injectUdp wf 0 (addrOf 1)
      (sealData sk k1 dataInviteRequest (some (pf.delivery.received + 1)) .empty 12901)
    let (wf, _, _) := runOnChat wf 0 gid (Chat.peerTimed.fire k1 .relayShare)
    let some po := (wf.chat? 0 gid).bind (·.peer? k1) | return false
    let allMarked := po.pending.get .inviteRequest && po.pending.get .inviteResponse
      && po.pending.get .peerInfo && po.pending.get .relayShare
      && ((peerDeadlines ByteArray Sec).due .relayShare po).isNone
    let mut cur := wf
    let mut kinds : Array UInt8 := #[]
    for i in [0:4] do
      let some p := (cur.chat? 0 gid).bind (·.peer? k1) | break
      let some (oldest, _) := p.delivery.unacked.minEntry? | break
      let ackBody := (ackCodec (β := ByteArray)).encode (0, oldest)
      let (cur', wk) := injectUdpWork cur 0 (addrOf 1)
        (sealData sk k1 unreliableAck none ackBody (12910 + i))
      cur := cur'
      for item in wk do
        if let some pl := decodePlain? sk item then
          if pl.number.isSome then kinds := kinds.push pl.type
    let some pe := (cur.chat? 0 gid).bind (·.peer? k1) | return false
    return dueWith.isSome && dueWithout.isNone && allMarked && pe.pending.isEmpty
      && kinds == #[dataInviteRequest, dataInviteResponse, dataPeerInfoResponse, dataRelays]
      && cur.healthy
  -- Slack windows on loadPeers and reconnect plus fire law at earliest.
  let slackOk := Id.run do
    let (wo, ogid) := (World.new 2).createGroup 0 .open_ "Sl" "alice"
    let some co := wo.chat? 0 ogid | return false
    let loadW := (chatDeadlines ByteArray Sec).due .loadPeers co
    let (wc, cgid) := (World.new 2 (withContacts := false)).createGroup 0 .closed "SlC" "alice"
    let (kSk, _) := (FakeCrypto.entropyOfNat 12990).secretKey (role := .member)
    let wc := modChat wc 0 cgid fun c =>
      let entry : TimedOut ByteArray :=
        { peer := { key := kSk.publicKey, addr := some (addrOf 1) }
          lastSeen := wc.now
          nextTry := Interval.periodic wc.now reconnectInterval reconnectSlack }
      { c with timedOut := (c.timedOut.push entry).1 }
    let some cc := wc.chat? 0 cgid | return false
    let recW := (chatDeadlines ByteArray Sec).due .reconnect cc
    let hasSlack (w? : Option Interval) := w?.any fun win => win.earliest < win.latest
    let recFireOk := match recW with
      | none => false
      | some win =>
        let (wc', _) := ({ wc with now := win.earliest }).wakeOneRaw 0
        wc'.healthy && (wc'.nodes[0]?.bind fun nd => gLayer.earliest nd.state).all (win.earliest < ·)
    return hasSlack loadW && hasSlack recW && recFireOk
  pure
    [ holds "L1 invalid sig key leaves peer state untouched" l1Ok
    , holds "L2 shortened password and nick are zero-padded" l2Ok
    , holds "L9 no probe reply while leaving" l9Ok
    , holds "L12 failed key rotation uses separate cooldown" l12Ok
    , holds "we can read a packet that came before the answer to our key rotation" lostBeforeAnswer
    , holds "we use the key from our answer to a key rotation once the peer does" keyAfterAnswer
    , holds "we also send our answer again with it" answerAgain
    , holds "L13 self key rejected in invite accept and confirm" l13Ok
    , holds "B1 GR_ACK_REQ for seq 0 sends nothing" b1Ok
    , holds "contactRemoved updates onlineContacts and loadPeers wake" contactRemovedOk
    , holds "setTopic, rejoin nick/password, and setIgnored guards" actionBugsOk
    , holds "a member with a wrong password gets our settings" staleMemberOk
    , holds "readyAhead clears waiting for blocked dataKeyRotation" readyAheadOk
    , holds "unconfirmed unacked bounded at 64 and syncPeerCursor drains" syncCursorOk
    , holds "pending invite, peerInfo, relayShare flush and relayShare due guard" pendingExtraOk
    , holds "chatDeadlines have slack windows and satisfy fire law" slackOk ]

private def apiErrorAndRejoinChecks : List Check := Id.run do
  let (w, gid) := (World.new 2).createGroup 0 .open_ "Api" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
  let k1 := w.selfKey 1 gid
  let unknownId : GId :=
    ((FakeCrypto.entropyOfNat 13001).signSecretKey (role := .group)).1.publicKey
  let longName := ByteArray.mk (Array.replicate (maxName + 1) 0x61)
  let longNick := ByteArray.mk (Array.replicate (maxNick + 1) 0x62)
  let longPw := ByteArray.mk (Array.replicate (maxPassword + 1) 0x63)
  let longTopic := ByteArray.mk (Array.replicate (maxTopic + 1) 0x64)
  let longMsg := ByteArray.mk (Array.replicate (maxMessage + 1) 0x65)
  let longCustom := ByteArray.mk (Array.replicate (maxCustom + 1) 0x66)
  -- join on active/disconnected group returns alreadyJoined without touching peers.
  let (wDup, dupRes, dupWk) := w.runQ 0 (gLayer.call (.join gid (text "alice2") .empty))
  let dupKept := dupWk.isEmpty && wDup.countOf 0 gid == 2
    && (wDup.chat? 0 gid).any fun c => c.state == .connected && c.nick == text "alice"
  let wDisc := w.call_ 1 (.disconnect gid)
  let (_, dupDisc) := wDisc.call 1 (.join gid .empty .empty)
  -- join and accept validation order.
  let joinErrs :=
    [ (w.call 0 (.join unknownId .empty .empty)).2.bind err?
    , (w.call 0 (.join unknownId longNick .empty)).2.bind err?
    , (w.call 0 (.join unknownId (text "x") longPw)).2.bind err?
    , (w.call 0 (.join zeroGId (text "x") .empty)).2.bind err? ]
  let acceptErrs :=
    [ (w.call 0 (.accept (identity 1) ⟨gid, k1⟩ .empty .empty)).2.bind err?
    , (w.call 0 (.accept (identity 1) ⟨unknownId, k1⟩ .empty .empty)).2.bind err?
    , (w.call 0 (.accept (identity 1) ⟨unknownId, k1⟩ (text "x") longPw)).2.bind err?
    , (w.call 0 (.accept (identity 1) ⟨zeroGId, k1⟩ (text "x") .empty)).2.bind err? ]
  -- rejoin on unknown, active, and disconnected groups plus nick/password bounds.
  let (_, reUnknown) := w.call 0 (.rejoin unknownId (text "alice") .empty)
  let (wReBadNick, reBadNick, reBadNickWk) :=
    w.runQ 1 (gLayer.call (.rejoin gid longNick .empty))
  let (wReBadPw, reBadPw, reBadPwWk) :=
    w.runQ 1 (gLayer.call (.rejoin gid (text "bob") longPw))
  let (wReAct, reActRes) := w.call 1 (.rejoin gid (text "bob2") .empty)
  let reActConnecting := (wReAct.chat? 1 gid).any (·.state == .connecting)
  let wReActDone := wReAct.run 3000
  -- A member can confirm another before the sync completes.
  let (wEarly, earlyRes) := (modChat w 1 gid ({ · with state := .connecting })).call 1
    (.sendMessage gid false (text "early"))
  let wAlone := w.call_ 0 (.join unknownId (text "alice") .empty)
  let (_, aloneRes) := wAlone.call 0 (.sendMessage unknownId false (text "alone"))
  let (wReDisc, reDiscRes) := wDisc.call 1 (.rejoin gid .empty .empty)
  let reDiscOpened := (wReDisc.chat? 1 gid).any fun c =>
    c.state == .connecting && c.endpoint.isSome
  let wReDiscDone := wReDisc.run 3000
  let disabledRejoin := err? (Group.Op.disabled (Group.Op.rejoin (β := ByteArray) unknownId .empty .empty))
  -- Split GroupError cases.
  let splitErrs :=
    [ (w.call 0 (.create .closed .empty (text "a"))).2.bind err?
    , (w.call 0 (.create .closed longName (text "a"))).2.bind err?
    , (w.call 0 (.create .closed (text "g") .empty)).2.bind err?
    , (w.call 0 (.create .closed (text "g") longNick)).2.bind err?
    , (w.call 0 (.sendMessage gid false .empty)).2.bind err?
    , (w.call 0 (.sendMessage gid false longMsg)).2.bind err?
    , (w.call 0 (.sendCustom gid true .empty)).2.bind err?
    , (w.call 0 (.sendCustom gid true longCustom)).2.bind err?
    , (w.call 0 (.setNick gid .empty)).2.bind err?
    , (w.call 0 (.setNick gid longNick)).2.bind err?
    , (w.call 0 (.setTopic gid longTopic)).2.bind err?
    , (w.call 0 (.setPassword gid longPw)).2.bind err?
    , (w.call 0 (.setRole gid k1 .user)).2.bind err?
    , (w.call 0 (.setPeerLimit gid 0)).2.bind err? ]
  pure
    [ holds "join on active group returns alreadyJoined without disconnecting"
        (dupRes.bind err? == some .alreadyJoined && dupKept && dupDisc.bind err? == some .alreadyJoined)
    , equal "join validates nick, password, and chat key" joinErrs
        [some .badNick, some .badNick, some .badPassword, some .badInvite]
    , equal "accept checks alreadyJoined before nick, password, and chat key" acceptErrs
        [some .alreadyJoined, some .badNick, some .badPassword, some .badInvite]
    , equal "rejoin on unknown group returns unknownGroup"
        (reUnknown.bind err?, disabledRejoin) (some .unknownGroup, some .unknownGroup)
    , holds "rejoin rejects oversized nick and password without disconnecting"
        (reBadNick.bind err? == some .badNick && reBadNickWk.isEmpty && wReBadNick.countOf 1 gid == 2
          && reBadPw.bind err? == some .badPassword && reBadPwWk.isEmpty && wReBadPw.countOf 1 gid == 2)
    , holds "rejoin on active group returns exited peers and reconnects"
        ((reActRes.bind ok?).map (·.size) == some 1 && reActConnecting
          && wReActDone.countOf 1 gid == 2
          && (wReActDone.chat? 1 gid).any (·.nick == text "bob2") && wReActDone.healthy)
    , holds "a message reaches confirmed members before the sync completes"
        ((earlyRes.bind ok?).isSome && has ((wEarly.run 1000).events 0) (isMessage (text "early")))
    , equal "a message with no confirmed members to hear it is refused"
        (aloneRes.bind err?) (some .notConnected)
    , holds "rejoin on disconnected group reopens endpoint and reconnects"
        ((reDiscRes.bind ok?).map (·.size) == some 0 && reDiscOpened
          && wReDiscDone.countOf 1 gid == 2 && wReDiscDone.healthy)
    , equal "split GroupError cases match spec" splitErrs
        [ some .empty, some .tooLong, some .badNick, some .badNick
        , some .empty, some .tooLong, some .empty, some .tooLong
        , some .badNick, some .badNick, some .tooLong, some .badPassword
        , some .noChange, some .invalidArg ] ]

private def rolesChangedChecks : List Check := Id.run do
  let isRolesChanged (gid : GId) : GEvent → Bool
    | .rolesChanged g => g == gid
    | _ => false
  let isMod : GEvent → Bool
    | .moderation .. => true
    | _ => false
  let modSyncOk := Id.run do
    let (w, gid) := mkThree
    let k0 := w.selfKey 0 gid
    let k1 := w.selfKey 1 gid
    let w := (w.call_ 0 (.setRole gid k1 .moderator)).run 500
    let some c1 := w.chat? 1 gid | return false
    let some c2 := w.chat? 2 gid | return false
    let some p0 := c2.peer? k0 | return false
    let some sk := p0.shared | return false
    let r := p0.delivery.received
    let wEmpty := (modChat w 2 gid fun c =>
      { c with moderation := { c.moderation with moderators := .empty } }).clearEvents
    let valid := (modListCodec (β := ByteArray)).encode (BoundedArray.truncate #[c1.selfKey.signing])
    let wSync := injectUdp wEmpty 2 (addrOf 0)
      (sealData sk k0 dataModList (some (r + 1)) valid 13101)
    let wSame := injectUdp wSync.clearEvents 2 (addrOf 0)
      (sealData sk k0 dataModList (some (r + 2)) valid 13102)
    return (wSync.chat? 2 gid).any (·.moderation.moderators.contains c1.selfKey.signing)
      && has (wSync.events 2) (isRolesChanged gid)
      && !has (wSync.events 2) isMod
      && !has (wSame.events 2) (isRolesChanged gid)
      && !has (wSame.events 2) isMod
      && wSame.healthy
  let sancSyncOk := Id.run do
    let (w, gid) := mkThree
    let k0 := w.selfKey 0 gid
    let k1 := w.selfKey 1 gid
    let some c0 := w.chat? 0 gid | return false
    let some c2 := w.chat? 2 gid | return false
    let some nd0 := w.nodes[0]? | return false
    let some p0 := c2.peer? k0 | return false
    let some sk := p0.shared | return false
    let signFn (m : ByteArray) : Id (Option (Signature ByteArray)) :=
      nd0.ctx.keys.sign c0.selfSign m
    let some (mod2, _) := c0.moderation.makeObserver c0.selfKey.signing signFn k1
      | return false
    let some creds2 := mod2.credentials | return false
    let pkt := SanctionList.packetCodec.encode ⟨mod2.sanctions, creds2⟩
    let wSanc := injectUdp w.clearEvents 2 (addrOf 0)
      (sealData sk k0 dataSanctions (some (p0.delivery.received + 1)) pkt 13103)
    return (wSanc.chat? 2 gid).any (·.moderation.isObserver k1)
      && wSanc.roleOf 2 1 gid == some .observer
      && has (wSanc.events 2) (isRolesChanged gid)
      && !has (wSanc.events 2) isMod
      && wSanc.healthy
  pure
    [ holds "bulk mod-list sync emits rolesChanged without moderation" modSyncOk
    , holds "bulk sanctions sync emits rolesChanged without moderation" sancSyncOk ]

private def unsettledLogChecks : List Check := Id.run do
  let dueOf (w : World) (i : Nat) (gid : GId) : Option Interval :=
    (w.chat? i gid).bind fun c => (chatDeadlines ByteArray Sec).due .unsettledReport c
  let warnsOf (w : World) (i : Nat) : Array String :=
    ((w.nodes[i]?.map (·.ctx.logs)).getD #[]).filterMap fun l =>
      if l.level == .warn && l.message.startsWith "group not settled: " then some l.message
      else none
  -- Settled idle closed founder chat has no unsettledReport deadline and never wakes.
  let (wIdle, gidIdle) := (World.new 1 (withContacts := false)).createGroup 0 .closed "Idle" "alice"
  let idleDue := dueOf wIdle 0 gidIdle
  let idleWake := wIdle.nodes[0]?.bind fun nd => gLayer.latest nd.state
  -- A connecting chat logs every 10 s for 180 s, then stops, and clears when it settles.
  let (w, gid) := (World.new 2 (withContacts := false)).createGroup 0 .open_ "Uns" "alice"
  let k0 := w.selfKey 0 gid
  let t0 := w.now
  let w := w.call_ 1 (.join gid (text "bob") .empty)
  let initDue := dueOf w 1 gid
  let (w7, _) := ({ w with now := t0 + Duration.seconds 7 }).wakeOneRaw 1
  let warns7 := warnsOf w7 1
  let t10 := t0 + Duration.seconds 10
  let (w10, _) := ({ w7 with now := t10 }).wakeOneRaw 1
  let warns10 := warnsOf w10 1
  let due10 := dueOf w10 1 gid
  let t179 := t0 + Duration.seconds 179
  let (w179, _) := ({ w10 with now := t179 }).wakeOneRaw 1
  let due179 := dueOf w179 1 gid
  let t189 := t0 + Duration.seconds 189
  let (w189, _) := ({ w179 with now := t189 }).wakeOneRaw 1
  let warns189 := warnsOf w189 1
  let due189 := dueOf w189 1 gid
  let anns := BoundedArray.truncate (cap := maxSentAnnounces)
    #[({ key := k0, addr := some (addrOf 0) } : GroupAnnounce ByteArray)]
  let wSettled := (w189.hear 1 (.inr (.inr (.inl (.groupAnnounces gid anns))))).run 3000
  let settledOk :=
    (wSettled.chat? 1 gid).any (fun c =>
      c.state == .connected && c.unconfirmedCount == 0
        && c.unsettledSince.isNone && c.nextUnsettledReport.isNone)
      && (dueOf wSettled 1 gid).isNone
      && (dueOf wSettled 0 gid).isNone
      && wSettled.healthy
  let wDisc := w189.call_ 1 (.disconnect gid)
  let wLeave := (wSettled.setOnline 0 false).call_ 1 (.leave gid (text "bye"))
  -- Connected chat with an unconfirmed peer logs one line per record and clears on timeout.
  let (wc, cgid) := (World.new 2).createGroup 0 .closed "Unconf" "alice"
  let wc := wc.inviteAndAccept cgid 0 1 "bob"
  let tc := wc.now
  let (wc10, _) := ({ wc with now := tc + Duration.seconds 10 }).wakeOneRaw 0
  let cWarns := warnsOf wc10 0
  let (wc12, _) := ({ wc10 with now := tc + unconfirmedTimeout }).wakeOneRaw 0
  let cCleared := (wc12.chat? 0 cgid).any (fun c =>
      c.unconfirmedCount == 0 && c.unsettledSince.isNone && c.nextUnsettledReport.isNone)
    && (dueOf wc12 0 cgid).isNone && wc12.healthy
  pure
    [ equal "settled idle closed founder has no unsettledReport or wake"
        (idleDue, idleWake) (none, none)
    , holds "unsettled chat logs warn at 10 s and stops after 180 s"
        (initDue == some (Interval.periodic t0 unsettledEarlyInterval unsettledEarlySlack)
          && warns7.isEmpty
          && warns10.size == 1
          && warns10.all (fun m => containsSub m "State.connecting" && !m.contains '\n')
          && due10 == some (Interval.periodic t10 unsettledEarlyInterval unsettledEarlySlack)
          && due179 == some (Interval.periodic t179 unsettledEarlyInterval unsettledEarlySlack)
          && warns189.size > (warnsOf w179 1).size
          && due189.isNone
          && (w189.chat? 1 gid).any (fun c => c.unsettledSince.isSome && c.nextUnsettledReport.isNone)
          && w189.healthy)
    , holds "unsettledReport clears once settled, disconnected, or leaving"
        (settledOk && (dueOf wDisc 1 gid).isNone && (dueOf wLeave 1 gid).isNone)
    , holds "unconfirmed peer logs per-line warnings and clears on timeout"
        (cWarns.size == 2 && cWarns.all (!·.contains '\n')
          && cWarns.any (containsSub · "member of ") && cCleared) ]

private def syncStarvationChecks : List Check := Id.run do
  let syncReqSeqs (sk : SharedKey Sec) (wks : Array Work) : Array (UInt64 × UInt16) :=
    wks.filterMap fun item => do
      let pl ← decodePlain? sk item
      guard (pl.type == dataSyncRequest)
      let num ← pl.number
      let (flags, _) ← (Codec.u16 (β := ByteArray)).getFrom pl.data 0
      some (num, flags)
  let hasSyncResp (sk : SharedKey Sec) (wks : Array Work) : Bool :=
    wks.any fun item => (decodePlain? sk item).any (·.type == dataSyncResponse)
  let ackSeq (w : World) (to fromIdx : Nat) (sk : SharedKey Sec) (sender : MKey)
      (seq : UInt64) (seed : Nat) : World :=
    let body := (ackCodec (β := ByteArray)).encode (0, seq)
    injectUdp w to (addrOf fromIdx) (sealData sk sender unreliableAck none body seed)
  let mkPing (c : GChat) (peersChecksum peerCount : UInt16) : Ping :=
    { peersChecksum, peerCount
      stateVersion := c.effectiveStateVersion
      credentialsVersion := c.moderation.credentialsVersion
      rolesChecksum := c.pingRoles
      topicVersion := c.topicVersion
      topicChecksum := c.topicSum
      addr := none }
  -- (1) Responder does not stamp lastSyncResponse when syncPeers-only is rate-limited.
  let responderOk := Id.run do
    let (w, gid) := mkThree
    let k1 := w.selfKey 1 gid
    let k2 := w.selfKey 2 gid
    let t0 := w.now
    let prev := t0 - Duration.seconds 20
    let w := modChat w 0 gid fun c =>
      let c := { c with lastSyncPeerList := none }
      let c := c.modifyPeer k1 ({ · with lastSyncResponse := some prev })
      c.modifyPeer k2 ({ · with lastSyncResponse := some prev })
    let some p1 := (w.chat? 0 gid).bind (·.peer? k1) | return false
    let some p2 := (w.chat? 0 gid).bind (·.peer? k2) | return false
    let some sk1 := p1.shared | return false
    let some sk2 := p2.shared | return false
    let req := (Codec.u16 (β := ByteArray)).encode syncPeers
    let (w1, wk1) := injectUdpWork w 0 (addrOf 1)
      (sealData sk1 k1 dataSyncRequest (some (p1.delivery.received + 1)) req 13201)
    let (w2, wk2) := injectUdpWork w1 0 (addrOf 2)
      (sealData sk2 k2 dataSyncRequest (some (p2.delivery.received + 1)) req 13202)
    let p1Stamped := ((w2.chat? 0 gid).bind (·.peer? k1) |>.bind (·.lastSyncResponse)) == some t0
    let p2Unstamped := ((w2.chat? 0 gid).bind (·.peer? k2) |>.bind (·.lastSyncResponse)) == some prev
    let tLater := t0 + syncPeerListLimit
    let (w3, wk3) := injectUdpWork { w2 with now := tLater } 0 (addrOf 2)
      (sealData sk2 k2 dataSyncRequest (some (p2.delivery.received + 2)) req 13203)
    let p2Later := ((w3.chat? 0 gid).bind (·.peer? k2) |>.bind (·.lastSyncResponse)) == some tLater
    return hasSyncResp sk1 wk1 && p1Stamped && !hasSyncResp sk2 wk2 && p2Unstamped
      && hasSyncResp sk2 wk3 && p2Later && w3.healthy
  -- (2) Requester retries unanswered syncPeers after syncRequestLimit + jitter and clears on reply/idle.
  let requesterOk := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "SR" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 15000
    let k0 := w.selfKey 0 gid
    let retryDue (cur : World) (i : Nat) :=
      (cur.chat? i gid).bind fun c => (chatDeadlines ByteArray Sec).due .syncRetry c
    let idleClear := (retryDue w 0).isNone && (retryDue w 1).isNone
      && (w.chat? 1 gid).any (fun c => c.syncRetryPeer.isNone && c.nextSyncRetry.isNone)
    let some c1 := w.chat? 1 gid | return false
    let some p0 := c1.peer? k0 | return false
    let some sk := p0.shared | return false
    let t0 := w.now
    let mismatchPing := mkPing c1 (c1.peersChecksum + 1) 3
    let (w1, wk1) := injectUdpWork w 1 (addrOf 0)
      (sealData sk k0 unreliablePing none (Wire.encode mismatchPing) 13210)
    let some (seq1, flags1) := (syncReqSeqs sk wk1)[0]? | return false
    let some c1a := w1.chat? 1 gid | return false
    let some win1 := c1a.nextSyncRetry | return false
    let inRange (base : Time) (win : Interval) : Bool :=
      win.earliest == win.latest
        && base + syncRequestLimit ≤ win.earliest
        && win.earliest < base + syncRequestLimit + Duration.millis syncRetryJitterMs
    let armedOk := flags1 == syncPeers && c1a.syncRetryPeer == some k0
      && c1a.syncRetries == 0 && inRange t0 win1
    let w1 := ackSeq w1 1 0 sk k0 seq1 13211
    -- A ping during cooldown keeps the already-armed retry deadline.
    let (wCool, wkCool) := injectUdpWork { w1 with now := t0 + Duration.seconds 5 } 1 (addrOf 0)
      (sealData sk k0 unreliablePing none (Wire.encode mismatchPing) 13212)
    let coolKept := (syncReqSeqs sk wkCool).isEmpty
      && (wCool.chat? 1 gid).bind (·.nextSyncRetry) == some win1
    -- Does not fire before win1.earliest.
    let (wEarly, wkEarly) := ({ wCool with now := win1.earliest - Duration.millis 1 }).wakeOneRaw 1
    let earlyQuiet := (syncReqSeqs sk wkEarly).isEmpty
    -- Fires at win1.earliest with a fresh syncPeers request and advances strictly past now.
    let (w2, wk2) := ({ wEarly with now := win1.earliest }).wakeOneRaw 1
    let some (seq2, flags2) := (syncReqSeqs sk wk2)[0]? | return false
    let some c1b := w2.chat? 1 gid | return false
    let some win2 := c1b.nextSyncRetry | return false
    let retriedOk := seq2 > seq1 && flags2 == syncPeers && c1b.syncRetries == 1
      && inRange win1.earliest win2 && win1.earliest < win2.earliest
    -- Empty dataSyncResponse clears syncRetry.
    let r2 := ((c1b.peer? k0).map (·.delivery.received)).getD 0
    let wResp := injectUdp w2 1 (addrOf 0)
      (sealData sk k0 dataSyncResponse (some (r2 + 1)) .empty 13213)
    let clearedOnResp := (retryDue wResp 1).isNone
      && (wResp.chat? 1 gid).any fun c =>
        c.syncRetryPeer.isNone && c.nextSyncRetry.isNone && c.syncRetries == 0
    -- Ping during cooldown with no retry armed schedules from lastSyncRequest; matching ping clears it.
    let tMid := win1.earliest + Duration.seconds 4
    let (wArm, wkArm) := injectUdpWork { wResp with now := tMid } 1 (addrOf 0)
      (sealData sk k0 unreliablePing none (Wire.encode mismatchPing) 13214)
    let armedFromCool := (syncReqSeqs sk wkArm).isEmpty
      && ((wArm.chat? 1 gid).bind (·.nextSyncRetry)).any (inRange win1.earliest)
    let some cArm := wArm.chat? 1 gid | return false
    let matchPing := mkPing cArm cArm.peersChecksum cArm.confirmedCount.toUInt16
    let wMatch := injectUdp wArm 1 (addrOf 0)
      (sealData sk k0 unreliablePing none (Wire.encode matchPing) 13215)
    let clearedOnPing := (retryDue wMatch 1).isNone
      && (wMatch.chat? 1 gid).any (fun c => c.syncRetryPeer.isNone && c.nextSyncRetry.isNone)
    -- Stops after maxSyncRetries unanswered retries.
    let mut cur := w1
    let mut sentRetries := 0
    for i in [0:maxSyncRetries] do
      let some win := (cur.chat? 1 gid).bind (·.nextSyncRetry) | break
      let (cur', wk) := ({ cur with now := win.earliest }).wakeOneRaw 1
      cur := cur'
      if let some (sq, _) := (syncReqSeqs sk wk)[0]? then
        sentRetries := sentRetries + 1
        cur := ackSeq cur 1 0 sk k0 sq (13220 + i)
    let capOk := sentRetries == maxSyncRetries && (retryDue cur 1).isNone
      && (cur.chat? 1 gid).any (fun c =>
        c.syncRetryPeer.isNone && c.nextSyncRetry.isNone && c.syncRetries == 0)
    return idleClear && armedOk && coolKept && earlyQuiet && retriedOk
      && clearedOnResp && armedFromCool && clearedOnPing && capOk
      && wMatch.healthy && cur.healthy
  -- (3) Closed-group M2 rejects strangers, accepts introduced peer after 12 s timeout
  -- within 60 s, and rejects after 60 s or after kick.
  let introOk := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "Intro" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
    let k0 := w.selfKey 0 gid
    let k1 := w.selfKey 1 gid
    let e := FakeCrypto.entropyOfNat 13301
    let (cSig, e) := e.signSecretKey (role := .member)
    let cBox := cSig.boxKey (β := ByteArray)
    let cKey : MKey := cBox.publicKey
    let (cSess, e) := e.secretKey (role := .session)
    let (sSig, e) := e.signSecretKey (role := .member)
    let sBox := sSig.boxKey (β := ByteArray)
    let sKey : MKey := sBox.publicKey
    let (sSess, _) := e.secretKey (role := .session)
    let cHs (j : UInt8) : Handshake ByteArray :=
      { response := false, session := cSess.publicKey, sig := cSig.publicKey
        request := requestPeerInfo, join := j, relay := none }
    let sHs : Handshake ByteArray :=
      { response := false, session := sSess.publicKey, sig := sSig.publicKey
        request := requestInvite, join := joinPrivate, relay := none }
    let some cPrivPkt := sealHandshakeRaw cBox k1 (cHs joinPrivate) 13302 | return false
    let some cPubPkt := sealHandshakeRaw cBox k1 (cHs joinPublic) 13303 | return false
    let some sPkt := sealHandshakeRaw sBox k1 sHs 13304 | return false
    let (wStr0, wkStr0) := injectUdpWork w 1 (addrOf 3) sPkt
    let strangerRej0 := !((wStr0.chat? 1 gid).any (·.peers.contains sKey)) && wkStr0.isEmpty
    let t0 := w.now
    let wReq := modChat w 1 gid fun c =>
      c.modifyPeer k0 ({ · with syncRequested := true, syncResponses := 0 })
    let some p0 := (wReq.chat? 1 gid).bind (·.peer? k0) | return false
    let some sk := p0.shared | return false
    let r0 := p0.delivery.received
    let ann : GroupAnnounce ByteArray := { key := cKey, addr := some (addrOf 2) }
    let (wIntro, _) := injectUdpWork wReq 1 (addrOf 0)
      (sealData sk k0 dataSyncResponse (some (r0 + 1)) (GroupAnnounce.codec.encode ann) 13310)
    let introSize := (wIntro.nodes[1]?.bind fun nd =>
      (gLayer.sizes nd.state).find? (·.name == "group.introduced")).map fun s => (s.count, s.limit)
    let (wEvicted, _) := ({ wIntro with now := t0 + unconfirmedTimeout }).wakeOneRaw 1
    let evicted := ((wEvicted.chat? 1 gid).bind (·.peer? cKey)).isNone
    -- Within 60 s: introduced joinPrivate accepted; joinPublic and stranger rejected.
    let (wAcc, wkAcc) := injectUdpWork { wEvicted with now := t0 + Duration.seconds 20 } 1 (addrOf 2) cPrivPkt
    let accOk := (wAcc.chat? 1 gid).any (·.peers.contains cKey) && !wkAcc.isEmpty
    let (wPub, wkPub) := injectUdpWork { wEvicted with now := t0 + Duration.seconds 20 } 1 (addrOf 2) cPubPkt
    let pubRej := !((wPub.chat? 1 gid).any (·.peers.contains cKey)) && wkPub.isEmpty
    let (wStr1, wkStr1) := injectUdpWork { wEvicted with now := t0 + Duration.seconds 20 } 1 (addrOf 3) sPkt
    let strangerRej1 := !((wStr1.chat? 1 gid).any (·.peers.contains sKey)) && wkStr1.isEmpty
    -- At 60 s (expired): rejected.
    let (wExp, wkExp) := injectUdpWork { wEvicted with now := t0 + introducedTtl } 1 (addrOf 2) cPrivPkt
    let expRej := !((wExp.chat? 1 gid).any (·.peers.contains cKey)) && wkExp.isEmpty
    -- Kicked after unconfirmed timeout: rejected.
    let kickBody := ByteArray.mk #[castKick] ++ Wire.encode cKey
    let wKickLate := injectUdp { wEvicted with now := t0 + Duration.seconds 15 } 1 (addrOf 0)
      (sealData sk k0 dataBroadcast (some (r0 + 2)) kickBody 13311)
    let (wAfterKickLate, wkKickLate) :=
      injectUdpWork { wKickLate with now := t0 + Duration.seconds 20 } 1 (addrOf 2) cPrivPkt
    let kickLateRej := !((wAfterKickLate.chat? 1 gid).any (·.peers.contains cKey)) && wkKickLate.isEmpty
    -- Kicked while still in peers: rejected.
    let wKickEarly := injectUdp { wIntro with now := t0 + Duration.seconds 2 } 1 (addrOf 0)
      (sealData sk k0 dataBroadcast (some (r0 + 2)) kickBody 13312)
    let (wAfterKickEarly, wkKickEarly) :=
      injectUdpWork { wKickEarly with now := t0 + Duration.seconds 3 } 1 (addrOf 2) cPrivPkt
    let kickEarlyRej := !((wAfterKickEarly.chat? 1 gid).any (·.peers.contains cKey)) && wkKickEarly.isEmpty
    -- Unauthenticated public announces do not populate introduced.
    let (wo, ogid) := (World.new 1 (withContacts := false)).createGroup 0 .open_ "OA" "alice"
    let anns := BoundedArray.truncate (cap := maxSentAnnounces) #[ann]
    let (wo, _, _) := wo.runH 0 (gLayer.handleEvent (.inr (.inr (.inl (.groupAnnounces ogid anns)))))
    let annNotIntro := (wo.chat? 0 ogid).any (·.introduced.isEmpty)
    return strangerRej0 && introSize == some (1, some maxIntroduced) && evicted
      && accOk && pubRej && strangerRej1 && expRej && kickLateRej && kickEarlyRej && annNotIntro
      && wAcc.healthy && wExp.healthy && wAfterKickLate.healthy && wAfterKickEarly.healthy
  pure
    [ holds "responder skips stamping lastSyncResponse on rate-limited syncPeers" responderOk
    , holds "requester retries unanswered syncPeers with jitter and clears on reply" requesterOk
    , holds "closed-group M2 remembers introduced peers for 60 s and forgets on kick" introOk ]

private def hardeningAndGapChecks : List Check := Id.run do
  -- 1. H4 caveat: Handshake.relay with .udp transport is rejected by addRelay.
  let udpRelayRejected := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .open_ "H4Udp" "alice"
    let w := w.inviteAndAccept gid 0 1 "bob"
    let some c0 := w.chat? 0 gid | return false
    let some c1 := w.chat? 1 gid | return false
    let some nd1 := w.nodes[1]? | return false
    let k0 := c0.selfKey.encryption
    let k1 := c1.selfKey.encryption
    let (sess, _) := (FakeCrypto.entropyOfNat 14001).secretKey (role := .session)
    let udpRelay := AnyNode.ofUdp (relayOf 5 0)
    let hs : Handshake ByteArray :=
      { response := false, session := sess.publicKey, sig := c1.selfKey.signing
        request := requestInvite, join := joinPublic, relay := some udpRelay }
    let some pkt := sealHandshake nd1 c1.selfBox k1 k0 hs 14002 | return false
    let w' := injectUdp w 0 (addrOf 1) pkt
    return ((w'.chat? 0 gid).bind (·.peer? k1)).any fun p =>
      p.relays.isEmpty && p.ownRelays.isEmpty
  -- 2. M9 caveat: WAN handlePing drops non-public and port-0 addresses even without UDP.
  let m9NonPublicRejected := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "M9Wan" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
    let k1 := w.selfKey 1 gid
    let w := modChat w 0 gid fun c =>
      let c := { c with cfg := { c.cfg with lan := false }, selfAddr := some (addrOf 0) }
      c.modifyPeer k1 fun p => { p with route := some .tcp, addr := none }
    let some c0 := w.chat? 0 gid | return false
    let some p1 := c0.peer? k1 | return false
    let some sk := p1.shared | return false
    let badAddrs : List SocketAddr :=
      [ v4 127 0 0 1 33445, v4 169 254 169 254 33445
      , v4 10 0 0 1 33445, v4 0 0 0 0 33445, v4 203 0 113 5 0 ]
    let mut cur := w
    let mut seed := 14100
    for a in badAddrs do
      let ping : Ping :=
        { peersChecksum := c0.peersChecksum, peerCount := c0.confirmedCount.toUInt16
          stateVersion := c0.effectiveStateVersion, credentialsVersion := c0.moderation.credentialsVersion
          rolesChecksum := c0.pingRoles, topicVersion := c0.topicVersion
          topicChecksum := c0.topicSum, addr := some a }
      cur := injectUdp cur 0 (addrOf 1) (sealData sk k1 unreliablePing none (Wire.encode ping) seed)
      seed := seed + 1
    let stillNone := ((cur.chat? 0 gid).bind (·.peer? k1)).any (·.addr.isNone)
    let goodAddr := v4 203 0 113 5 33445
    let goodPing : Ping :=
      { peersChecksum := c0.peersChecksum, peerCount := c0.confirmedCount.toUInt16
        stateVersion := c0.effectiveStateVersion, credentialsVersion := c0.moderation.credentialsVersion
        rolesChecksum := c0.pingRoles, topicVersion := c0.topicVersion
        topicChecksum := c0.topicSum, addr := some goodAddr }
    let curGood := injectUdp cur 0 (addrOf 1)
      (sealData sk k1 unreliablePing none (Wire.encode goodPing) seed)
    let gotGood := ((curGood.chat? 0 gid).bind (·.peer? k1)).any (·.addr == some goodAddr)
    return stillNone && gotGood
  -- 3. M2 caveat: unauthorized strangers don't get into a closed group.
  let m2Outside := Id.run do
    let (w, gid) := (World.new 2).createGroup 0 .closed "M2Starve" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
    let k1 := w.selfKey 1 gid
    let mut cur := w
    for i in [0:40] do
      let e := FakeCrypto.entropyOfNat (14200 + i * 3)
      let (sSig, e) := e.signSecretKey (role := .member)
      let sBox := sSig.boxKey (β := ByteArray)
      let (sSess, _) := e.secretKey (role := .session)
      let hs : Handshake ByteArray :=
        { response := false, session := sSess.publicKey, sig := sSig.publicKey
          request := requestInvite, join := joinPrivate, relay := none }
      if let some pkt := sealHandshakeRaw sBox k1 hs (14201 + i * 3) then
        cur := injectUdp cur 1 (v4 203 0 113 ((i % 200) + 1).toUInt8 4000) pkt
    return (cur.chat? 1 gid).any (·.unconfirmedCount == 0)
  -- 4. L6 and OnionRouter own-group wiring: open group registers its announce in
  -- both Rendezvous and OnionRouter, updates on selfAddr change, clears on closed,
  -- re-registers on open, and clears on leave.
  let l6Ok := Id.run do
    let (w, gid) := (World.new 1 (withContacts := false)).createGroup 0 .open_ "L6" "alice"
    let searchingOpen := (w.chat? 0 gid).any (·.searching)
      && (w.nodes[0]?.any (·.lower.searches.contains gid))
      && (w.nodes[0]?.bind (·.lower.ownGroups[gid]?)).any (·.addr == some (addrOf 0))
    let movedAddr := v4 198 51 100 42 33445
    let wMoved := w.hear 0 (.inl (.selfAddr (some movedAddr)))
    let updatedOwn := (wMoved.nodes[0]?.bind (·.lower.ownGroups[gid]?)).any (·.addr == some movedAddr)
    let wClosed := wMoved.call_ 0 (.setPrivacy gid .closed)
    let stoppedClosed := (wClosed.chat? 0 gid).any (!·.searching)
      && (wClosed.nodes[0]?.any (!·.lower.searches.contains gid))
      && (wClosed.nodes[0]?.any (!·.lower.ownGroups.contains gid))
    let wReopened := wClosed.call_ 0 (.setPrivacy gid .open_)
    let reopenedOwn := (wReopened.nodes[0]?.bind (·.lower.ownGroups[gid]?)).any (·.addr == some movedAddr)
    let wLeft := wReopened.call_ 0 (.leave gid (text "bye"))
    let removed := (wLeft.chat? 0 gid).isNone
      && (wLeft.nodes[0]?.any (!·.lower.searches.contains gid))
      && (wLeft.nodes[0]?.any (!·.lower.ownGroups.contains gid))
    return searchingOpen && updatedOwn && stoppedClosed && reopenedOwn && removed && wLeft.healthy
  -- 5. L10: peer deletion immediately calls endpoint removePeer and allows clean rejoin.
  let l10Ok := Id.run do
    let (w, gid) := (World.new 3).createGroup 0 .closed "L10" "alice"
    let w := (w.inviteAndAccept gid 0 1 "bob").run 1000
    let k1 := w.selfKey 1 gid
    let epHasPeer (cur : World) (k : MKey) : Bool :=
      (do
        let nd ← cur.nodes[0]?
        let c ← nd.state.chats.get? gid
        let pid ← c.endpoint
        let sp ← nd.lower.endpoints[pid]?
        some (sp.peers.contains k)).getD false
    let beforeHas := epHasPeer w k1
    let wKicked := (w.call_ 0 (.kick gid k1)).run 1000
    let afterRemoved := !epHasPeer wKicked k1 && ((wKicked.chat? 0 gid).bind (·.peer? k1)).isNone
    let wCarol := (wKicked.inviteAndAccept gid 0 2 "carol").run 2000
    let k2 := wCarol.selfKey 2 gid
    let carolJoined := epHasPeer wCarol k2
      && ((wCarol.chat? 0 gid).bind (·.peer? k2)).any (·.confirmed)
    return beforeHas && afterRemoved && carolJoined && wCarol.healthy
  -- 6. M2: forget offline kicked peers from saved and timedOut so rejoin fails.
  let m2OfflineKickOk := Id.run do
    let (w, gid) := mkThree
    let k0 := w.selfKey 0 gid
    let k1 := w.selfKey 1 gid
    let k2 := w.selfKey 2 gid
    let w := w.setOnline 2 false
    let w := ({ w with now := w.now + Duration.seconds 30 }).wakeOne 0
    let w := ({ w with now := w.now + Duration.seconds 30 }).wakeOne 1
    let some bBefore := w.chat? 1 gid | return false
    let some c2 := w.chat? 2 gid | return false
    let some nd2 := w.nodes[2]? | return false
    let some p0OnBob := bBefore.peer? k0 | return false
    let some sk01 := p0OnBob.shared | return false
    let hadOffline := !bBefore.peers.contains k2
      && bBefore.saved.any (·.key == k2)
      && bBefore.timedOut.any (·.peer.key == k2)
    let kickBody := ByteArray.mk #[castKick] ++ k2.bytes.data
    -- An offline moderator is not forgotten by a kick while still on the moderator list.
    let mods := BoundedArray.truncate (cap := maxModerators) #[c2.selfKey.signing]
    let wMod := modChat w 1 gid fun c => { c with moderation := c.moderation.setModerators mods }
    let wModKicked := injectUdp wMod 1 (addrOf 0)
      (sealData sk01 k0 dataBroadcast (some (p0OnBob.delivery.received + 1)) kickBody 14300)
    let modKept := (wModKicked.chat? 1 gid).any fun c =>
      c.saved.any (·.key == k2) && c.timedOut.any (·.peer.key == k2)
    let wKicked := injectUdp w 1 (addrOf 0)
      (sealData sk01 k0 dataBroadcast (some (p0OnBob.delivery.received + 1)) kickBody 14301)
    let some bAfter := wKicked.chat? 1 gid | return false
    let forgotten := !bAfter.saved.any (·.key == k2)
      && !bAfter.timedOut.any (·.peer.key == k2)
      && !bAfter.isKnownPeer k2 wKicked.now
    let (sess, _) := (FakeCrypto.entropyOfNat 14302).secretKey (role := .session)
    let hs : Handshake ByteArray :=
      { response := false, session := sess.publicKey, sig := c2.selfKey.signing
        request := requestInvite, join := joinPrivate, relay := none }
    let some pkt := sealHandshake nd2 c2.selfBox k2 k1 hs 14303 | return false
    let (wRejoin, wkRejoin) := injectUdpWork wKicked 1 (addrOf 2) pkt
    let rejected := wkRejoin.isEmpty && !((wRejoin.chat? 1 gid).any (·.peers.contains k2))
    return hadOffline && modKept && forgotten && rejected && wModKicked.healthy && wRejoin.healthy
  pure
    [ holds "H4 Handshake.relay ignores non-TCP (UDP) relay" udpRelayRejected
    , holds "M9 WAN handlePing ignores non-public and port-0 ping.addr" m9NonPublicRejected
    , holds "M2 closed group ignores handshakes of strangers" m2Outside
    , holds "L6 open-to-closed-to-leave stops search and removes group cleanly" l6Ok
    , holds "L10 peer deletion removes endpoint peer immediately and next peer joins cleanly" l10Ok
    , holds "M2 kick of offline member clears saved and timedOut and blocks rejoin" m2OfflineKickOk ]

private def reflectionChecks : List Check := Id.run do
  let (w, gid) := (World.new 2).createGroup 0 .closed "Reflect" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 2000
  let w := w.clearEvents
  let k0 := w.selfKey 0 gid
  let k1 := w.selfKey 1 gid
  let rewriteSender (pkt : ByteArray) (sender : MKey) : ByteArray :=
    pkt.extract 0 1 ++ sender.bytes.data ++ pkt.extract 33 pkt.size
  -- 1. Reflected 0x5b lossless packet from Bob must not be accepted by Bob as Alice.
  let recvBefore := ((w.chat? 1 gid).bind (·.peer? k0)).map (·.delivery.received)
  let (wSent, _, workLossless) := w.runQ 1 (gLayer.call (.sendMessage gid false (text "from bob")))
  let losslessPkt? := workLossless.findSome? fun
    | .datagram 0 _ bytes => if bytes[0]? == some 0x5b then some bytes else none
    | _ => none
  let losslessRejected := match losslessPkt? with
    | none => false
    | some pkt =>
      let reflected := rewriteSender pkt k0
      let wRef := injectUdp wSent 1 (addrOf 0) reflected
      let recvAfter := ((wRef.chat? 1 gid).bind (·.peer? k0)).map fun p => p.delivery.received
      !has (wRef.events 1) (isMessage (text "from bob")) && recvAfter == recvBefore
  -- 2. Reflected 0x5c lossy packet from Bob must not be accepted by Bob as Alice.
  let (wSent2, _, workLossy) := wSent.runQ 1 (gLayer.call (.sendCustom gid false (text "lossy-echo")))
  let lossyPkt? := workLossy.findSome? fun
    | .datagram 0 _ bytes => if bytes[0]? == some 0x5c then some bytes else none
    | _ => none
  let lossyRejected := match lossyPkt? with
    | none => false
    | some pkt =>
      let reflected := rewriteSender pkt k0
      let wRef := injectUdp wSent2 1 (addrOf 0) reflected
      !has (wRef.events 1) fun | .custom _ _ false d => d == text "lossy-echo" | _ => false
  -- 3. Genuine packets between Bob and Alice still deliver both ways.
  let wDelivered := wSent2.pump (workLossless ++ workLossy)
  let aliceGot := has (wDelivered.events 0) (isMessage (text "from bob"))
    && has (wDelivered.events 0) fun | .custom _ k false d => k == k1 && d == text "lossy-echo" | _ => false
  let wReply := (wDelivered.call_ 0 (.sendMessage gid false (text "from alice"))).run 500
  let bobGot := has (wReply.events 1) (isMessage (text "from alice"))
  pure
    [ holds "reflected 0x5b lossless group packet rejected" losslessRejected
    , holds "reflected 0x5c lossy group packet rejected" lossyRejected
    , holds "genuine group packets still deliver both ways" (aliceGot && bobGot && wReply.healthy) ]

def main : IO UInt32 :=
  run (joinChecks ++ probeChecks ++ threeChecks ++ longPrivateChecks ++ topicChecks ++ rankChecks ++ founderChecks
    ++ lifeChecks ++ dueChecks ++ relayChecks ++ relayShareChecks ++ newAddressChecks ++ homeChecks
    ++ strangersAtHomeChecks
    ++ knockChecks ++ strangerChecks ++ crowdChecks ++ listeningChecks ++ lossChecks ++ crossChecks
    ++ passwordChecks ++ announceChecks ++ saveChecks ++ deliveryChecks
    ++ lostPacketChecks ++ lossyGroupChecks
    ++ moderationChecks ++ partialFailureChecks ++ backpressureChecks ++ lifecycleChecks
    ++ lateRotationChecks ++ fireLawAndRotationChecks ++ review3bChecks ++ review5Checks ++ review11Checks
    ++ manyAheadChecks
    ++ review20bChecks ++ reviewExtraChecks ++ auditHighChecks ++ auditMediumChecks
    ++ auditLowAndBugChecks ++ apiErrorAndRejoinChecks ++ rolesChangedChecks
    ++ unsettledLogChecks ++ syncStarvationChecks ++ hardeningAndGapChecks ++ reflectionChecks)
