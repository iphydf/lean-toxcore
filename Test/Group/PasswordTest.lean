import Test.Check
import Test.Group.World

/-!
Test who gets a new password. Also test who can join a group and who must leave.

Only the founder tells members a new password. Everybody else must show that they know the
password first. Members with the right password must find each other. They must not leave
because another member has an old one.

Some nodes don't follow the rules here. A kicked member can use a changed client.
-/

open scoped Test.FakeCrypto
open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Tox.Group Test Test.GroupWorld

/-- Create a group with node 0 as founder, and invite all nodes below `n`. All nodes are
contacts. -/
private def party (n : Nat) (password : String := "old") (privacy : Privacy := .closed)
    (size : Nat := n) : World × GId :=
  let (w, gid) := (World.new size).createGroup 0 privacy "Group" "0"
  let w := w.call_ 0 (.setPassword gid (text password))
  ((List.range' 1 (n - 1)).foldl (init := w) fun w i =>
    (w.inviteAndAccept gid 0 i s!"{i}" password).run 5000, gid)

private def wait (minutes : Nat) (w : World) : World :=
  (List.range minutes).foldl (init := w) fun w _ => w.run 60_000

/-- Set the password "new". -/
private def protect (gid : GId) (w : World) : World :=
  (w.call_ 0 (.setPassword gid (text "new"))).run 5000

private def kick (gid : GId) (i target : Nat) (w : World) : World :=
  (w.call_ i (.kick gid (w.selfKey target gid))).run 5000

private def setRole (gid : GId) (target : Nat) (role : Role) (w : World) : World :=
  (w.call_ 0 (.setRole gid (w.selfKey target gid) role)).run 5000

private def rejoin (gid : GId) (i : Nat) (password : String) (w : World) : World :=
  w.call_ i (.rejoin gid .empty (text password))

/-- Restart node `i` from an older save file. -/
private def restore (earlier : World) (i : Nat) (w : World) : World :=
  let old? := earlier.nodes[i]?.map ({ · with ctx.entropy := FakeCrypto.entropyOfNat 9000 })
  { w with nodes := w.nodes.modify i old?.getD }.restart i

/-- Get the members that node `i` sees. -/
private def sees (gid : GId) (w : World) (i : Nat) : List Nat :=
  (List.range w.nodes.size).filter fun j =>
    i != j && ((w.chat? i gid).bind (·.peer? (w.selfKey j gid))).any (·.confirmed)

/-- Check if node `i` was told that it needs another password. -/
private def isRejected (w : World) (i : Nat) : Bool :=
  has (w.events i) (· matches .rejected _ .password)

/-- Check if the tapped node received this password. -/
private def heard (w : World) (password : String) : Bool :=
  w.tape.any (contains · (text password))

/-- Cut the connection between two nodes. -/
private def cut (a b i j : Nat) (_ : ByteArray) : Bool := (i, j) != (a, b) && (i, j) != (b, a)

/-- Drop all broadcasts and rejections for a node. A changed client can ignore kicks. -/
private def deaf (node : Nat) (_ to : Nat) (bytes : ByteArray) : Bool :=
  to != node || !(plain? bytes).any fun p =>
    if p.number.isSome then p.type == dataBroadcast else p.type == unreliableReject

/-- Check that we don't send a new password to nodes that may have been kicked. -/
private def secretChecks : List Check :=
  let (w, gid) := party 4
  -- Check if the node hears the new password. Also return who sees the node and if it is rejected.
  let watch (node : Nat) (w : World) (minutes : Nat := 2) : Bool × List Nat × Bool :=
    let w := wait minutes { w with tapped := some node }
    (heard w "new", (List.range 4).filter fun i => (sees gid w i).contains node,
      isRejected w node)
  -- The founder is offline when node 3 comes back.
  let away := protect gid ({ w with unplugged := [3] }.run 120_000)
  let away := { away.setOnline 0 false with unplugged := [] }
  let unseen := protect gid (wait 3 { w with passes := cut 0 3 })
  -- Node 1 kicks node 3 while the founder is cut off. The founder comes back and takes the role
  -- from node 1.
  let missed := kick gid 1 3 ({ setRole gid 1 .moderator w with unplugged := [0] }.run 120_000)
  let missed := protect gid (setRole gid 1 .user ({ missed with unplugged := [] }.run 40_000))
  -- The founder restores a backup from before a kick. It meets the kicked node before all others.
  let kicked := protect gid (kick gid 0 3 (w.setOnline 3 false))
  let restored := { restore w 0 kicked with
    part := fun i => if i == 1 || i == 2 then 1 else 0, passes := deaf 3 }
  let restored := { (restored.setOnline 3 true).run 60_000 with part := fun _ => 0 }
  -- Node 1 is alone and asks its contacts. Node 2 is one of them, but was kicked.
  let lonely := ((protect gid (kick gid 0 2 w)).setOnline 0 false).setOnline 3 false
  let lonely := rejoin gid 2 "" (lonely.run 120_000)
  -- The founder rejects the password that the user of node 1 enters. It doesn't tell node 3 the new
  -- one, because the moderator can have kicked it.
  let typo := protect gid (((setRole gid 2 .moderator w).setOnline 3 false).run 70_000)
  let typo := rejoin gid 1 "typo" { typo.setOnline 3 true with passes := deaf 3 }
  -- Kick node 3 while nodes 2 and 3 are away. They come back at the same time. Enter the new
  -- password on node 2.
  let both := protect gid (kick gid 0 3 ((w.setOnline 2 false).setOnline 3 false))
  let both := (((both.setOnline 0 false).run 70_000).setOnline 2 true).setOnline 3 true
  let both := (rejoin gid 2 "new" (both.run 100)).run 30_000
  -- Node 3 joins while node 1 is away, and is kicked while node 2 is away. After that, the founder
  -- sets the first password. Node 2 has missed all of this and introduces node 3 to node 1.
  let (first, id) := party 3 "" (size := 4)
  let first := ((first.setOnline 1 false).run 70_000).inviteAndAccept id 0 3 "3"
  let first := protect id (kick id 0 3 (((first.run 5000).setOnline 2 false).setOnline 3 false))
  let first := ((first.setOnline 0 false).setOnline 2 true).setOnline 3 true
  let first := rejoin id 1 "new" ((first.run 60_000).setOnline 1 true)
  [ equal "a member that was away doesn't get the new password" (watch 3 away) (false, [], true)
  , equal "a member that the founder can't see doesn't get it" (watch 3 unseen) (false, [], true)
  , equal "a member that a former moderator kicked doesn't get it"
      (watch 3 (rejoin gid 3 "" missed)).1 false
  , equal "a founder with an old backup doesn't tell it" (watch 3 restored 5).1 false
  , equal "also not after it changes another setting"
      (watch 3 (({ restored.run 20_000 with tapped := some 3 }.call_ 0 (.setPeerLimit gid 50)).run 5000) 5).1
      false
  , equal "a kicked contact doesn't get it from a member that is alone"
      (watch 2 lonely) (false, [], false)
  , equal "a member that was away doesn't get it when another one enters a wrong password"
      ((watch 3 typo).1, sees gid (wait 1 typo) 1) (false, [0, 2])
  , equal "a kicked member doesn't come back with somebody who enters the new password"
      ([1, 2].map (sees gid both)) [[2], [1]]
  , equal "a password from our user only goes to members that we know" (watch 3 first).1 false ]

/-- Newcomers have to send their password first. Other contacts must not get it. -/
private def newcomerChecks : List Check :=
  -- Node 1 accepts an invite of node 0, which is cut off at first. Node 2 is another contact. It
  -- knows the ID of the group and sends us a contact packet every five seconds. If `later` is set,
  -- the user of node 1 doesn't enter the password before node 0 is back.
  let waits (lure : GId → MKey → ContactPacket ByteArray) (password : String := "new")
      (later : Bool := false) : Bool × List Nat :=
    let (w, gid) := (World.new 3).createGroup 0 .closed "Group" "0"
    let w := w.call_ 0 (.setPassword gid (text password))
    let w := w.call_ 0 (.invite gid (identity 1))
    let w := w.call_ 2 (.join gid (text "2") (text "guess"))
    match w.nodes[1]?.bind (·.invites.back?) with
    | none => (true, [])
    | some (sender, invite, _) =>
      let w := { w with unplugged := [0], tapped := some 2 }
      let w := w.call_ 1 (.accept sender invite (text "1") (text (if later then "" else password)))
      let packet := Wire.encode (lure gid (w.selfKey 2 gid))
      let minute (w : World) : World := (List.range 12).foldl (init := w) fun w _ =>
        (w.pump #[.fromContact 1 2 packet]).run 5000
      let w := minute { minute w with unplugged := [] }
      let w := if later then minute (rejoin gid 1 password w) else w
      (heard w "new", sees gid w 1)
  -- Node 2 was kicked. It comes back with a new key when node 1 is alone.
  let (w, gid) := party 3 ""
  let w := ((kick gid 0 2 w).setOnline 0 false).run 120_000
  let w := (w.call_ 2 (.leave gid .empty)).run 1000
  let w := w.call_ 2 (.join gid (text "2") .empty)
  let answer := Wire.encode (ContactPacket.probeResponse gid (w.selfKey 2 gid) .empty)
  let w := (List.range 12).foldl (init := w) fun w _ =>
    (w.pump #[.fromContact 1 2 answer]).run 5000
  -- Node 3 joins an open group by its ID and doesn't enter a password. It finds three members at
  -- once.
  let (public_, openId) := (World.new 4 (withContacts := false)).createGroup 0 .open_ "Group" "0"
  let public_ := public_.call_ 0 (.setPassword openId (text "new"))
  let finds (w : World) (i : Nat) : World :=
    let announces : Array (GroupAnnounce ByteArray) := (Array.range i).map fun j =>
      { key := w.selfKey j openId, addr := some (addrOf j) }
    (w.hear i (.inr (.inr (.inl (.groupAnnounces openId (.truncate announces)))))).run 5000
  let joins (w : World) (i : Nat) (password : String) : World :=
    finds (w.call_ i (.join openId (text s!"{i}") (text password))) i
  let public_ := joins (joins public_ 1 "new") 2 "new"
  let public_ := (List.range 6).foldl (init := joins public_ 3 "") fun w _ => finds w 3
  -- Node 0 is cut off when node 1 accepts the invite. After that, contact packets are slower than
  -- datagrams.
  let (invited, id) := (World.new 2).createGroup 0 .closed "Group" "0"
  let invited := invited.call_ 0 (.invite id (identity 1))
  let slow (lost : Nat) : Nat :=
    match invited.nodes[1]?.bind (·.invites.back?) with
    | none => 0
    | some (sender, invite, _) =>
      let w := { invited with unplugged := [0] }.call_ 1 (.accept sender invite (text "1") .empty)
      let w := w.run 14_000
      let w := { w with
        unplugged := [], latency := some fun _ => .millis 10, lost := (· == w.datagrams + lost) }
      (wait 3 w).countOf 0 id
  [ equal "a newcomer waits for the contact that invited it"
      (waits fun gid key => .probeResponse gid key .empty) (false, [0])
  , equal "it doesn't switch to another contact"
      (waits fun gid key => .invite ⟨gid, key⟩ (text "Group")) (false, [0])
  , equal "also if there is no password"
      (waits (fun gid key => .invite ⟨gid, key⟩ (text "Group")) "") (false, [0])
  , equal "also if our user enters the password later"
      (waits (fun gid key => .invite ⟨gid, key⟩ (text "Group")) (later := true)) (false, [0])
  , equal "a contact with a new key needs an invite" (sees gid w 1) []
  , equal "somebody without the password soon hears that it needs one"
      ((List.range 3).map (sees openId public_ · |>.length), isRejected public_ 3) ([2, 2, 2], true)
  , equal "an invited contact gets in if a datagram is lost"
      ((List.range 12).filter (slow · != 2)) [] ]

/-! ### Changed clients -/

private def session : SecretKey Sec .session :=
  ((FakeCrypto.entropyOfNat 8000).secretKey (role := .session)).1

private def passwordField (password : String) : ByteArray :=
  (paddedRaw (β := ByteArray) maxPassword).encode (text password)

/-- Send a packet from node `i` to node `to`. Node `i` must have started a `session` there. -/
private def speak (gid : GId) (i to : Nat) (type : UInt8) (number : Option Nat) (body : ByteArray)
    (w : World) : World :=
  let peer? := (w.chat? to gid).bind (·.peer? (w.selfKey i gid))
  match peer?.bind fun p => session.shared (p.session.publicKey : PublicKey ByteArray .session) with
  | none => w
  | some shared =>
    w.pump #[.datagram to (addrOf i) (sealData shared (w.selfKey i gid) type
      (number.map (·.toUInt64)) body (90_000 + w.datagrams))]

/-- Send a handshake from node `i` to node `to`. -/
private def knock (gid : GId) (i to : Nat) (w : World) : World :=
  let target := w.selfKey to gid
  let (w, packet?, _) := runOnChat w i gid do
    let c ← get
    let hs : Handshake ByteArray :=
      { response := false, session := session.publicKey, sig := c.selfKey.signing
        request := requestInvite, join := joinPrivate, relay := none }
    return (← Handler.keySeal c.selfBox target hs).map fun (nonce, box) =>
      Wire.encode (Packet.handshake c.selfKey.encryption target nonce box.cipher)
  packet?.join.elim w fun packet => w.pump #[.datagram to (addrOf i) packet]

/-- Start a `session` of node `i` with node `to`. -/
private def meet (gid : GId) (i to : Nat) (w : World) : World :=
  speak gid i to dataHandshakeAck (some 2) .empty (knock gid i to w)

/-- Check that a changed client can't get the new password, get in, or keep others out. -/
private def intruderChecks : List Check :=
  -- Node 3 was kicked and comes back with the old password. Nobody sees it because it doesn't
  -- introduce itself.
  let (w, gid) := party 4 (privacy := .open_)
  let w := kick gid 0 3 w
  let ask := speak gid 3
  let enter (to : Nat) : World :=
    ask to dataInviteRequest (some 3) (passwordField "old") (meet gid 3 to w)
  -- It requests the settings, but only acknowledges packets after the password change. The settings
  -- have to wait until then.
  let lurk (to : Nat) : List Nat × Bool × Bool :=
    let w := (List.range' 4 70).foldl (init := { enter to with tapped := some 3 }) fun w number =>
      ask to dataPeerInfoRequest (some number) .empty w
    let flags := (Codec.u16 (β := ByteArray)).encode syncState
    let w := protect gid (ask to dataSyncRequest (some 74) (flags ++ passwordField "old") w)
    let w := (List.range 80).foldl (init := w) fun w number =>
      ask to unreliableAck none ((ackCodec (β := ByteArray)).encode (0, number.toUInt64)) w
    (sees gid w to, heard w "old", heard w "new")
  let info := passwordField "old" ++ Wire.encode (β := ByteArray) (PeerInfo.mk (text "3") .online)
  let introduce (privacy : Privacy) : List Nat :=
    let w := ((enter 1).call_ 0 (.setPrivacy gid privacy)).run 5000
    sees gid (ask 1 dataPeerInfoResponse (some 4) info w) 1
  -- Node 1 restarts while the founder is offline. A contact finds it and rejects it with two keys.
  let (two, id) := party 2 (size := 4)
  let salt : Fixed ByteArray 32 := Fixed.zero 32
  let question := Wire.encode (ContactPacket.probe salt (probeDigest id salt))
  let fooled := ((two.setOnline 0 false).run 90_000).restart 1
  let fooled := [2, 3].foldl (init := fooled) fun w i =>
    let w := (w.call_ i (.join id (text "x") .empty)).setOnline i false
    let w := meet id i 1 (w.pump #[.fromContact 1 2 question])
    (speak id i 1 unreliableReject none ⟨#[1]⟩ w).run 15_000
  -- The group has room for two. Nodes 2 and 3 were kicked, but repeat their handshake every five
  -- seconds. Node 1 is away for two minutes.
  let (full, fullId) := party 4
  let full := (kick fullId 0 3 (kick fullId 0 2 full)).call_ 0 (.setPeerLimit fullId 2)
  let full := (List.range 36).foldl (init := full) fun w k =>
    (knock fullId 3 0 (knock fullId 2 0 (w.setOnline 1 (k ≥ 24)))).run 5000
  [ equal "somebody whom nobody sees doesn't get the new password from the founder"
      (lurk 0) ([1, 2], true, false)
  , equal "also not from a member" (lurk 1) ([0, 2], true, false)
  , equal "it can't introduce itself once the group is closed"
      (introduce .open_, introduce .closed) ([0, 2, 3], [0, 2])
  , equal "strangers can't throw us out"
      ((fooled.chat? 1 id).map (·.state)) (some .connecting)
  , equal "kicked nodes can't take the place of a member" (sees fullId full 0) [1] ]

/-- Check that members with the right password stay and find each other. -/
private def stayChecks : List Check :=
  let (w, gid) := party 5
  let slow (seed k : Nat) : Duration := .millis (10 + (k + 31 * seed) * 7919 % 190)
  let everybody (w : World) : List Nat := (List.range 5).map fun i => (sees gid w i).length
  -- Node 4 is away for a short time. The others can reject it before the founder tells it the new
  -- password.
  let short := protect gid ({ w with unplugged := [4] }.run 100_000)
  let comesBack (seed : Nat) : Bool :=
    everybody ({ short with unplugged := [], latency := some (slow seed) }.run 20_000)
      == [4, 4, 4, 4, 4]
  -- The founder can't reach node 4 for another 30 seconds.
  let slowly := { short with unplugged := [], passes := cut 0 4 }.run 30_000
  let slowly := { slowly with passes := fun _ _ _ => true }.run 90_000
  -- Node 2 crashes before it can save the new password. The founder is offline.
  let crashed := (restore w 2 ((protect gid w).run 30_000)).setOnline 0 false
  -- Nodes 2 and 3 come back while the founder is offline. Only node 1 has the new password.
  let old := protect gid (((w.setOnline 2 false).setOnline 3 false).setOnline 4 false)
  let old := (((old.run 70_000).setOnline 0 false).run 70_000).clearEvents
  let outvoted := wait 5 ((old.setOnline 2 true).setOnline 3 true)
  -- Enter the new password on node 2. Node 3 rejects it.
  let entered := { (old.setOnline 2 true).setOnline 3 true with passes := deaf 3 }.run 30_000
  let entered := (rejoin gid 2 "new" entered.clearEvents).run 30_000
  -- Enter it while nobody else is there. Then restart node 2.
  let early := (rejoin gid 2 "new" (((old.setOnline 1 false).setOnline 2 true).run 5000)).run 5000
  let early := (((early.restart 2).run 30_000).setOnline 1 true).run 60_000
  -- Nodes 1 and 2 get the new password while the other one is away. After that, only node 1 hears
  -- of another change.
  let (three, id) := party 3
  let turn (i : Nat) (w : World) : World :=
    ((w.setOnline (3 - i) false).setOnline i true).run 70_000
  let met := (turn 1 (turn 2 (protect id (turn 1 three)))).call_ 0 (.setVoice id .moderators)
  let met := ((met.run 5000).setOnline 0 false).run 70_000
  let met := wait 2 ((met.setOnline 2 true).restart 1)
  let start := { w.restart 0 with latency := some (slow 1) }.run 50
  let (start, soon) := start.call 0 (.setPassword gid (text "new"))
  let (start, later) := (start.run 70_000).call 0 (.setPassword gid (text "new"))
  -- The founder is cut off. It can't tell lost members the new password after that, because the
  -- moderator can have kicked them.
  let alone := { setRole gid 1 .moderator w with unplugged := [0] }.run 80_000
  let (alone, refused) := alone.call 0 (.setPassword gid (text "new"))
  let alone := wait 2 { alone with unplugged := [] }
  -- The founder can't tell node 4 about another change. The next pings show that.
  let unseen := wait 1 { w with passes := cut 0 4 }
  let loses (second : Nat) : Bool :=
    let w := (unseen.run (second * 1000)).clearEvents
    let w := (w.call_ 0 (.setVoice gid .moderators)).run 20_000
    [1, 2, 3].any fun i => has (w.events i) (· matches .peerExited ..)
  [ equal "nobody throws out a member before the founder tells it the new password"
      ((List.range 3).filter (!comesBack ·)) []
  , equal "also if it takes a while to find the founder" (everybody slowly) [4, 4, 4, 4, 4]
  , equal "a member that lost the new password gets it from the others"
      (sees gid (crashed.run 60_000) 2) [1, 3, 4]
  , holds "two members with an old password can't throw us out" (!isRejected outvoted 1)
  , equal "the right password works even if another member rejects it"
      (sees gid entered 2, isRejected entered 2) ([1], false)
  , equal "it also works after a restart" (sees gid early 2) [1]
  , equal "members with the same password find each other" (sees id met 1, sees id met 2) ([2], [1])
  , equal "the founder can't change the password before the others are back"
      (soon.bind err?, later.bind err?) (some .notConnected, none)
  , equal "nobody leaves after that" (everybody (start.run 30_000)) [4, 4, 4, 4, 4]
  , equal "the founder can't change it while it is cut off" (refused.bind err?, everybody alone)
      (some .notConnected, [4, 4, 4, 4, 4])
  , equal "nobody leaves if the founder enters a wrong password"
      (everybody ((rejoin gid 0 "typo" w).run 30_000)) [4, 4, 4, 4, 4]
  , equal "nobody leaves if the founder changes another setting"
      ([0, 3, 6, 9].filter loses) [] ]

/-- Check that kicked members hear of it and stay out. -/
private def kickChecks : List Check :=
  let (w, gid) := party 4
  -- Kick an observer that has just lost its network.
  let observer := setRole gid 3 .observer (setRole gid 1 .moderator w)
  let observer := kick gid 1 3 ({ observer with unplugged := [3] }.run 2000)
  let observer := wait 2 { observer.run 85_000 with unplugged := [] }
  -- Node 2 is away and misses many kicks. The last one is for node 3.
  let many := { w with unplugged := [2, 3] }.run 1000
  let (many, _) := runOnChat many 0 gid do
    for k in [0:63] do
      let key := ((FakeCrypto.entropyOfNat (60_000 + k)).secretKey (role := .member)).1.publicKey
      modify (·.setKicked key many.now)
  let many := { (kick gid 0 3 many).run 100_000 with unplugged := [3] }.run 20_000
  let remembers := (many.chat? 2 gid).any (·.isRemembered (w.selfKey 3 gid))
  -- Everybody can come back to an open group after a kick. The founder closes it while the
  -- moderator is away.
  let (public_, id) := party 4 "" .open_
  let public_ := (kick id 1 3 (setRole id 1 .moderator public_)).setOnline 1 false
  let public_ := (rejoin id 3 "" (public_.run 70_000)).run 30_000
  let public_ := (wait 2 (public_.call_ 0 (.setPrivacy id .closed))).setOnline 1 true
  -- Node 3 can't reach the founder and pretends to have the newest settings.
  let liar := (wait 3 { w with passes := cut 0 3 }).call_ 0 (.setPassword gid (text "new"))
  let version := ((liar.chat? 0 gid).map (·.effectiveStateVersion)).getD 0
  let (liar, _) := runOnChat liar 3 gid (modify fun c =>
    { c with shared := c.shared.map fun ss => { ss with state := { ss.state with version } } })
  [ equal "an observer hears of its kick"
      (has (observer.events 3) (· matches .moderation _ _ _ .kick), sees gid observer 0)
      (true, [1, 2])
  , equal "a member hears of the last kick after many others" (sees gid many 2, remembers)
      ([0, 1], false)
  , equal "a kick doesn't count any more if the group was open"
      (sees id (public_.run 30_000) 1) [0, 2, 3]
  , equal "a member can't pretend to know the new password" (sees gid (wait 2 liar) 1) [0, 2] ]

def main : IO UInt32 :=
  run (secretChecks ++ newcomerChecks ++ intruderChecks ++ stayChecks ++ kickChecks)
