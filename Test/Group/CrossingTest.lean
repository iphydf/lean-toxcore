import Test.Check
import Test.Group.World

/-!
Test simultaneous changes and passwords in groups.

Newcomers join together or cross a change by the founder, a moderator is demoted, and
members lose the network while the password changes. All of them must agree in the end.
Strangers and rejected contacts must never get the password.
-/

open scoped Test.FakeCrypto
open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Tox.Group Test Test.GroupWorld

/-- Check that all members of a closed group accept a newcomer. The inviter has to
introduce new peers. -/
private def newcomerChecks : List Check :=
  let everyone (w : World) (gid : GId) (inside : List Nat) : List (Nat × Nat) :=
    inside.map fun i => (i, w.countOf i gid)
  -- Member 1 invites node 4 and leaves after one second.
  let (w, gid) := (World.new 5 (relays := true)).createGroup 0 .closed "Group" "0"
  let w := (List.range 3).foldl (init := w) fun w i =>
    (w.inviteAndAccept gid 0 (i + 1) s!"{i + 1}").run 60000
  let met := (w.inviteAndAccept gid 1 4 "4").run 1000
  let left := ((met.call_ 1 (.leave gid (text "bye"))).run 60000).clearEvents
  let said := (left.call_ 4 (.sendMessage gid false (text "hi all"))).run 1000
  -- Node 1 loses the connection right after accepting an invite.
  let (a, agid) := (World.new 2).createGroup 0 .closed "Late" "0"
  let late := (((a.inviteAndAccept agid 0 1 "1").setOnline 1 false).run 120_000).setOnline 1 true
  let late := late.run 60_000
  [ equal "a newcomer to a closed group meets everybody within a second"
      (everyone met gid [0, 1, 2, 3, 4]) [(0, 5), (1, 5), (2, 5), (3, 5), (4, 5)]
  , equal "a newcomer stays when the inviter leaves"
      (everyone left gid [0, 2, 3, 4]) [(0, 4), (2, 4), (3, 4), (4, 4)]
  , equal "and everybody hears it"
      ([0, 2, 3].map fun i => has (said.events i) (isMessage (text "hi all"))) [true, true, true]
  , equal "an accepted invite works after two minutes offline"
      (everyone late agid [0, 1]) [(0, 2), (1, 2)]
  , holds "newcomer invariants hold" (said.healthy && late.healthy) ]

/-- Let several contacts join at the same moment. Pings would introduce them to each other
much later. -/
private def togetherChecks : List Check :=
  let slow (k : Nat) : Duration := .millis (20 + k * 7919 % 60)
  -- Count the members of all nodes after two seconds.
  let join (privacy : Privacy) (members joining : Nat) : List Nat := Id.run do
    let count := members + joining
    let (w, gid) := (World.new count).createGroup 0 privacy "Group" "0"
    let mut w := { w with latency := some slow }
    for i in [1:members] do
      w := (w.inviteAndAccept gid 0 i s!"{i}").run 30_000
    for i in [members:count] do
      w := w.call_ (i % members) (.invite gid (identity i))
    w := w.run 100
    for i in [members:count] do
      if let some (sender, invite, _) := w.nodes[i]?.bind (·.invites.back?) then
        w := w.call_ i (.accept sender invite (text s!"{i}") .empty)
    w := w.run 2000
    return (List.range count).map (w.countOf · gid)
  [ equal "two newcomers to a closed group see each other at once" (join .closed 1 2) [3, 3, 3]
  , equal "15 newcomers to a closed group see each other at once" (join .closed 1 15)
      (List.replicate 16 16)
  , equal "newcomers of different members see each other at once" (join .closed 3 3) [6, 6, 6, 6, 6, 6]
  , equal "two newcomers to an open group see each other at once" (join .open_ 1 2) [3, 3, 3]
  , equal "newcomers of different members in an open group see each other at once"
      (join .open_ 3 3) [6, 6, 6, 6, 6, 6] ]

private def crossingChecks : List Check :=
  let (alone, gid) := (World.new 3).createGroup 0 .closed "Group" "0"
  let meet (w : World) : World := (w.inviteAndAccept gid 0 1 "1").run 1000
  let rename (i : Nat) (w : World) : World :=
    (w.call_ i (.setNick gid (text "new"))).call_ i (.setStatus gid .away)
  let sees (i j : Nat) (w : World) : Bool :=
    ((w.chat? i gid).bind (·.peer? (w.selfKey j gid))).any fun p =>
      p.confirmed && p.nick == text "new" && p.status == .away
  let (w, gid3) := mkThree
  let key := w.selfKey 1 gid3
  let role (r : Role) (w : World) : World := w.call_ 0 (.setRole gid3 key r)
  let lock (locked : Bool) (w : World) : World := w.call_ 0 (.setTopicLock gid3 locked)
  let topic (i : Nat) (t : String) (w : World) : World := w.call_ i (.setTopic gid3 (text t))
  let topics (w : World) : List ByteArray :=
    [0, 1, 2].map fun i => ((w.chat? i gid3).map (·.topicBytes)).getD .empty
  -- The next topic must work as well. Normal members can only set it without the lock.
  let sameTopic (w : World) : Bool :=
    let setter := if (w.chat? 0 gid3).any (·.topicLocked) then 0 else 2
    (topics w).eraseDups.length == 1
      && topics ((topic setter "last" w).run 1000) == List.replicate 3 (text "last")
  let withModerator := (role .moderator w).run 1000
  let carol := w.selfKey 2 gid3
  let observe (i : Nat) (r : Role) (w : World) : World := w.call_ i (.setRole gid3 carol r)
  let roles (w : World) : List (List (Option Role)) :=
    [0, 1, 2].map fun i => [0, 1, 2].map fun j =>
      if i == j then (w.chat? i gid3).map (·.role) else w.roleOf i j gid3
  let sameRoles (w : World) : Bool :=
    let next := if (w.chat? 2 gid3).any (·.role == .observer) then Role.user else .observer
    let later := (observe 0 next w).run 1000
    (roles w).eraseDups.length == 1 && roles later == List.replicate 3 [some .founder, some .user, some next]
  let withObserver := (observe 0 .observer withModerator).run 1000
  -- Make sure that newcomers get the new password or a rejection.
  let protect (w : World) : World := w.call_ 0 (.setPassword gid (text "secret"))
  let sharesPassword (i j : Nat) (w : World) : Bool :=
    let told := has (w.events j) (· matches .rejected _ .password)
    let met := (w.countOf i gid, w.countOf j gid) == (2, 2)
      && [i, j].all fun k => (w.chat? k gid).any (·.sharedPassword == text "secret")
    told || met || (w.chat? j gid).any (·.state == .connecting)
  let withPassword (w : World) : World := w.call_ 0 (.setPassword gid (text "old"))
  let meetWithPassword (w : World) : World := (w.inviteAndAccept gid 0 1 "1" "old").run 1000
  let withInviter := (alone.inviteAndAccept gid 0 1 "1").run 20_000
  let meetInviter (w : World) : World := (w.inviteAndAccept gid 1 2 "2").run 1000
  let protectAlone (w : World) : World := ((protect w).run 300).call_ 1 (.leave gid (text "bye"))
  -- The inviter can leave before it introduces the newcomer. Then nobody knows that one.
  let introduced (w : World) : Bool := (w.chat? 0 gid).any fun c =>
    c.isSaved (w.selfKey 2 gid) || c.introduced.any (·.1.key == w.selfKey 2 gid)
  let locked := (topic 0 "cats" withModerator).run 1000
  let unlocked := (lock false locked).run 1000
  [ equal "a newcomer's new name reaches the inviter" (crossed alone meet (rename 1) (sees 0 1)) []
  , equal "the inviter's new name reaches a newcomer" (crossed alone meet (rename 0) (sees 1 0)) []
  , equal "a topic crosses the end of the lock"
      (crossed locked (topic 1 "dogs") (lock false) sameTopic) []
  , equal "the end of the lock crosses a topic"
      (crossed locked (lock false) (topic 1 "dogs") sameTopic) []
  , equal "a topic crosses the lock" (crossed unlocked (topic 2 "dogs") (lock true) sameTopic) []
  , equal "the lock crosses a topic" (crossed unlocked (lock true) (topic 2 "dogs") sameTopic) []
  , equal "a topic crosses the setter's demotion"
      (crossed locked (topic 1 "dogs") (role .user) sameTopic) []
  , equal "a demotion crosses a topic" (crossed locked (role .user) (topic 1 "dogs") sameTopic) []
  , equal "a new observer crosses the moderator's demotion"
      (crossed withModerator (observe 1 .observer) (role .user) sameRoles) []
  , equal "the moderator's demotion crosses a new observer"
      (crossed withModerator (role .user) (observe 1 .observer) sameRoles) []
  , equal "a freed observer crosses the moderator's demotion"
      (crossed withObserver (observe 1 .user) (role .user) sameRoles) []
  , equal "the moderator's demotion crosses a freed observer"
      (crossed withObserver (role .user) (observe 1 .user) sameRoles) []
  , equal "a newcomer gets a new password" (crossed alone meet protect (sharesPassword 0 1)) []
  , equal "a newcomer with the old password gets a new one"
      (crossed (withPassword alone) meetWithPassword protect (sharesPassword 0 1)) []
  , equal "a newcomer gets a new password without the inviter"
      (crossed withInviter meetInviter protectAlone fun w => sharesPassword 0 2 w || !introduced w) [] ]

/-- Check that a stranger can't get the group password with a handshake. -/
private def strangerChecks : List Check := Id.run do
  let (w, gid) := (World.new 2).createGroup 0 .open_ "Open" "alice"
  let some old := (w.chat? 0 gid).bind (·.shared) | return [holds "old settings" false]
  let w := w.call_ 0 (.setPassword gid (text "secret"))
  let (sig, e) := (FakeCrypto.entropyOfNat 15001).signSecretKey (role := .member)
  let box := sig.boxKey (β := ByteArray)
  let (session, _) := e.secretKey (role := .session)
  let hs : Handshake ByteArray :=
    { response := false, session := session.publicKey, sig := sig.publicKey
      request := requestInvite, join := joinPublic, relay := none }
  let k0 := w.selfKey 0 gid
  let some packet := sealHandshakeRaw box k0 hs 15002 | return [holds "stranger packet" false]
  let (w, work) := injectUdpWork w 0 (addrOf 1) packet
  let shared? := work.findSome? fun item => do
    let .datagram _ _ bytes := item | none
    let .handshake _ _ nonce cipher ← (Wire.codec (α := Packet ByteArray)).decode bytes | none
    let h ← Wire.decode (α := Handshake ByteArray) (← (← box.shared k0).openRaw nonce cipher)
    session.shared h.session
  let some shared := shared? | return [holds "stranger gets a handshake response" false]
  let send (w : World) (number : UInt64) (type : UInt8) (body : ByteArray) :
      World × List (Plain ByteArray) :=
    let (w, work) := injectUdpWork w 0 (addrOf 1)
      (sealData shared box.publicKey type (some number) body (15002 + number.toNat))
    (w, work.toList.filterMap (decodePlain? shared))
  let (w, afterAck) := send w 2 dataHandshakeAck .empty
  let (w, afterInfo) := send w 3 dataPeerInfoRequest .empty
  let (w, afterResponse) := send w 4 dataInviteResponse .empty
  let (w, afterSettings) := send w 5 dataSharedState (SignedShared.codec.encode old)
  let answers := afterAck ++ afterInfo ++ afterResponse ++ afterSettings
  let withPassword (password : String) : ByteArray :=
    (paddedRaw (β := ByteArray) maxPassword).encode (text password)
  let (rejected, afterWrong) := send w 6 dataInviteRequest (withPassword "wrong")
  let (_, afterPassword) := send w 6 dataInviteRequest (withPassword "secret")
  let isLeak (p : Plain ByteArray) : Bool := contains p.data (text "secret")
  return [
      holds "member answers the handshake" (!answers.isEmpty)
    , equal "stranger doesn't get the password" ((answers.filter isLeak).map (·.type)) []
    , equal "stranger with a wrong password gets a rejection"
        (afterWrong.map (·.type), rejected.countOf 0 gid, (rejected.chat? 0 gid).any (·.peers.contains box.publicKey))
        ([unreliableProof, unreliableReject, unreliableAck], 1, false)
    , equal "peer with the password gets an invite and our password"
        ( afterPassword.any (·.type == dataInviteResponse)
        , afterPassword.any fun p => p.type == dataInviteRequest && isLeak p ) (true, true) ]

/-- Change the password while a member is offline. The group looks for lost members for 15
minutes. After that, a member needs the new password. -/
private def passwordChangeChecks : List Check :=
  let (w, gid) := mkThree
  let openly (w : World) : World := (w.call_ 0 (.setPrivacy gid .open_)).run 2000
  let change (old new : String) (minutes : Nat) (rejoin : Option String := none)
      (w : World := w) : List Nat × Option ByteArray × Bool :=
    let w := (w.call_ 0 (.setPassword gid (text old))).run 2000
    let away := (w.setOnline 2 false).run (minutes * 30_000)
    let changed := (away.call_ 0 (.setPassword gid (text new))).run (minutes * 30_000)
    let back := (changed.setOnline 2 true).run 60_000
    let back := match rejoin with
      | some password => (back.call_ 2 (.rejoin gid (text "carol") (text password))).run 30_000
      | none => back
    ([0, 1, 2].map fun i => back.countOf i gid, (back.chat? 2 gid).map (·.sharedPassword),
      has (back.events 2) (· matches .rejected _ .password))
  -- Invite somebody without the password. After the rejection, we must not send anything to
  -- the contact, because that can contain the password.
  let invited (privacy : Privacy) (password : String) : List Nat × Bool × Bool × Nat :=
    let (w, gid) := (World.new 2).createGroup 0 privacy "Group" "0"
    let w := w.call_ 0 (.setPassword gid (text "secret"))
    let rejected := (w.inviteAndAccept gid 0 1 "1" password).run 5000
    let w := rejected.run 60_000
    let datagrams := w.datagrams - rejected.datagrams
    let w := (w.call_ 1 (.rejoin gid (text "1") (text password))).run 60_000
    ([0, 1].map fun i => w.countOf i gid, has (w.events 1) (· matches .rejected _ .password),
      (w.chat? 1 gid).any (·.sharedPassword == text "secret"), datagrams)
  -- Lose packets at first. The inviter contacts us then. After a restart, it may ignore us.
  let losses (privacy : Privacy) (restart : Bool) : List Nat :=
    let (w, gid) := (World.new 2).createGroup 0 privacy "Group" "0"
    let join (w : World) : World := (w.inviteAndAccept gid 0 1 "1" "wrong").run 1000
    let next (w : World) : World := if restart then w.restart 0 else w
    crossed (w.call_ 0 (.setPassword gid (text "secret"))) join next (wait := 60_000) fun w =>
      w.countOf 1 gid == 1 && (restart || has (w.events 1) (· matches .rejected _ .password))
  [ equal "a closed group rejects a contact with a wrong password"
      (invited .closed "wrong") ([1, 1], true, false, 0)
  , equal "also if packets get lost" (losses .closed false ++ losses .open_ false) []
  , equal "also if the inviter restarts" (losses .closed true ++ losses .open_ true) []
  , equal "a closed group rejects a contact without a password"
      (invited .closed "") ([1, 1], true, false, 0)
  , equal "an open group rejects a contact with a wrong password"
      (invited .open_ "wrong") ([1, 1], true, false, 0)
  , equal "a lost member gets the first password"
      (change "" "two" 2) ([3, 3, 3], some (text "two"), false)
  , equal "a lost member gets a new password"
      (change "one" "two" 2) ([3, 3, 3], some (text "two"), false)
  , equal "a lost member comes back after we removed the password"
      (change "one" "" 2) ([3, 3, 3], some .empty, false)
  , equal "a member can enter the new password itself"
      (change "one" "two" 2 (some "two")) ([3, 3, 3], some (text "two"), false)
  , equal "a mistyped password doesn't matter if the founder didn't change it"
      (change "one" "one" 2 (some "typo")) ([3, 3, 3], some (text "one"), false)
  , equal "a member hears that it needs the new password after 20 minutes"
      (change "one" "two" 20) ([2, 2, 1], some (text "one"), true)
  , equal "also in an open group"
      (change "one" "two" 20 (w := openly w)) ([2, 2, 1], some (text "one"), true)
  , equal "and comes back with it"
      (change "one" "two" 20 (some "two")) ([3, 3, 3], some (text "two"), true) ]

/-- Kick a member and change the password while another member is away. Nobody may tell the
new password to the kicked one. -/
private def kickChecks : List Check :=
  let (w, gid) := mkThree
  let w := ((w.call_ 0 (.setPassword gid (text "old"))).run 2000).setOnline 2 false
  let w := w.run 120_000
  let w := (w.call_ 0 (.kick gid (w.selfKey 1 gid))).run 1000
  let w := ((w.call_ 0 (.setPassword gid (text "new"))).run 1000).setOnline 2 true
  let rejoin (w : World) : World := w.call_ 1 (.rejoin gid .empty .empty)
  let late := (rejoin (w.run 10_000)).run 200_000
  -- They meet before node 2 hears of the new password.
  let met := (rejoin { w with unplugged := [0] }).run 20_000
  let early := { met with unplugged := [] }.run 200_000
  -- Node 1 is a moderator and kicks node 2 while the founder is away.
  let (alone, id) := mkThree
  let alone := (alone.call_ 0 (.setPassword id (text "old"))).run 1000
  let alone := (alone.call_ 0 (.setRole id (alone.selfKey 1 id) .moderator)).run 1000
  let alone := (alone.setOnline 0 false).run 120_000
  let alone := (alone.call_ 1 (.kick id (alone.selfKey 2 id))).run 1000
  let alone := (alone.setOnline 0 true).run 10_000
  let alone := (alone.call_ 0 (.setPassword id (text "new"))).run 1000
  let returned := (alone.call_ 2 (.rejoin id .empty .empty)).run 100_000
  -- Other members still contact the kicked one.
  let tells (w : World) (gid : GId) (i kicked : Nat) : Bool :=
    ((List.range 1200).foldl (init := (w, false)) fun (w, found) _ =>
      let w := w.run 1000
      (w, found || (w.chat? i gid).any fun c =>
        (c.peer? (w.selfKey kicked gid)).any c.canSendPassword)).2
  let counts (w : World) (gid : GId) : List Nat := [0, 1, 2].map (w.countOf · gid)
  [ equal "a member that was away doesn't let a kicked one in" (counts late gid) [2, 1, 2]
  , equal "also if they met before" (met.countOf 1 gid, counts early gid) (2, [2, 1, 2])
  , equal "a founder that was away doesn't either" (counts returned id) [2, 2, 1]
  , equal "they don't send the new password to a kicked member"
      (tells (w.run 10_000) gid 2 1, tells alone id 0 2) (false, false) ]

/-- Kick a member while the founder is cut off from everybody. The member must hear of the kick and
stay out. Another member can miss the kick. -/
private def cutOffKickChecks : List Check :=
  let group (n : Nat) : World × GId :=
    let (w, gid) := (World.new n).createGroup 0 .closed "Group" "0"
    ((List.range' 1 (n - 1)).foldl (init := w) fun w i => (w.inviteAndAccept gid 0 i s!"{i}" "").run 5000, gid)
  let last (n : Nat) (cutOff : Nat) (missed : Bool) : List Nat × Bool × Bool :=
    let (w, gid) := group n
    let kicked := n - 1
    let w := { w with unplugged := [0] }.run 1000
    let w := w.call_ 0 (.kick gid (w.selfKey kicked gid))
    let w := if missed then (w.restart 1).setOnline 1 false else w
    let w := (List.range (cutOff / 10)).foldl (init := w) fun w _ => w.run 10_000
    let w := ({ w with unplugged := [] }.setOnline 1 true).run 5000
    let w := (w.call_ 0 (.setPassword gid (text "new"))).run 1000
    let w := (List.range 4).foldl (init := w) fun w _ => w.run 60_000
    ( (List.range n).map (w.countOf · gid)
    , (w.chat? kicked gid).any (·.sharedPassword == text "new")
    , has (w.events kicked) fun e => e matches .rejected .. || e matches .moderation _ _ _ .kick )
  [ equal "a kick reaches a member after a short outage" (last 4 10 false) ([3, 3, 3, 1], false, true)
  , equal "also if another member missed it" (last 4 10 true) ([3, 3, 3, 1], false, true)
  , equal "also if nobody else is in the group" (last 2 10 false) ([1, 1], false, true)
  , equal "a kick counts after a long outage" (last 4 120 false) ([3, 3, 3, 1], false, true)
  , equal "also if a member restarted" (last 4 120 true) ([3, 3, 3, 1], false, true)
  , equal "also with a single other member" (last 3 120 false) ([2, 2, 1], false, true) ]

/-- Members can have an old password after an absence or an outage. They must hear of that. -/
private def outdatedChecks : List Check :=
  let (w, gid) := (World.new 4).createGroup 0 .closed "Group" "0"
  let w := w.call_ 0 (.setPassword gid (text "old"))
  let w := [1, 2, 3].foldl (init := w) fun w i => (w.inviteAndAccept gid 0 i s!"{i}" "old").run 5000
  let wait (minutes : Nat) (w : World) : World :=
    (List.range minutes).foldl (init := w) fun w _ => w.run 60_000
  let counts (w : World) : List Nat := (List.range 4).map (w.countOf · gid)
  let hears (w : World) (i : Nat) : Bool := has (w.events i) (· matches .rejected _ .password)
  -- Nodes 2 and 3 are away for 20 minutes. When they come back, they find each other first.
  let away := (wait 20 ((w.setOnline 2 false).setOnline 3 false)).call_ 0 (.setPassword gid (text "new"))
  let met := { (away.setOnline 2 true).setOnline 3 true with unplugged := [0, 1] }.run 60_000
  let back := wait 21 { met with unplugged := [] }
  -- Node 1 hears of the new password and node 2 doesn't. Like c-toxcore, node 1 doesn't say so.
  let told := ({ w with unplugged := [0, 3] }).call_ 0 (.setPassword gid (text "new"))
  let settings := (told.chat? 0 gid).bind (·.shared)
  let (told, _, _) := runOnChat told 1 gid do
    let now ← Handler.now
    if let some ss := settings then modify (·.setShared ss (some (w.selfKey 0 gid)) now none)
  let told := wait 2 { wait 20 told with unplugged := [] }
  -- Give node 1 the new password while node 2 is gone.
  let (other, _, _) := runOnChat { w with unplugged := [0, 3] } 1 gid do
    let now ← Handler.now
    if let some ss := settings then modify (·.setShared ss (some (w.selfKey 0 gid)) now none)
    discard <| Chat.removePeerQuiet (w.selfKey 2 gid) .timeout
  let other := wait 3 other
  -- Split the network. All members get new addresses.
  let moved := (List.range 4).foldl (init := wait 30 { w with part := (· / 2) }) fun w i =>
    (runOnChat w i gid (modify fun c => { c with
      saved := .truncate (c.saved.items.map ({ · with addr := some (addrOf 99) }))
      timedOut := .empty })).1
  let moved := wait 11 { moved with part := fun _ => 0 }
  -- The founder changes the password while it is away for 20 minutes. It comes back with a new
  -- address. The others have to ask their contacts.
  let returns := wait 20 { w with unplugged := [0] }
  let returns := returns.call_ 0 (.setPassword gid (text "new"))
  let returns := [1, 2, 3].foldl (init := { returns with unplugged := [] }) fun w i =>
    let (w, _, _) := runOnChat w i gid (modify fun c => { c with
      saved := .truncate (c.saved.items.map ({ · with addr := some (addrOf 99) }))
      timedOut := .empty })
    [none, some .udp].foldl (init := w) fun w route =>
      w.hear i (.inr (.inr (.inr (.client (.contactConnection (identity 0) route)))))
  let returns := wait 1 returns
  -- The same with a founder like c-toxcore. It contacts the others, but doesn't tell the version
  -- of its settings.
  let quiet := (wait 20 { w with unplugged := [0] }).call_ 0 (.setPassword gid (text "new"))
  let (quiet, _, _) := runOnChat quiet 0 gid (modify fun c => { c with
    saved := .empty
    introduced := .truncate (#[1, 2, 3].map fun i => ({ key := w.selfKey i gid }, none)) })
  let quiet := wait 2 { quiet with unplugged := [] }
  -- The founder signs settings that nobody accepts. c-toxcore allows a peer limit of 0.
  let (odd, _, _) := runOnChat w 0 gid do
    let c ← get
    if let (some cur, some key) := (c.shared, c.chatSign) then
      let state := { cur.state with version := cur.state.version + 1, maxPeers := 0 }
      let raw := Wire.encode state
      if let some signature ← Handler.keySign key raw then
        set { c with shared := some ⟨state, signature, raw⟩ }
  let odd := wait 5 odd.clearEvents
  -- Nodes 0 and 3 are cut off for 20 minutes. Meanwhile, node 1 invites node 2 and leaves. Nodes
  -- 0 and 3 don't know node 2, which asks them as contacts.
  let comes (password : String) : Nat × Bool × Bool :=
    let (w, gid) := (World.new 4).createGroup 0 .closed "Group" "0"
    let w := w.call_ 0 (.setPassword gid (text "old"))
    let w := [1, 3].foldl (init := w) fun w i => (w.inviteAndAccept gid 0 i s!"{i}" "old").run 5000
    let w := wait 20 { w with part := fun i => if i == 1 || i == 2 then 1 else 0 }
    let w := (w.inviteAndAccept gid 1 2 "2" "old").run 5000
    let w := (w.setOnline 1 false).call_ 0 (.setPassword gid (text password))
    let w := wait 2 <| [none, some .udp].foldl (init := { w with part := fun _ => 0 }) fun w route =>
      w.hear 2 (.inr (.inr (.inr (.client (.contactConnection (identity 0) route)))))
    ( w.countOf 0 gid, has (w.events 2) (· matches .rejected _ .password)
    , (w.chat? 2 gid).any (·.sharedPassword == text "new") )
  -- Accept an invite, leave, and accept it again.
  let twice : List Nat :=
    let (w, gid) := (World.new 2).createGroup 0 .closed "Group" "0"
    let w := w.call_ 0 (.invite gid (identity 1))
    let accept (w : World) : World :=
      match w.nodes[1]?.bind (·.invites.back?) with
      | some (sender, invite, _) => (w.call_ 1 (.accept sender invite (text "1") .empty)).run 60_000
      | none => w
    let first := accept w
    [first, accept ((first.call_ 1 (.leave gid .empty)).run 30_000)].map (·.countOf 0 gid)
  -- Node 2 is offline for 40 seconds.
  let drops := (List.range 12).filter fun second =>
    let w := { (w.run (second * 1000)).clearEvents with unplugged := [2] }.run 40_000
    let w := { w with unplugged := [] }.run 30_000
    (List.range 4).any fun i => has (w.events i) (· matches .peerExited ..)
  [ equal "two members with an old password don't get the new one" (counts back) [2, 2, 1, 1]
  , equal "but they hear that they need it" (hears back 2, hears back 3) (true, true)
  , equal "a member hears it even if others don't tell it" (hears told 2) true
  , equal "a member with another password isn't there" ([1, 2].map (other.countOf · gid)) [1, 1]
  , equal "contacts find each other after an outage, also with new addresses" (counts moved) [4, 4, 4, 4]
  , equal "nobody leaves a founder with settings that we don't accept"
      ([0, 1, 2, 3].any fun i => has (odd.events i) (· matches .peerExited ..)) false
  , equal "they also hear it from a founder that doesn't tell its version"
      ([1, 2, 3].map (hears quiet)) [true, true, true]
  , equal "a founder doesn't answer a member that it doesn't know" (["new", "old"].map comes)
      [(2, false, false), (2, false, false)]
  , equal "a contact can't use an invite twice" twice [2, 1]
  , equal "members ask a contact when it comes online" ([1, 2, 3].map (hears returns)) [true, true, true]
  , equal "nobody leaves because of a short outage" drops [] ]

/-- Join an open group by chat ID. The founder can find us before we find it. -/
private def searchChecks : List Check :=
  let (w, gid) := (World.new 2 (withContacts := false)).createGroup 0 .open_ "Open" "0"
  let w := w.call_ 0 (.setPassword gid (text "secret"))
  let finds (i j : Nat) (w : World) : World :=
    let announce : GroupAnnounce ByteArray := { key := w.selfKey j gid, addr := some (addrOf j) }
    (w.hear i (.inr (.inr (.inl (.groupAnnounces gid (BoundedArray.truncate #[announce])))))).run 1000
  let join (password : String) : List Nat × Bool :=
    let w := finds 1 0 (finds 0 1 (w.call_ 1 (.join gid (text "1") (text password))))
    ([0, 1].map (w.countOf · gid), has (w.events 1) (· matches .rejected _ .password))
  [ equal "we hear that our password is wrong, also if the founder finds us first"
      (join "wrong") ([1, 1], true)
  , equal "and get in with the right password" (join "secret") ([2, 2], false) ]

/-- Check that only moderators can send an empty sanctions list. The signature of an
empty list doesn't cover the version, so anyone can send an old one again. -/
private def emptySanctionsChecks : List Check := Id.run do
  let (w, gid) := mkThree
  let some old := (w.chat? 1 gid).bind (·.moderation.credentials)
    | return [holds "founder signs the first sanctions list" false]
  let carol := w.selfKey 2 gid
  let w := (w.call_ 0 (.setRole gid carol .observer)).run 1000
  let replay := SanctionList.packetCodec.encode ⟨.empty, { old with version := old.version + 100 }⟩
  let send (w : World) : World :=
    let (w, _, work) := runOnChat w 1 gid (Chat.sendReliable (w.selfKey 0 gid) dataSanctions replay)
    (w.pump work).run 1000
  let isObserver (w : World) : Bool := (w.chat? 0 gid).any (·.moderation.isObserver carol)
  -- Bob invites Dave. He answers him with an empty list that has a huge version.
  let pardoned := (w.call_ 0 (.setRole gid carol .user)).run 1000
  let huge : Credentials ByteArray := { old with version := 0xfffffffe }
  let (cheating, _, _) := runOnChat pardoned 1 gid <| modify fun c =>
    { c with moderation := { c.moderation with sanctions := .empty, credentials := some huge } }
  let joined := (cheating.inviteAndAccept gid 1 3 "dave").run 15_000
  let muted := (joined.call_ 0 (.setRole gid carol .observer)).run 30_000
  let moderator := (w.call_ 0 (.setRole gid (w.selfKey 1 gid) .moderator)).run 1000
  return [
      equal "a user can't free observers with an old empty list" (isObserver w, isObserver (send w)) (true, true)
    , equal "a user can't keep a newcomer from hearing about observers"
        ([0, 3].map fun i => (muted.chat? i gid).any (·.moderation.isObserver carol)) [true, true]
    , equal "a moderator can" (isObserver moderator, isObserver (send moderator)) (true, false) ]

/-- Answer the handshake of a member that kicked us. The member must not introduce itself. -/
private def nosyKickedChecks : List Check := Id.run do
  let (w, gid) := (World.new 2).createGroup 0 .closed "Closed" "alice"
  let (sig, e) := (FakeCrypto.entropyOfNat 15101).signSecretKey (role := .member)
  let box := sig.boxKey (β := ByteArray)
  -- We only get an answer once a minute.
  let (w, _, _) := runOnChat w 0 gid (modify (·.setKicked box.publicKey ⟨0⟩))
  let (session, _) := e.secretKey (role := .session)
  let k0 := w.selfKey 0 gid
  let handshake (response : Bool) (seed : Nat) : ByteArray :=
    (sealHandshakeRaw box k0
      { response, session := session.publicKey, sig := sig.publicKey
        request := requestPeerInfo, join := joinPrivate, relay := none } seed).getD .empty
  let (w, work) := injectUdpWork w 0 (addrOf 1) (handshake false 15102)
  let shared? := work.findSome? fun item => do
    let .datagram _ _ bytes := item | none
    let .handshake _ _ nonce cipher ← (Wire.codec (α := Packet ByteArray)).decode bytes | none
    let h ← Wire.decode (α := Handshake ByteArray) (← (← box.shared k0).openRaw nonce cipher)
    session.shared h.session
  let some shared := shared? | return [holds "kicked member gets a handshake response" false]
  let (_, work) := injectUdpWork w 0 (addrOf 1) (handshake true 15103)
  let answers := (work.toList.filterMap (decodePlain? shared)).map (·.type)
  return [equal "a kicked member that answers our handshake learns nothing" answers
    [dataHandshakeAck]]

/-- Check that a moderator can't kick another one that is about to come back. -/
private def kickedModeratorChecks : List Check := Id.run do
  let (w, gid) := mkThree
  let w := (w.inviteAndAccept gid 0 3 "dave").run 5000
  let promote (w : World) (i : Nat) : World :=
    (w.call_ 0 (.setRole gid (w.selfKey i gid) .moderator)).run 1000
  let w := promote (promote w 1) 2
  let bob := w.selfKey 1 gid
  let kick (w : World) : World :=
    let (w, _, work) := runOnChat w 2 gid (Chat.sendKick (w.selfKey 3 gid) bob)
    (w.pump work).run 50
  let isHere (w : World) : Bool := (w.chat? 3 gid).any (·.peers.contains bob)
  -- We only know the role of confirmed members.
  let (back, _, _) := runOnChat w 3 gid <|
    modify (·.modifyPeer bob ({ · with confirmed := false, role := .user }))
  return [equal "a moderator can't kick another one"
    ([w, back].map fun w => (isHere w, isHere (kick w))) [(true, true), (true, true)]]

/-- An inviter on c-toxcore contacts us at once, maybe before it answers us. We lose the connection
before we are in the group. The inviter doesn't try again, because it isn't alone. -/
private def earlyInviterChecks : List Check := Id.run do
  let (w, gid) := (World.new 2).createGroup 0 .closed "Group" "0"
  let mut w := { w with latency := some fun _ => .millis 10, probes := false }.inviteAndAccept gid 0 1 "1"
  let mut contacted := false
  for _ in [0:200] do
    w := w.run 5
    let key := w.selfKey 1 gid
    if !contacted && ((w.chat? 0 gid).bind (·.peer? key)).isSome then
      contacted := true
      w := (runOnChat w 0 gid do
        modify (·.modifyPeer key ({ · with nextHandshake := w.now }))).1
    if ((w.chat? 1 gid).bind (·.peer? (w.selfKey 0 gid))).any (·.handshaked) then break
  let isJoining := (w.chat? 1 gid).any (!·.hasShared)
  -- The answer of the inviter is still on its way. Only datagrams get lost.
  let cut := { w with lost := fun _ => true }.run 14_000
  let (cut, _) := runOnChat cut 0 gid (modify ({ · with saved := .empty }))
  let back := { cut with lost := fun _ => false }.run 60_000
  return [ equal "we try our inviter again if it contacted us first"
    (isJoining, [0, 1].map (back.countOf · gid)) (true, [2, 2]) ]

/-- Without a topic lock, the founder changes the topic and then goes back to the last one. -/
private def topicReturnChecks : List Check :=
  let (w, gid) := mkThree
  let set (topic : String) (ms : Nat) (w : World) : World :=
    (w.call_ 0 (.setTopic gid (text topic))).run ms
  let topics (first second : String) : List ByteArray :=
    let w := (w.call_ 0 (.setTopicLock gid false)).run 1000
    let w := set first 150_000 (set first 1000 (set second 5000 (set first 120_000 w)))
    [0, 1, 2].map fun i => ((w.chat? i gid).map (·.topicBytes)).getD .empty
  -- Node 1 missed the topic of node 2, so it still sends its own. The founder signs the topic of node
  -- 2 again when that node becomes an observer.
  let unlocked := (w.call_ 0 (.setTopicLock gid false)).run 1000
  let old := (unlocked.call_ 1 (.setTopic gid (text "cats"))).run 1000
  let new := (old.call_ 2 (.setTopic gid (text "dogs"))).run 1000
  let again := (new.call_ 0 (.setRole gid (w.selfKey 2 gid) .observer)).run 1000
  let signed (w : World) (i : Nat) : Option ByteArray :=
    ((w.chat? i gid).bind (·.topic)).map SignedTopic.codec.encode
  let late (w : World) : List (Option ByteArray) :=
    let (w, _, work) := runOnChat w 1 gid do
      for i in [0, 2] do
        discard <| Chat.sendReliable (w.selfKey i gid) dataTopic ((signed old 1).getD .empty)
    let w := (w.pump work).run 1000
    [0, 1, 2].map fun i => (w.chat? i gid).map (·.topicBytes)
  [ equal "members take the last topic of the founder again" (topics "cats" "dogs")
      (List.replicate 3 (text "cats"))
  , equal "also if both topics have the same checksum" (topics "aaaa" "zzzz")
      (List.replicate 3 (text "aaaa"))
  , equal "the founder signed the topic again" (signed again 0 == signed new 0) false
  , equal "nobody goes back to an old topic, also after that" ([new, again].map late)
      (List.replicate 2 (List.replicate 3 (some (text "dogs")))) ]

/-- A moderator kicks node 2. The founder invites it again. A member on c-toxcore keeps its key. -/
private def newInviteChecks : List Check :=
  let (w, gid) := mkThree
  let key := w.selfKey 2 gid
  let w := (w.call_ 0 (.setRole gid (w.selfKey 1 gid) .moderator)).run 5000
  let back (kicker away : Nat) : List Nat :=
    let w := (w.call_ kicker (.kick gid key)).run away
    let w := w.call_ 0 (.invite gid (identity 2))
    let accepted := Wire.encode (ContactPacket.accepted (β := ByteArray) gid key)
    let w := w.hear 0 (.inr (.inr (.inr (.internal (.contactPacket (identity 2) .group accepted)))))
    let w := (w.call_ 2 (.rejoin gid .empty .empty)).run 60_000
    [0, 1, 2].map ((w.run 60_000).countOf · gid)
  -- It asks its user about a new invite, and comes in with it.
  let kicked := (w.call_ 0 (.kick gid key)).run 5000
  let invitesOf (w : World) : Nat := (w.nodes[2]?.map (·.invites.size)).getD 0
  let again := kicked.inviteAndAccept gid 0 2 "2"
  let shown := invitesOf again - invitesOf kicked
  let again := again.run 60_000
  -- It comes back without an invite.
  let alone := ((w.call_ 1 (.kick gid key)).run 100_000).clearEvents
  let alone := (alone.call_ 2 (.rejoin gid .empty .empty)).run 60_000
  -- Node 2 can't hear the moderator. It brings node 3 back to the founder.
  let missed : List Nat :=
    let (w, gid) := (World.new 4).createGroup 0 .closed "Group" "0"
    let w := (List.range' 1 3).foldl (init := w) fun w i =>
      (w.inviteAndAccept gid 0 i s!"{i}" "").run 5000
    let w := (w.call_ 0 (.setRole gid (w.selfKey 1 gid) .moderator)).run 5000
    let cut := { w with passes := fun a b _ => !(min a b == 1 && 2 ≤ max a b) }
    let w := (cut.call_ 1 (.kick gid (w.selfKey 3 gid))).run 70_000
    let w := { w with passes := fun _ _ _ => true }.run 60_000
    [0, 1, 2, 3].map (w.countOf · gid)
  [ equal "a member can come back if the founder invites it again" (back 0 100_000) [3, 3, 3]
  , equal "also if a moderator kicked it" (back 1 100_000) [3, 3, 3]
  , equal "also right after the kick" (back 1 2000) [3, 3, 3]
  , equal "also if it accepts the invite" (shown, [0, 1, 2].map (again.countOf · gid), again.selfKey 2 gid == key)
      (1, [3, 3, 3], true)
  , equal "but not if another member missed the kick" missed [3, 3, 3, 1]
  , equal "but not without an invite" ([0, 1, 2].map (alone.countOf · gid)) [2, 2, 1]
  , holds "it hears of the kick then"
      (has (alone.events 2) fun e => e matches .rejected .. || e matches .moderation _ _ _ .kick) ]

def main : IO UInt32 :=
  run (earlyInviterChecks ++ topicReturnChecks ++ newInviteChecks ++ nosyKickedChecks ++ kickedModeratorChecks
    ++ newcomerChecks ++ togetherChecks ++ crossingChecks ++ strangerChecks
    ++ passwordChangeChecks ++ kickChecks ++ cutOffKickChecks ++ outdatedChecks ++ searchChecks
    ++ emptySanctionsChecks)
