import Test.Check
import Test.Group.World

/-!
Test restarts of group members.

A member can restart from the save file at any time: before it has joined, while somebody
changes the group, and while it is away. It must stay in the group and agree with the others
in the end.
-/

open scoped Test.FakeCrypto
open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Tox.Group Test Test.GroupWorld

/-- Check that we still join a group after a restart, or if nobody was there at first. -/
private def joinChecks : List Check :=
  let both (gid : GId) (w : World) : Nat × Nat := (w.countOf 0 gid, w.countOf 1 gid)
  let restarted (i : Nat) (privacy : Privacy) (probes : Bool) : List Nat :=
    let (w, gid) := (World.new 2).createGroup 0 privacy "Group" "0"
    crossed { w with probes } (fun w => (w.inviteAndAccept gid 0 1 "1").run 1000) (·.restart i)
      (both gid · == (2, 2))
  -- Unplug the inviter for two minutes. We decide if it hears that we accepted.
  let away (heard again probes : Bool) : Nat × Nat :=
    let (w, gid) := (World.new 2).createGroup 0 .closed "Group" "0"
    let w := { w.call_ 0 (.invite gid (identity 1)) with probes }
    let gone (w : World) : World := { w with unplugged := [0] }
    let accept (w : World) : World := w.inviteAndAccept gid 0 1 "1"
    let w := if heard then gone { accept { w with lost := fun _ => true } with lost := fun _ => false }
      else match w.nodes[1]?.bind (·.invites.back?) with
        | some (sender, invite, _) => (gone w).call_ 1 (.accept sender invite (text "1") .empty)
        | none => w
    let w := { w.run 120_000 with unplugged := [] }
    both gid ((if again then w.call_ 0 (.invite gid (identity 1)) else w).run 30_000)
  -- Join by chat ID while nobody is there.
  let (hidden, gid) := (World.new 2 (withContacts := false)).createGroup 0 .open_ "Open" "0"
  let hidden := hidden.call_ 0 (.setPassword gid (text "secret"))
  let appear (w : World) : World :=
    let announce : GroupAnnounce ByteArray := { key := w.selfKey 0 gid, addr := some (addrOf 0) }
    (w.hear 1 (.inr (.inr (.inl (.groupAnnounces gid (BoundedArray.truncate #[announce])))))).run 5000
  let join (password : String) : World :=
    ((hidden.call_ 1 (.join gid (text "1") (text password))).run 60_000).restart 1
  let searches (w : World) : Bool := w.nodes[1]?.any (·.lower.searches.contains gid)
  let rejected := (appear (join "wrong")).restart 1
  let retried := (rejected.call_ 1 (.rejoin gid (text "1") (text "secret"))).run 1000
  let (closed, closedId) := (World.new 2).createGroup 0 .closed "Closed" "0"
  let closed := closed.call_ 0 (.setPassword closedId (text "secret"))
  let closed := (closed.inviteAndAccept closedId 0 1 "1" "wrong").run 5000
  let closed := closed.call_ 1 (.rejoin closedId (text "1") (text "secret"))
  [ equal "a newcomer to a closed group can restart at any time" (restarted 1 .closed true) []
  , equal "a newcomer to an open group can restart at any time" (restarted 1 .open_ true) []
  , equal "also if the inviter doesn't know probes" (restarted 1 .closed false) []
  , equal "the inviter can restart at any time" (restarted 0 .closed true) []
  , equal "a newcomer waits for the inviter" (away false false true) (2, 2)
  , equal "also if it doesn't know probes" (away true false false) (2, 2)
  , equal "a second invite helps if it didn't hear the answer to the first"
      (away false true false) (2, 2)
  , equal "we search for a group after a restart, and join with our password"
      (searches (join "secret"), both gid (appear (join "secret"))) (true, 2, 2)
  , equal "a group that rejected us is still there after a restart"
      ((rejected.chat? 1 gid).map (·.state), searches rejected) (some .disconnected, false)
  , equal "and we can join it with the right password" (both gid (appear retried)) (2, 2)
  , equal "we don't announce a closed group when we join it again"
      (closed.nodes[1]?.any (·.lower.searches.contains closedId), both closedId (closed.run 30_000))
      (false, 2, 2) ]

/-- Restart a member while somebody changes the group. All members must agree in the end. -/
private def changeChecks : List Check :=
  let (w, gid) := mkThree
  let w := (w.call_ 0 (.setRole gid (w.selfKey 1 gid) .moderator)).run 1000
  let changes : List (String × (World → World)) :=
    [ ("a new name", fun w =>
        (w.call_ 1 (.setNick gid (text "new"))).call_ 1 (.setStatus gid .away))
    , ("a topic", fun w => w.call_ 0 (.setTopic gid (text "cats")))
    , ("a new moderator", fun w => w.call_ 0 (.setRole gid (w.selfKey 2 gid) .moderator))
    , ("a new observer", fun w => w.call_ 1 (.setRole gid (w.selfKey 2 gid) .observer))
    , ("a password", fun w => w.call_ 0 (.setPassword gid (text "secret"))) ]
  let view (w : World) (i : Nat) :=
    (w.chat? i gid).map fun c =>
      ( c.topicBytes, c.sharedPassword, (List.range 3).map fun j =>
          if i == j then some (c.nick, c.status, c.role)
          else ((c.peer? (w.selfKey j gid)).filter (·.confirmed)).map fun p => (p.nick, p.status, p.role) )
  let agree (w : World) : Bool :=
    let views := (List.range 3).map (view w)
    views.eraseDups.length == 1 && views.all fun v => v.any fun (_, _, members) => members.all (·.isSome)
  -- The founder loses one datagram after a restart. It can see members before it knows the
  -- observers. Without moderators, nobody else can sign a list.
  let (plain, plainId) := mkThree
  let observe (role : Role) (w : World) : World := w.call_ 0 (.setRole plainId (w.selfKey 2 plainId) role)
  let plain := (observe .user ((observe .observer plain).run 1000)).run 1000
  let early (lost : Nat) : List (Option Role) :=
    let latency (k : Nat) : Duration := .millis (10 + k * 7919 % 60)
    let start := { plain.restart 0 with latency := some latency, lost := (· == plain.datagrams + lost) }
    let w := (observe .observer (start.run 500)).run 60_000
    [w.roleOf 0 2 plainId, w.roleOf 1 2 plainId, (w.chat? 2 plainId).map (·.role)]
  let crossings := changes.flatMap fun (name, change) => [1, 2].map fun i =>
    let start (w : World) : World := (w.restart i).run 1000
    equal s!"{name} crosses a restart of node {i}"
      ( crossed w change (·.restart i) agree (every := 4) (wait := 60_000)
      , crossed w start change agree (every := 5) (wait := 60_000) ) ([], [])
  crossings ++ [equal "the founder changes a role right after a restart"
    ((List.range' 30 24).filter fun lost => (early lost).eraseDups.length != 1) []]

/-- Check that members come back after they missed a change. -/
private def missedChangeChecks : List Check :=
  let (w, gid) := (World.new 4).createGroup 0 .closed "Group" "0"
  let w := w.call_ 0 (.setPassword gid (text "old"))
  let w := [1, 2, 3].foldl (init := w) fun w i => (w.inviteAndAccept gid 0 i s!"{i}" "old").run 5000
  -- Nodes 2 and 3 are away, restart, and only find each other at first.
  let parts (password : String) : List Nat :=
    let away := (w.setOnline 2 false).setOnline 3 false
    let changed := (away.call_ 0 (.setPassword gid (text password))).run 120_000
    let back := (((changed.restart 2).restart 3).setOnline 2 true).setOnline 3 true
    let alone := { (({ back with unplugged := [0, 1] }).run 60_000) with unplugged := [] }
    (List.range 4).map ((alone.run 120_000).countOf · gid)
  -- Node 2 comes back after a long time. Then node 1 starts, and only finds node 2.
  let old := ((w.setOnline 2 false).run 600_000).call_ 0 (.setPassword gid (text "new"))
  let old := { ((old.run 1_200_000).setOnline 1 false).restart 2 with unplugged := [0, 3] }
  let old := (((old.setOnline 2 true).run 17_000).restart 1).setOnline 1 true
  let old := { old.run 60_000 with unplugged := [] }
  let old := old.run 60_000
  let rejected (i : Nat) : Bool := has (old.events i) (· matches .rejected _ .password)
  -- The founder closes an open group while node 1 is away for a long time.
  let (closed, closedId) := (World.new 3 (withContacts := false)).createGroup 0 .open_ "Open" "0"
  let announce : GroupAnnounce ByteArray := { key := closed.selfKey 0 closedId, addr := some (addrOf 0) }
  let join (w : World) (i : Nat) : World :=
    let w := w.call_ i (.join closedId (text s!"{i}") .empty)
    (w.hear i (.inr (.inr (.inl (.groupAnnounces closedId (BoundedArray.truncate #[announce])))))).run 5000
  let closed := ((join (join closed 1) 2).setOnline 1 false).call_ 0 (.setPrivacy closedId .closed)
  let closed := ((closed.run 1_200_000).setOnline 1 true).run 120_000
  -- The founder starts from an old backup. At first, the passwords are different.
  let restored := (w.call_ 0 (.setPassword gid (text "new"))).run 5000
  let backup (node : Node) : Node := { node with ctx.entropy := FakeCrypto.entropyOfNat 9000 }
  let restored := { restored with nodes := restored.nodes.mapIdx fun i node =>
    if i == 0 then (w.nodes[0]?.map backup).getD node else node }
  let restored := (restored.restart 0).run 120_000
  -- Half an hour is longer than we look for a lost member.
  let split := { w with part := (· / 2) }.run 1_800_000
  let joined := { split with part := fun _ => 0 }.run 700_000
  -- Restart the founder alone. Then invite somebody.
  let (alone, aloneId) := (World.new 2).createGroup 0 .closed "Group" "0"
  let alone := (alone.restart 0).run 5000
  let alone := (alone.inviteAndAccept aloneId 0 1 "1" "").run 2000
  let wait (minutes : Nat) (w : World) : World :=
    (List.range minutes).foldl (init := w) fun w _ => w.run 60_000
  -- The inviter restarts before the contact answers.
  let invited (privacy : Privacy) (password : String) : World × GId :=
    let (w, gid) := (World.new 3).createGroup 0 privacy "Group" "0"
    let w := w.call_ 0 (.setPassword gid (text password))
    ((w.call_ 0 (.invite gid (identity 1))).restart 0, gid)
  let answer (w : World) (i : Nat) (password : String := "") : World :=
    match w.nodes[1]?.bind (·.invites.back?) with
    | some (sender, invite, _) => w.call_ i (.accept sender invite (text "1") (text password))
    | none => w
  let later (privacy : Privacy) (password typed : String) (i : Nat := 1) : Nat × Nat :=
    let (w, gid) := invited privacy password
    let w := wait 12 (answer w i typed)
    (w.countOf 0 gid, w.countOf i gid)
  -- Lose all packets after each one. The inviter also contacts us then.
  let losses (next : World → World) : List Nat :=
    let (w, gid) := invited .closed "secret"
    crossed w (fun w => (answer w 1 "wrong").run 1000) next (wait := 60_000) fun w =>
      (w.countOf 0 gid, w.countOf 1 gid) == (1, 1)
  -- A contact that was kicked tries the old invite again. Then it gets a new one.
  let (once, onceId) := invited .closed ""
  let once := (answer once 1).run 30_000
  let kicked := (once.call_ 0 (.kick onceId (once.selfKey 1 onceId))).run 5000
  let kicked := ((kicked.call_ 1 (.leave onceId .empty)).run 30_000).restart 0
  let again := wait 2 (answer kicked 1)
  let anew := (again.call_ 1 (.leave onceId .empty)).run 30_000
  let anew := wait 2 (answer (anew.call_ 0 (.invite onceId (identity 1))) 1)
  -- We delete the contact.
  let (deleted, deletedId) := invited .closed ""
  let deleted := deleted.hear 0 (.inr (.inr (.inr (.internal (.contactRemoved (identity 1))))))
  let deleted := wait 2 (answer (deleted.restart 0) 1)
  -- Kick node 2 while the founder is cut off. Then restart the founder.
  let (three, threeId) := (World.new 3).createGroup 0 .closed "Group" "0"
  let three := [1, 2].foldl (init := three) fun w i =>
    (w.inviteAndAccept threeId 0 i s!"{i}" "").run 5000
  let gone := three.selfKey 2 threeId
  let forgetful := ({ three with unplugged := [0] }.run 1000).call_ 0 (.kick threeId gone)
  let forgetful := wait 5 { forgetful.restart 0 with unplugged := [] }
  -- Node 2 is away while the password changes. Then node 1 restarts.
  let locked := (wait 20 (three.setOnline 2 false)).call_ 0 (.setPassword threeId (text "new"))
  let locked := (((locked.run 5000).restart 1).run 5000).chat? 1 threeId
  -- Make node 2 an observer. Then restart everybody. In `muting`, the founder is cut off, and only
  -- the founder restarts.
  let observe (w : World) : World := w.call_ 0 (.setRole threeId gone .observer)
  let roles (w : World) : List (Option Role) :=
    [w.roleOf 0 2 threeId, w.roleOf 1 2 threeId, (w.chat? 2 threeId).map (·.role)]
  let muted := (((observe three).run 5000).restart 0).restart 1
  let muted := wait 1 (muted.restart 2)
  let muting := wait 5 { (observe ({ three with unplugged := [0] }.run 1000)).restart 0 with unplugged := [] }
  [ equal "an invite still counts after the inviter restarted"
      (later .closed "" "", later .open_ "" "", later .closed "secret" "secret")
      ((2, 2), (2, 2), (2, 2))
  , equal "but not with a wrong password, or for somebody else"
      (later .closed "secret" "wrong", later .closed "secret" "", later .closed "" "" 2)
      ((1, 1), (1, 1), (1, 1))
  , equal "also not if packets get lost" (losses id, losses (·.restart 0)) ([], [])
  , equal "an invite counts only once" ([once, again, anew].map (·.countOf 0 onceId)) [2, 1, 2]
  , equal "an invite ends when we delete the contact" (deleted.countOf 0 deletedId) 1
  , equal "a kick still counts after a restart"
      ((List.range 3).map (forgetful.countOf · threeId)) [2, 2, 1]
  , equal "we don't send our password to a member that was away before our restart"
      (locked.map fun c => (c.isRemembered gone, (c.peer? gone).any c.canSendPassword))
      (some (true, false))
  , equal "observers stay observers when everybody restarts" (roles muted) (.replicate 3 (some .observer))
  , equal "a new observer isn't forgotten in a restart" (roles muting) (.replicate 3 (some .observer))
  , equal "a founder that restarted alone is connected when somebody joins"
      ((alone.chat? 0 aloneId).map (·.state)) (some .connected)
  , equal "two halves of a group find each other after an outage"
      ((List.range 4).map (split.countOf · gid), (List.range 4).map (joined.countOf · gid))
      ([2, 2, 2, 2], [4, 4, 4, 4])
  , equal "two halves of a group find each other after a password change" (parts "new") [4, 4, 4, 4]
  , equal "and after the end of the password" (parts "") [4, 4, 4, 4]
  , equal "a member with an old password can't throw us out after a restart"
      (rejected 1, rejected 2, (List.range 4).map (old.countOf · gid)) (false, true, [3, 3, 1, 3])
  , equal "a founder with an old backup gets the new settings"
      ((List.range 4).map (restored.countOf · gid), (restored.chat? 0 gid).map (·.sharedPassword),
        has (restored.events 1) (· matches .rejected ..)) ([4, 4, 4, 4], some (text "new"), false)
  , equal "a member comes back after the founder closed the group"
      ([0, 1, 2].map (closed.countOf · closedId)) [3, 3, 3] ]

def main : IO UInt32 :=
  run (joinChecks ++ changeChecks ++ missedChangeChecks)
