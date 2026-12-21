import Test.Check
import Test.Conference.World

/-!
Check that members of a conference can go offline and come back.

A node loses all members when it loses its last session. The others only lose the node after a
minute. If the node comes back earlier, nobody knows that it missed something.
-/

open Tox Tox.Crypto Tox.Framework Tox.Conference Test Test.ConferenceWorld

private def play (n : Nat) (contacts : List (Nat × Nat)) (script : Script Unit) : Run :=
  ((do connect; deliverAll; script : Script Unit) (newRun n 1 fun a b => contacts.contains (pair a b))).2

private def invite (i j : Nat) : Script Unit := do
  discard <| call i (.invite · (keyOf j))
  deliverAll

private def setTitle (i : Nat) (title : String) : Script Unit := do
  discard <| call i (.setTitle · title.toUTF8)

/-- Start a conference with the first `n` nodes. They enter in order through their contacts. -/
private def meet (n : Nat) : Script Unit := do
  create 0
  setTitle 0 "old"
  for i in [1:n] do
    let contacts := ((← get).nodes[i]?.map (·.lower.contacts)).getD #[]
    if let some host := contacts.find? (· < i) then
      invite host i
      discard <| accept i
      wait 1000
  wait 30_000

/-- Get the numbers of the nodes that node `i` sees. -/
private def seenBy (r : Run) (i : Nat) : List Nat :=
  ((viewOf r i).map fun (_, members) => members.map (·.1)).getD []

private def nameSeenBy (r : Run) (i j : Nat) : String :=
  ((viewOf r i).bind fun (_, members) => members.lookup j).getD "nobody"

private def titles (r : Run) : List String :=
  (List.range r.nodes.size).map fun i => ((viewOf r i).map (·.1)).getD "none"

/-- Node 1 is a contact of the other two. They don't know each other. -/
private def chain : List (Nat × Nat) := [(0, 1), (1, 2)]

/-- While a member is away for less than a minute, others get a new name or a new title. -/
private def shortAbsences : List Check :=
  -- Everybody sends a ping within 22 seconds.
  let back : Script Unit := wait 25_000
  let away (contacts : List (Nat × Nat)) (other : Nat) : Run := play 3 contacts do
    meet 3
    setOnline 0 false
    wait 10_000
    rename other "new"
    wait 30_000
    setOnline 0 true
    back
  let restarted := play 3 chain do
    meet 3
    setOnline 0 false
    rename 2 "new"
    wait 5000
    restart 0
    setOnline 0 true
    back
  let halves := play 4 [(0, 1), (1, 2), (2, 3)] do
    meet 4
    split fun i => i / 2
    rename 0 "new"
    rename 3 "new"
    wait 40_000
    split fun _ => 0
    back
  -- A c-toxcore member asks for the peer list before it says that it's online.
  let title (askFirst : List Nat) : Run := play 3 chain do
    meet 3
    modify ({ · with askFirst })
    setOnline 0 false
    wait 10_000
    setTitle 2 "new"
    wait 30_000
    setOnline 0 true
    back
  [ equal "a member that was away hears of a new name of a contact"
      (nameSeenBy (away chain 1) 0 1) "new"
  , equal "also of a member that isn't a contact" (nameSeenBy (away chain 2) 0 2) "new"
  , equal "also after a restart" (nameSeenBy restarted 0 2) "new"
  , equal "also if the network was split"
      ([0, 1, 2, 3].map fun i => (nameSeenBy halves i 0, nameSeenBy halves i 3))
      [("new", "new"), ("new", "new"), ("new", "new"), ("new", "new")]
  , equal "a member that was away hears of a new title" (titles (title [])) ["new", "new", "new"]
  , equal "also if it is a c-toxcore member" (titles (title [0])) ["new", "new", "new"] ]

/-- Members change the title while others are gone. All must have the same title in the end. -/
private def titleChecks : List Check :=
  -- The title comes again within 20 seconds.
  let settle : Script Unit := wait 25_000
  let alone (n : Nat) : Run := play n [(0, 1), (0, 2), (1, 2)] do
    meet n
    setOnline 0 false
    wait 100_000
    setTitle 0 "new"
    setOnline 0 true
    settle
  let halves (ms : Nat) (changes : List (Nat × String)) : List String := titles <|
    play 4 [(0, 1), (1, 2), (2, 3)] do
      meet 4
      split fun i => i / 2
      wait 10_000
      for (i, title) in changes do setTitle i title
      wait ms
      split fun _ => 0
      settle
  -- Restart the nodes with the new title. Node 0 comes back `ms` later with the old one.
  let restarts (ms : Nat) : List String := titles <| play 3 [(0, 1), (0, 2), (1, 2)] do
    meet 3
    setOnline 0 false
    wait 10_000
    setTitle 1 "new"
    wait 1000
    restart 1
    restart 2
    wait ms
    setOnline 0 true
    wait 35_000
  let crossing := titles <| play 3 [(0, 1), (0, 2), (1, 2)] do
    meet 3
    setTitle 0 "left"
    setTitle 1 "right"
    settle
  let crossingThree := titles <| play 4 [(0, 1), (0, 2), (1, 2), (2, 3)] do
    meet 4
    setTitle 0 "a"
    setTitle 1 "b"
    setTitle 2 "c"
    settle
  -- Node 0 misses the title "middle". Node 2 then sleeps until the others have a third one, and
  -- finds node 0 first.
  let slept := titles <| play 3 [(0, 1), (0, 2)] do
    meet 3
    setOnline 0 false
    wait 100_000
    setTitle 1 "middle"
    wait 100_000
    setOnline 2 false
    wait 3_600_000
    setOnline 0 true
    settle
    setTitle 1 "new"
    settle
    setOnline 1 false
    setOnline 2 true
    settle
    setOnline 1 true
    settle
  -- Node 0 sets a title and falls asleep before it hears from anybody again.
  let setAndSlept (others : Option String) : List String := titles <|
    play 3 [(0, 1), (0, 2), (1, 2)] do
      meet 3
      vanish 0
      setTitle 0 "middle"
      wait 3_600_000
      if let some title := others then setTitle 1 title
      settle
      setOnline 0 true
      settle
  let new := ["new", "new", "new", "new"]
  let both := (halves 100_000 [(0, "left"), (3, "right")]).eraseDups
  [ equal "a title that we set while we were alone reaches the only other member"
      (titles (alone 2)) ["new", "new"]
  , equal "also if there are more members" (titles (alone 3)) ["new", "new", "new"]
  , equal "a new title reaches the other part of a split network, also after a short time"
      (halves 30_000 [(0, "new")]) new
  , equal "also after a long time" (halves 100_000 [(0, "new")]) new
  , equal "if both parts have a new title, one of them wins" (both.length, both.contains "old")
      (1, false)
  , equal "also if two members set a title at the same moment" crossing.eraseDups.length 1
  , equal "or three" crossingThree.eraseDups.length 1
  , equal "a new title survives that all who know it restart" (restarts 35_000) ["new", "new", "new"]
  , equal "if everybody comes back at once, all get the same title"
      (restarts 0).eraseDups.length 1
  , equal "after a long sleep, we don't bring an old title back" slept ["new", "new", "new"]
  , equal "also if we don't know who got our title" (setAndSlept "new") ["new", "new", "new"]
  , equal "we send our title again if nobody got it" (setAndSlept none)
      ["middle", "middle", "middle"] ]

/-- Lose an answer to an invite or the peer list after it. -/
private def lostAnswers : List Check :=
  -- Node 0 vanishes after it invited node 2. Only deliver the answer if `heard` is set.
  let away (heard : Bool) (later : Script Unit) : List Nat :=
    let r := play 3 [(0, 1), (0, 2), (1, 2)] do
      meet 2
      invite 0 2
      discard <| accept 2
      if heard then deliverFrom 2 0
      vanish 0
      wait 70_000
      later
      wait 25_000
    seenBy r 2
  [ equal "we answer an invite again if the contact didn't hear us"
      (away false (setOnline 0 true)) [0, 1, 2]
  , equal "also if we didn't hear the contact" (away true (setOnline 0 true)) [0, 1, 2]
  , equal "another contact can invite us while we wait" (away false (invite 1 2)) [1, 2] ]

/-- A contact that doesn't know that we are a member. -/
private def strangers : List Check :=
  -- Node 1 is the only contact of node 0. It leaves and comes back while node 0 is away.
  let forgotten (contacts : List (Nat × Nat)) : Run := play 3 contacts do
    meet 3
    setOnline 0 false
    wait 100_000
    discard <| call 1 (.leave · true)
    wait 1000
    invite 2 1
    discard <| accept 1
    wait 1000
    setOnline 0 true
    wait 25_000
  -- The same, but node 0 comes back first and keeps a session with node 1.
  let later := play 3 chain do
    meet 3
    setOnline 0 false
    wait 100_000
    discard <| call 1 (.leave · true)
    wait 1000
    setOnline 0 true
    wait 10_000
    invite 2 1
    discard <| accept 1
    wait 25_000
  let r := forgotten chain
  let all := [[0, 1, 2], [0, 1, 2], [0, 1, 2]]
  [ equal "a contact that came back while we were away lets us in" ([0, 1, 2].map (seenBy r)) all
  , equal "also if it comes back after us" ([0, 1, 2].map (seenBy later)) all
  , equal "nobody is asked again" (r.nodes.toList.map (·.invites.size)) [0, 2, 1] ]

/-- Under which number node `i` knows node `j`. -/
private def numberOf (r : Run) (i j : Nat) : Option UInt16 := do
  let g ← (← r.nodes[i]?).state.getChat? (← r.id)
  (g.known? (keyOf j)).map (·.number)

/-- Get the nodes that hear a message from node `i`. -/
private def heardBy (i : Nat) : Script (List Nat) := do
  let some message ← say i | return []
  wait 1000
  let r ← get
  return (List.range r.nodes.size).filter fun j => (r.nodes[j]?).any (·.heard.contains message)

/-- Node 3 accepts an invite and leaves at once. The others got a number for it. Then the network
splits. Node 3 comes in through the other half with another number. -/
private def twoNumbers : List Check :=
  let r := play 4 [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3), (0, 2)] do
    meet 3
    split fun i => if i == 0 then 1 else 0
    invite 1 3
    discard <| accept 3
    deliverFrom 3 1
    discard <| call 3 (.leave · true)
    wait 1000
    split fun i => if i == 0 || i == 3 then 1 else 0
    wait 1000
    invite 0 3
    discard <| accept 3
    wait 5000
    fail s!"{← heardBy 3}"
    split fun _ => 0
    wait 30_000
    fail s!"{← heardBy 3}"
  let numbers := (List.range 4).map (numberOf r · 3)
  [ equal "the last number of a member is the right one" (r.errors.toList, numbers)
      (["[0, 3]", "[0, 1, 2, 3]"], List.replicate 4 (numberOf r 3 3)) ]

/-- Node 1 talks, leaves, and comes back with a new number. Node 0 is away meanwhile. -/
private def newNumber : List Check :=
  let r := play 3 [(0, 1), (0, 2), (1, 2)] do
    meet 3
    fail s!"{← heardBy 1}"
    setOnline 0 false
    discard <| call 1 (.leave · true)
    wait 1000
    invite 2 1
    discard <| accept 1
    wait 1000
    setOnline 0 true
    wait 3000
    fail s!"{← heardBy 1}"
  [ equal "we hear a member that came back with a new number" r.errors.toList
      ["[0, 1, 2]", "[0, 1, 2]"] ]

/-- We are in two conferences and restart. After that, a contact accepts our old invite. -/
private def oldInvite : List Check :=
  let r := play 2 [(0, 1)] do
    create 0
    create 0
    invite 0 1
    restart 0
    discard <| accept 1
    wait 25_000
  [ equal "a contact can accept an invite from before our restart" (nameSeenBy r 0 1) "name 1" ]

/-- Node 1 leaves for good, but its save file is older than that. -/
private def oldSave : List Check :=
  let r := play 3 [(0, 1), (0, 2), (1, 2)] do
    meet 3
    let some saved := (← get).nodes[1]? | return
    discard <| call 1 (.leave · true)
    wait 1000
    setOnline 1 false
    modify fun r => { r with nodes := r.nodes.modify 1 fun _ => { saved with online := false } }
    restart 1
    setOnline 1 true
    wait 25_000
    fail s!"{← heardBy 1}"
  -- Node 3 isn't its contact. It only hears of it from the others.
  let far := play 4 [(0, 1), (0, 2), (1, 2), (2, 3)] do
    meet 4
    let some saved := (← get).nodes[1]? | return
    discard <| call 1 (.leave · true)
    wait 1000
    setOnline 1 false
    modify fun r => { r with nodes := r.nodes.modify 1 fun _ => { saved with online := false } }
    restart 1
    setOnline 1 true
    wait 60_000
    discard <| heardBy 1
    wait 5000
    fail s!"{← heardBy 1}"
  [ equal "a member can come back with an old save file" r.errors.toList ["[0, 1, 2]"]
  , equal "everybody hears it then" far.errors.toList ["[0, 1, 2, 3]"] ]

def main : IO UInt32 :=
  run (shortAbsences ++ titleChecks ++ lostAnswers ++ strangers ++ twoNumbers ++ newNumber ++ oldInvite
    ++ oldSave)
