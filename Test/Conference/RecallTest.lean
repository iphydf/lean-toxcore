import Test.Check
import Test.Conference.World

/-!
Rejoin a conference without contacts.
-/

open Tox Tox.Crypto Tox.Framework Tox.Conference Test Test.ConferenceWorld

/-- Node 1 is the only contact of node 0. It is offline while node 0 goes away and comes back. The
nodes from 4 up were members before that. Return the members that nodes 0, 2, and 3 see. -/
private def gone (away : Script Unit) (before : Nat := 0) : List (List Nat) :=
  let old := (List.range before).map (4 + ·)
  let contacts (a b : Nat) : Bool :=
    let (a, b) := pair a b
    a == 1 || (a, b) == (0, 1) || (a, b) == (2, 3)
  let script : Script Unit := do
    connect
    deliverAll
    create 0
    for (host, i) in (0, 1) :: ([2, 3] ++ old).map (1, ·) do
      discard <| call host (.invite · (keyOf i))
      deliverAll
      discard <| accept i
      wait 1000
    for i in old do
      setOnline i false
    wait 100_000
    setOnline 1 false
    wait 100_000
    away
    wait 25_000
  let r := (script (newRun (4 + before) 1 contacts)).2
  [0, 2, 3].map fun i => ((viewOf r i).map fun (_, members) => members.map (·.1)).getD []

def main : IO UInt32 :=
  let all := [[0, 2, 3], [0, 2, 3], [0, 2, 3]]
  run
    [ equal "nobody needs a contact to stay in the conference" (gone (pure ())) all
    , equal "we come back after 40 seconds"
        (gone do setOnline 0 false; wait 40_000; setOnline 0 true) all
    , equal "we come back after a crash" (gone do restart 0) all
    , equal "we come back after a restart" (gone do stop 0; restart 0) all
    , equal "we try our last neighbours, and not members from before"
        (gone (do restart 0) (before := 12)) all
    , equal "after more than a minute, we need a contact"
        (gone do setOnline 0 false; wait 70_000; setOnline 0 true) [[0], [2, 3], [2, 3]] ]
