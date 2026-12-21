import Test.Check
import Test.Network

/-!
Cut off one of two contacts for a long time. Check how soon they see each other again.
-/

open Tox Tox.Framework Tox.Net Tox.Wire Test
open scoped Test.FakeCrypto

/-- Peers 2 and 3 are the contacts. -/
private def secondsUntilSeen (n : Network) : Option Nat := n.secondsUntilSeen 2 3

/-- Name a node to peer `i` like a client that is offline. -/
private def nameNode (n : Network) (i : Nat) : Network :=
  (n.info? 0).elim n fun info => n.feedIo i (.bootstrap info)

/-- Cut off peer 3 for 15 minutes. It behaves like c-toxcore, which forgets the node ID of peer 2 in
this time and doesn't know the handshake that peer 2 starts. -/
private def foreignReunion (n : Network) : Option Nat :=
  secondsUntilSeen (nameNode ((((n.unplug 3).run 900_000).plugIn 3).restart 3) 3)

/-- Let peer 2 come back at different moments. The client doesn't help. Get the longest time until
the contacts see each other. -/
private def longestWait (away : Network) : Option Nat :=
  let (_, waits) := (List.range 8).foldl (init := (away, [])) fun (away, waits) _ =>
    let away := away.run 5000
    (away, secondsUntilSeen (away.plugIn 2) :: waits)
  if waits.contains none then none else (waits.filterMap id).max?

/-- Peer 3 comes back after 5 minutes, with a new address and node ID. At this moment, we lose one
of the other nodes. For one of them, this is where all searches of peer 2 for peer 3 start. Get the
seconds until the contacts see each other, for each node that we lose. -/
private def waitsWithoutNode : List (Option Nat) :=
  let latency (k : Nat) : Duration := .millis (10 + k * 7919 % 60)
  let n := { networkWith #[] (count := 14) (relays := 2) with
    faults := { latency := some latency } }.run 20_000
  let add (n : Network) (a b : Nat) : Network := n.msg_ a (.addContactNoRequest (address n b).key)
  let away := (((add (add n 2 3) 3 2).run 60_000).unplug 3).run 300_000
  ([0, 1] ++ (List.range 10).map (· + 4)).map fun lost =>
    let back := (((away.unplug lost).plugIn 3).move 3).restart 3
    let known := back.info? (if lost == 0 then 1 else 0)
    secondsUntilSeen (known.elim back fun info => back.feedIo 3 (.bootstrap info))

private def soon (name : String) (limit : Nat) (seconds : Option Nat) : Check :=
  if seconds.any (· ≤ limit) then pure true else equal name seconds (some limit)

def main : IO UInt32 :=
  let direct := twoContacts #[]
  let away := (direct.unplug 2).run 900_000
  -- Give the peers in `moved` a new address.
  let reunion (moved : List Nat) : Option Nat :=
    secondsUntilSeen (nameNode ((moved.foldl Network.move away).plugIn 2) 2)
  let withoutUdp := ((twoContacts #[2]).unplug 2).run 300_000
  -- The client only named peers 0 and 1. They are also the relays.
  let alone := ([0, 1, 2].foldl Network.unplug direct).run 300_000
  let waits := waitsWithoutNode
  let slowest := if waits.contains none then none else (waits.filterMap id).max?
  run
    [ soon "when we lose any of the other nodes" 10 slowest
    , soon "after 15 minutes" 5 (reunion [])
    , soon "after 15 minutes, peer 2 has moved" 5 (reunion [2])
    , soon "after 15 minutes, peer 3 has moved" 20 (reunion [3])
    , soon "after 15 minutes, both have moved" 20 (reunion [2, 3])
    , soon "a contact on c-toxcore comes back after 15 minutes" 10
        (foreignReunion (twoContacts #[] (noise := #[2])))
    , soon "without UDP" 20 (foreignReunion (twoContacts #[3] (noise := #[2])))
    , soon "whenever the outage ends" 10 (longestWait away)
    , soon "whenever the outage ends, without UDP" 10 (longestWait withoutUdp)
    , soon "whenever the outage ends, without the nodes that the client named" 10 (longestWait alone) ]
