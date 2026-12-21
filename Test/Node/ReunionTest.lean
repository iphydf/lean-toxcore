import Test.Check
import Test.Network

/-!
Cut off one of two contacts for a long time. Check how soon they see each other again.
-/

open Tox Tox.Framework Tox.Net Tox.Wire Test
open scoped Test.FakeCrypto

/-- Get the number of seconds until peers 2 and 3 see each other. -/
private def secondsUntilSeen (n : Network) : Option Nat :=
  let isOnline (n : Network) (a b : Nat) : Bool :=
    (contactState n a (address n b).key).any (·.isOnline)
  let (_, seen) := (List.range 100).foldl (init := (n, none)) fun (n, seen) k =>
    if seen.isSome then (n, seen)
    else
      let n := n.run 1000
      (n, if isOnline n 2 3 && isOnline n 3 2 then some (k + 1) else none)
  seen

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
  run
    [ soon "after 15 minutes" 5 (reunion [])
    , soon "after 15 minutes, peer 2 has moved" 5 (reunion [2])
    , soon "after 15 minutes, peer 3 has moved" 20 (reunion [3])
    , soon "after 15 minutes, both have moved" 20 (reunion [2, 3])
    , soon "a contact on c-toxcore comes back after 15 minutes" 10
        (foreignReunion (twoContacts #[] (noise := #[2])))
    , soon "without UDP" 20 (foreignReunion (twoContacts #[3] (noise := #[2])))
    , soon "whenever the outage ends" 10 (longestWait away)
    , soon "whenever the outage ends, without UDP" 10 (longestWait withoutUdp)
    , soon "whenever the outage ends, without the nodes that the client named" 10 (longestWait alone) ]
