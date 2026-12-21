import Test.Check
import Test.Network

/-!
Check how soon two contacts see each other when they start, although many nodes are gone.
-/

open Tox Tox.Framework Tox.Net Tox.Wire Test
open scoped Test.FakeCrypto

private def relays : List Nat := [0, 1]

/-- Get nodes that aren't there any more. -/
private def goneNodes (count : Nat) : List (NodeInfo ByteArray) :=
  (List.range count).map fun k =>
    let key := Array.replicate 32 (UInt8.ofNat (k + 1))
    ⟨host (200 + k), ⟨Fixed.ofConcrete ((Bytes.ofByteArray? ⟨key⟩).getD default)⟩⟩

/-- Name these nodes to peer `i`, and the relays. -/
private def nameNodes (n : Network) (i : Nat) (nodes : List (NodeInfo ByteArray)) : Network :=
  let n := nodes.foldl (fun n info => n.feedIo i (.bootstrap info)) n
  (relays.filterMap n.info?).foldl (fun n info => n.feedIo i (.addRelay info)) n

private def addContacts (n : Network) (a b : Nat) : Network :=
  let add (n : Network) (a b : Nat) : Network := n.msg_ a (.addContactNoRequest (address n b).key)
  add (add n a b) b a

/-- Peers 34 and 35 are two contacts that know these nodes. -/
private def withContacts (world : Network) (udp : Bool) (nodes : List (NodeInfo ByteArray)) :
    Network :=
  let n := { world with noUdp := if udp then #[] else #[34, 35] }
  addContacts ([34, 35].foldl (fun n i => nameNodes (n.add true) i nodes) n) 34 35

private def most : List Nat := (List.range 14).map (· + 6)

/-- These peers aren't there at the start. -/
private def later : List Nat := (List.range 14).map (· + 20)

/-- The contacts know both relays, `live` nodes in all, and `gone` others. Start them at a few
different moments, and get the longest time. -/
private def longestStart (world : Network) (udp : Bool) (live gone : Nat) : Option Nat :=
  let waits := (List.range 3).map fun k =>
    let n := world.run (k * 500)
    let nodes := (relays ++ most.take (live - 2)).filterMap n.info?
    (withContacts n udp (goneNodes gone ++ nodes)).secondsUntilSeen 34 35 30
  if waits.contains none then none else (waits.filterMap id).max?

/-- Without UDP, all nodes that the contacts used go away. Others come back, and one contact starts
again. -/
private def secondsAfterSwap (world : Network) : Option Nat :=
  let nodes := (relays ++ most.take 8 ++ later.take 8).filterMap world.info?
  let met := (withContacts world false nodes).run 60_000
  let n := later.foldl Network.switchOn (most.foldl Network.switchOff met)
  let n := (n.info? 0).elim n fun info => later.foldl (fun n i => n.feedIo i (.bootstrap info)) n
  let n := (n.run 30_000).restart 35
  if isOnline met 34 35 then (nameNodes n 35 nodes).secondsUntilSeen 34 35 else none

/-- Two contacts at home. The router has no connection to the internet, but both know nodes there.
-/
private def secondsAtHome : Option Nat :=
  let n := [2, 3].foldl (init := ({ relays := 0 } : Network)) fun n k =>
    let ip := (Bytes.ofByteArray? ⟨#[192, 168, 1, k]⟩).getD default
    (n.add true).moveTo n.peers.size ⟨.v4 ip, 33445⟩
  let info (i : Nat) : Option (NodeInfo ByteArray) := do
    let (addr, _) ← n.peers[i]?
    return ⟨addr, (← n.user? i).nodePublic⟩
  let n := [0, 1].foldl (init := n) fun n i =>
    (goneNodes 12 ++ (info (1 - i)).toList).foldl (fun n node => n.feedIo i (.bootstrap node)) n
  (addContacts n 0 1).secondsUntilSeen 0 1

def main : IO UInt32 :=
  let latency (k : Nat) : Duration := .millis (20 + k * 7919 % 30)
  let n := { networkWith #[] (count := 34) (relays := 2) with
    faults := { latency := some latency } }.run 20_000
  let world := (later.foldl Network.switchOff n).run 200_000
  let soon (name : String) (limit : Nat) (seconds : Option Nat) : Check :=
    if seconds.any (· ≤ limit) then pure true else equal name seconds (some limit)
  let start (udp : Bool) (live gone : Nat) : Check :=
    soon s!"{if udp then "with" else "without"} UDP, {live} live nodes and {gone} others" 8
      (longestStart world udp live gone)
  run
    [ start true 14 0, start true 14 14, start true 4 12
    , start false 14 0, start false 14 14, start false 4 12
    , soon "all nodes that worked are gone" 60 (secondsAfterSwap world)
    , soon "at home without internet" 15 secondsAtHome ]
