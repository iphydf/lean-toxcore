import Test.Check
import Test.Network

/-!
Disconnect a node from the network for some time. All contacts, groups, and conferences
must work again soon after. The client doesn't help here.
-/

open Tox Tox.Framework Tox.Net Tox.Wire Test
open scoped Test.FakeCrypto

/-- Let peer `b` accept the group invite that it gets from peer `a`. -/
private def joinGroup (n : Network) (a b : Nat) : Network :=
  let n := (n.group_ a (.invite (club n a) (address n b).key)).run 1000
  match n.groupInvites.back? with
  | some (_, sender, data) => (n.group_ b (.accept sender data (text s!"{b}") .empty)).run 3000
  | none => n

/-- Peers 1 and 2 are contacts and share a conference and a closed group. Peer 3 is
in the group too, so peer 2 isn't alone there while peer 1 is away. -/
private def company (noUdp : Array Nat) : Network :=
  let latency (k : Nat) : Duration := .millis (10 + k * 7919 % 100)
  let n := { networkWith noUdp (count := 8) with faults := { latency := some latency } }.run 20_000
  let add (n : Network) (a b : Nat) : Network := n.msg_ a (.addContactNoRequest (address n b).key)
  let n := (add (add (add (add n 1 2) 2 1) 2 3) 3 2).run 30000
  let n := (n.conference_ 1 (.create .text)).group_ 1 (.create .closed (text "club") (text "1"))
  let n := (n.conference_ 1 (.invite (room n 1) (address n 2).key)).run 1000
  let n := match n.invites.back? with
    | some (_, inviter, cookie) => n.conference_ 2 (.join inviter cookie)
    | none => n
  joinGroup (joinGroup n 1 2) 2 3

/-- Send messages between peers 1 and 2 and list the ones that don't arrive. -/
private def silent (n : Network) : List String :=
  let n := { n with events := #[] }
  let n := [1, 2].foldl (init := n) fun n i =>
    let n := n.msg_ i (.sendMessage (address n (3 - i)).key false (text s!"from {i}"))
    let n := n.group_ i (.sendMessage (club n i) false (text s!"from {i}"))
    n.conference_ i (.sendMessage (room n i) false (text s!"from {i}"))
  let n := n.run 1000
  [1, 2].flatMap fun i =>
    ["message", "group message", "conference message"].filterMap fun what =>
      if (n.eventsOf (3 - i)).contains s!"{what} from {i}" then none else some s!"{what} from {i}"

private def outageChecks (name : String) (n : Network) (lengths : List Nat) : List Check :=
  equal s!"{name}: all talk before" (silent n) [] ::
    lengths.map fun seconds =>
      let away := (n.unplug 1).run (seconds * 1000)
      let back := (away.plugIn 1).run 75_000
      equal s!"{name}: all talk after {seconds} s without a network"
        (silent back, isOnline back 1 2, isOnline back 2 1, back.exhausted) ([], true, true, false)

/-- Peer 1 closes the lid of its laptop while a message is on the way. The laptop still has this
packet when it wakes up an hour later. The other side has given up long ago. -/
private def sleepChecks (n : Network) : List Check :=
  let n := n.msg_ 2 (.sendMessage (address n 1).key false (text "late"))
  let old := n.travelling.filterMap fun
    | (_, .datagram to source data) => if to == host 1 then some (source, data) else none
    | _ => none
  let asleep := { n with asleep := #[1] }.run 3_600_000
  let awake := { asleep with asleep := #[], events := #[] }
  let woke := old.foldl (init := awake) fun n (source, data) => n.feedIo 1 (.datagram source data)
  let back := woke.run 75_000
  [ holds "a packet arrives after an hour" (!old.isEmpty)
  , equal "we don't believe that the session still works" (isOnline n 1 2, isOnline woke 1 2)
      (true, false)
  , equal "all talk after that" (silent back, isOnline back 1 2, isOnline back 2 1, back.exhausted)
      ([], true, true, false) ]

def main : IO UInt32 :=
  -- A blink, less than the timeout of a session, and until everybody has given up.
  run (outageChecks "UDP" (company #[]) [20] ++ outageChecks "relay" (company #[1]) [1, 20, 1000]
    ++ sleepChecks (company #[]))
