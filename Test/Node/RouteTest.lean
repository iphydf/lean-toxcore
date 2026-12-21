import Test.Check
import Test.Network

/-!
Check that two contacts can still talk when a relay goes away, when UDP stops working, or when one of
them moves to another network. We don't tell the nodes, and the client doesn't help. Nobody should be
shown offline.
-/

open Tox Tox.Framework Tox.Net Tox.Wire Test
open scoped Test.FakeCrypto

/-- The result for peers 2 and 3. `back` is the number of seconds until a message from after the change
arrived. `offline` lists everybody that was shown offline. -/
private structure Seen where
  back : List (Option Nat) := [none, none]
  offline : List String := []
  /-- The last route to peer 3 that we told the client. -/
  route : Option Transport := none
  deriving Repr, BEq

/-- Let both write a message every second. We call `change` at the start of each second. -/
private def watch (n : Network) (seconds : Nat) (change : Nat → Network → Network) : Network × Seen :=
  (List.range seconds).foldl (init := (n, {})) fun (n, seen) k =>
    let n := change k n
    let n := [2, 3].foldl (init := { n with events := #[] }) fun n i =>
      n.msg_ i (.sendMessage (address n (5 - i)).key false (text s!"{k}"))
    let n := n.run 1000
    let got (i : Nat) : Bool := n.events.any fun (j, e) => i == j && e matches .messaging (.contactMessage ..)
    let isOnline (a b : Nat) : Bool := (contactState n a (address n b).key).any (·.isOnline)
    let now := (if isOnline 2 3 then [] else ["3 for 2"]) ++ (if isOnline 3 2 then [] else ["2 for 3"])
      ++ if (selfConnectionOf n 2).isSome then [] else ["2 itself"]
    let route := n.events.foldl (init := seen.route) fun old (j, e) =>
      match e with
      | .messaging (.contactConnection _ route) => if j == 2 then route else old
      | _ => old
    (n, { route, back := (seen.back.zip [2, 3]).map fun (old, i) => old <|> if got i then some (k + 1) else none
          offline := seen.offline ++ now.filter (!seen.offline.contains ·) })

/-- Check that both talk again within `limit` seconds, and that nobody is offline in between. -/
private def talkCheck (name : String) (limit : Nat) (seen : Seen) : Check :=
  if seen.back.all (·.any (· ≤ limit)) && seen.offline.isEmpty then pure true
  else equal name seen { seen with back := seen.back.map fun b => some (min limit (b.getD limit)), offline := [] }

private def first (act : Network → Network) (k : Nat) (n : Network) : Network := if k == 0 then act n else n

/-- Give some peers the addresses in `old` first. Then move them to those in `new`. Get the route from
peer 2 to peer 3 a minute later. -/
private def routeAfter (old new : List (Nat × List UInt8)) : Option Transport :=
  let move (n : Network) : Nat × List UInt8 → Network := fun (i, ip) =>
    let ip := ByteArray.mk ip.toArray
    match Bytes.ofByteArray? ip, Bytes.ofByteArray? ip with
    | some ip, _ => n.moveTo i ⟨.v4 ip, 33445⟩
    | none, some ip => n.moveTo i ⟨.v6 ip, 33445⟩
    | none, none => n
  (watch (twoContacts #[] (start := (old.foldl move ·))) 60 (first (new.foldl move ·))).2.route

/-- Create a network with two contacts, peers 9 and 10. They have no UDP. Each of them names three relays,
and peer 10 names three more after a while. -/
private def travellers : Network :=
  let latency (k : Nat) : Duration := .millis (10 + k * 7919 % 60)
  let name (n : Network) (i : Nat) (relays : List Nat) : Network :=
    relays.foldl (init := n) fun n r => (n.info? r).elim n fun info => n.feedIo i (.addRelay info)
  let add (n : Network) (a b : Nat) : Network := n.msg_ a (.addContactNoRequest (address n b).key)
  let n := { networkWith #[9, 10] (count := 11) (relays := 9) with faults := { latency := some latency } }
  let n := (name (name n 9 [0, 1, 2]) 10 [3, 4, 5]).run 20_000
  (name ((add (add n 9 10) 10 9).run 100_000) 10 [6, 7, 8]).run 60_000

/-- Peer 9 rides through two tunnels for 40 seconds each. Check if it is connected after that and if the
contacts see each other. -/
private def rides : Bool × Bool × Bool :=
  let ride (n : Network) : Network := (((n.enterTunnel 9).run 40_000).leaveTunnel 9).run 60_000
  let n := ride (ride travellers)
  let isOnline (a b : Nat) : Bool := (contactState n a (address n b).key).any (·.isOnline)
  ((selfConnectionOf n 9).isSome, isOnline 9 10, isOnline 10 9)

private def routerGone (k : Nat) (n : Network) : Network :=
  if k == 0 then n.enterTunnel 2 else if k == 15 then (n.move 2).leaveTunnel 2 else n

/-- Peer 2 writes one message while its router is gone for some time. Get the number of milliseconds
from its return until peer 3 has the message. -/
private def afterOutage (n : Network) (ms : Nat) : Nat :=
  let n := n.enterTunnel 2 |>.msg_ 2 (.sendMessage (address n 3).key false (text "hello"))
  let n := { ((n.run ms).move 2).leaveTunnel 2 with events := #[] }
  let hasArrived (n : Network) : Bool :=
    n.events.any fun (j, e) => j == 3 && e matches .messaging (.contactMessage ..)
  let (_, steps) := (List.range 100).foldl (init := (n, 0)) fun (n, steps) _ =>
    if hasArrived n then (n, steps) else (n.run 50, steps + 1)
  steps * 50

def main : IO UInt32 := do
  let relayed := twoContacts #[2]
  let direct := twoContacts #[]
  -- Try both relays. A peer can use any of them first.
  let silent (r : Nat) := (watch relayed 60 (first (·.unplug r))).2
  -- Unplug relay 1 for a minute. Then unplug relay 0.
  let (later, _) := watch relayed 160 fun k n =>
    if k == 0 then n.unplug 1 else if k == 60 then n.plugIn 1 else n
  let stopped := watch direct 150 (first fun n => { n with noUdp := #[2, 4] })
  -- It depends on when we try again, so take the mean of several outages at different moments.
  let outages := (List.range 4).flatMap fun k =>
    [2800, 3600, 4400, 5200].map (afterOutage (direct.run (1700 * k)) ·)
  let meanOutage := outages.sum / outages.length
  let free := watch { stopped.1 with noUdp := #[4] } 100 fun _ n => n
  let late := watch { twoContacts #[] (blocked := #[2]) with noUdp := #[4] } 120 fun _ n => n
  let atHome := [(3, [192, 168, 1, 3])]
  let away := [(3, [5, 6, 0, 100])]
  let ipv6 (i : UInt8) : List UInt8 := [0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, i]
  run
    [ talkCheck "relay 0 goes silent" 2 (silent 0)
    , talkCheck "relay 1 goes silent" 2 (silent 1)
    , talkCheck "the relay that we used goes away, and another one that failed earlier is back" 4
        (watch later 60 (first (·.unplug 0))).2
    , talkCheck "peer 2 moves, on relays only" 3 (watch relayed 60 (first (·.move 2))).2
    , talkCheck "peer 2 moves, on a direct route" 3 (watch direct 60 (first (·.move 2))).2
    -- The router gets a new address in this time. Many do that every night.
    , talkCheck "the router of peer 2 is gone for 15 s, on relays only" 18
        (watch relayed 60 routerGone).2
    , holds s!"a message from before arrives soon after the router is back ({outages})"
        (meanOutage ≤ 2000 && outages.all (· ≤ 4000))
    , talkCheck "UDP stops for peer 2" 2 stopped.2
    , equal "direct again after UDP works again" free.2.route (some .udp)
    , equal "direct if UDP only works after a while" late.2.route (some .udp)
    , equal "a contact leaves our LAN" (routeAfter atHome away) (some .udp)
    , equal "a contact comes home to our LAN" (routeAfter away atHome) (some .udp)
    , equal "two contacts can only reach each other by IPv4 now"
        (routeAfter [(2, ipv6 2), (3, ipv6 3)] ((2, [5, 6, 0, 99]) :: away)) (some .udp)
    , equal "without UDP, everybody is back after two tunnels" rides (true, true, true) ]
