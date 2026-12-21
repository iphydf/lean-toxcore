import Test.Check
import Test.Network

/-!
A node among hostile peers.

Peer 1 has two contacts who share a conference and a group with it. Peer 2 is
hostile: part of what it sends arrives with random changes inside the encrypted
part, as if peer 2 had made the packet that way. Other runs do the same to a relay
and to the strangers in the DHT. No packet may exceed a limit or keep the node busy,
and the honest peer 3 must not notice anything.
-/

open Tox Tox.Framework Tox.Net Tox.Wire Test
open scoped Test.FakeCrypto

private def next (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

private def below (x : UInt64) (n : Nat) : Nat := (x >>> 33).toNat % max n 1

/-- Get the header size for a datagram type. The encrypted part starts after this. -/
private def headerSize? (type : UInt8) : Option Nat :=
  if type ≤ 0x04 || type == 0x18 || type == PacketType.groupReliable
      || type == PacketType.groupUnreliable then some (1 + 32 + 24)
  else if type == PacketType.dhtRequest then some (1 + 64 + 24)
  else if type == PacketType.cookieResponse then some (1 + 24)
  else if type == PacketType.cryptoHandshake then some (1 + 112 + 24)
  else if type == PacketType.cryptoData then some (1 + 2)
  else if type == PacketType.groupHandshake then some (1 + 64 + 24)
  else if type == PacketType.announceResponse || type == PacketType.announceResponseOld then some (1 + 8 + 24)
  else none

private def setAt (b : ByteArray) (i : Nat) (x : UInt8) : ByteArray :=
  if h : i < b.size then b.set i x h else b

/-- Change one to four random things in some bytes. -/
private def change (seed : UInt64) (data : ByteArray) : ByteArray :=
  let one (x : UInt64) (b : ByteArray) : ByteArray :=
    let y := next x
    let at_ := below y b.size
    let z := next y
    match below x 8 with
    | 0 => setAt b at_ (below z 256).toUInt8
    | 1 => setAt b at_ 0xff
    | 2 => setAt b at_ 0
    | 3 => setAt b at_ (b[at_]?.getD 0 + 1)
    | 4 => b.extract 0 at_
    | 5 => b ++ .mk (Array.replicate (below z 200) (below (next z) 256).toUInt8)
    | 6 => (List.range (below z 9)).foldl (fun b k => setAt b (at_ + k) 0xff) b
    -- The first bytes hold types, counts, and sequence numbers.
    | _ => setAt b (below y 12) (below z 256).toUInt8
  ((List.range (1 + below seed 4)).foldl (fun (b, x) _ => (one x b, next (next x))) (data, next seed)).1

/-- Forge a changed copy of a datagram, or of the first frame written to a stream. -/
private def forge (stream : Bool) (seed : UInt64) (data : ByteArray) : ByteArray :=
  let head := if stream then some 2 else headerSize? (data[0]?.getD 0xff)
  match head with
  | some head =>
    if data.size < head + 16 then change seed data
    else
      let plain := change seed (data.extract (head + 16) data.size)
      let body := FakeCrypto.forgedTag ++ plain
      if stream then .mk #[(body.size / 256).toUInt8, body.size.toUInt8] ++ body
      else data.extract 0 head ++ body
  | none => change seed data

/-- Let peers 1, 2, and 3 talk everywhere for one round. -/
private def talk (n : Network) (round : Nat) : Network :=
  let say (n : Network) (a b : Nat) : Network :=
    n.msg_ a (.sendMessage (address n b).key false (text s!"{a} to {b}: {round}"))
  let n := say (say (say (say n 1 2) 2 1) 1 3) 3 1
  let n := [1, 2, 3].foldl (init := n) fun n i =>
    let n := n.group_ i (.sendMessage (club n i) false (text s!"group {i}: {round}"))
    let n := n.group_ i (.setNick (club n i) (text s!"nick {round}"))
    n.conference_ i (.sendMessage (room n i) false (text s!"conference {i}: {round}"))
  let n := n.msg_ 2 (.sendFile (address n 1).key 0 (some 5000) (Bytes.zero 32) (text "file"))
  let n := n.msg_ 2 (.setTyping (address n 1).key (round % 2 == 0))
  n.run 400

private def join (n : Network) (i : Nat) : Network :=
  let n := match (n.invites.filter (·.1 == i)).back? with
    | some (_, sender, cookie) => n.conference_ i (.join sender cookie)
    | none => n
  match (n.groupInvites.filter (·.1 == i)).back? with
  | some (_, sender, data) => n.group_ i (.accept sender data (text s!"{i}") .empty)
  | none => n

/-- Create a conference and a group for peer 1 and two contacts. -/
private def company (noUdp : Array Nat) : Network :=
  let n := (networkWith noUdp (count := 8)).run 20_000
  let add (n : Network) (a b : Nat) : Network := n.msg_ a (.addContactNoRequest (address n b).key)
  let n := (add (add (add (add n 1 2) 2 1) 1 3) 3 1).run 30000
  let n := (n.conference_ 1 (.create .text)).group_ 1 (.create .closed (text "club") (text "1"))
  [2, 3].foldl (init := n) fun n i =>
    let key := (address n i).key
    let n := (n.conference_ 1 (.invite (room n 1) key)).group_ 1 (.invite (club n 1) key)
    (join (n.run 1000) i).run 3000

private def oversized (n : Network) : List String :=
  match n.user? 1 with
  | some node => node.sizes.filterMap fun s =>
      if s.limit.all (s.count ≤ ·) then none else some s!"{s.name}: {s.count} > {repr s.limit}"
  | none => ["no node"]

private def isOnline (n : Network) (a b : Nat) : Bool :=
  (contactState n a (address n b).key).any (·.isOnline)

private def attack (name : String) (n : Network) (hostile : Nat → Bool) (seed rounds : Nat) :
    List Check :=
  -- Relays use streams. We can't repeat a frame there, because streams number all frames.
  let stream := n.noUdp.contains 1
  let tampered (sender receiver k : Nat) (data : ByteArray) : Array ByteArray :=
    if !hostile sender || receiver != 1 then #[data]
    else
      let x := next (k * 1000003 + seed).toUInt64
      let changed := forge stream (next x) data
      match below x 4 with
      | 0 => #[changed]
      | 1 => if stream then #[data] else #[data, changed, forge false (next (next x)) data]
      | _ => #[data]
  let latency (k : Nat) : Duration := .millis (10 + k * 7919 % 100)
  let start := { n with faults := { tampered, latency := some latency } }
  let (n, over, late) := (List.range rounds).foldl (init := (start, [], 0)) fun (n, over, late) round =>
    let n := talk n round
    -- After a wake-up, the next deadline lies in the future.
    let spins := ((n.user? 1).bind (·.latest)).any (· < n.now)
    (n, over ++ oversized n, if spins then late + 1 else late)
  -- A relay may leave our requests unanswered for as long as the connection to it lasts.
  -- The next one must be fine, but it can take a minute until we try it again.
  let fresh := (n.unplug 1).plugIn 1
  let calm := ({ fresh with faults := {}, events := #[] }).run 75_000
  let calm := talk calm 9999
  let heard (i : Nat) (what : String) : Bool := (calm.eventsOf i).contains what
  [ equal s!"{name}: no size exceeds its limit" over.eraseDups []
  , equal s!"{name}: deadlines stay in the future" late 0
  , holds s!"{name}: the network calms down" (!calm.exhausted)
  , equal s!"{name}: the honest contact stays online" (isOnline calm 1 3, isOnline calm 3 1) (true, true)
  , equal s!"{name}: both still talk"
      (heard 3 "message 1 to 3: 9999", heard 1 "message 3 to 1: 9999") (true, true)
  , equal s!"{name}: both still talk in the group"
      (heard 3 "group message group 1: 9999", heard 1 "group message group 3: 9999") (true, true) ]

def main (args : List String) : IO UInt32 := do
  let runs := ((args[0]?).bind (·.toNat?)).getD 1
  let first := ((args[1]?).bind (·.toNat?)).getD 0
  let direct := company #[]
  let relayed := company #[1]
  let mut checks : List Check :=
    [ holds "everybody is online"
        ([direct, relayed].all fun n => isOnline n 1 2 && isOnline n 1 3) ]
  for seed in [first : first + runs] do
    checks := checks ++ attack s!"hostile contact {seed}" direct (· == 2) seed 25
    checks := checks ++ attack s!"hostile relay {seed}" relayed (· == 0) seed 25
    checks := checks ++ attack s!"hostile strangers {seed}" direct (· ≥ 4) seed 25
  run checks
