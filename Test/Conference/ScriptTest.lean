import Test.Check
import Test.Conference.World

/-!
Random scripts for one conference.

Each run plays a random script on up to nine nodes. Some of them are strangers. Half of the
nodes send their packets in the same order as c-toxcore. Members invite contacts, talk, change
their name and the title, leave, and restart. Nodes vanish and come back, and the network splits.
The others go on meanwhile.

In the end everything works again. All members who are connected through contacts must then see
the same members with their newest names, see the same title, and receive each message once.
-/

open Tox Tox.Crypto Tox.Framework Tox.Conference Test Test.ConferenceWorld

private def isMember (i : Nat) : Script Bool := return (← get).members[i]?.getD false

private def setMember (i : Nat) (inside : Bool) : Script Unit :=
  modify fun r => { r with members := r.members.setIfInBounds i inside }

private def chatOf (r : Run) (i : Nat) : Option (Chat ByteArray) := do
  (← r.nodes[i]?).state.getChat? (← r.id)

private def isConnected (r : Run) (i : Nat) : Bool := (chatOf r i).any (·.isActive)

/-- Check if node `j` is in the member list of node `i`, online or offline. -/
private def knows (r : Run) (i j : Nat) : Bool :=
  (chatOf r i).any fun g => g.peers.any (·.key == keyOf j) || g.offline.any (·.key == keyOf j)

/-- Let a random contact invite node `i`. -/
private def ask (i : Nat) : Script Unit := do
  let r ← get
  let some n := r.nodes[i]? | return
  let hosts := n.lower.contacts.filter fun j => r.members[j]?.getD false && isConnected r j
  let some host := hosts[← pick hosts.size]? | return
  if ← call host (.invite · (keyOf i)) then deliverAll

private def enter (i : Nat) : Script Unit := do
  if ← accept i then setMember i true

/-- Leave the conference. Then we forget which messages we had, like after a restart. -/
private def leave (i : Nat) (permanent : Bool) : Script Unit := do
  if ← call i (.leave · permanent) then
    setMember i false
    modify fun r => { r with nodes := r.nodes.modify i ({ · with heard := #[] }) }

private def step : Script Unit := do
  let i ← pick (← get).nodes.size
  let inside ← isMember i
  match ← pick 30 with
  | 0 | 1 | 2 | 3 | 4 | 5 => if inside then discard <| say i
  | 6 | 7 | 8 =>
    if !inside then
      ask i
      -- Some users accept an invite later.
      if (← pick 2) == 0 then enter i
  | 9 | 10 => if !inside then enter i
  | 11 | 12 => discard <| call i (.setTitle · s!"title {← pick 100}".toUTF8)
  | 13 | 14 => rename i s!"name {← pick 100}"
  | 15 => if inside then leave i ((← pick 4) != 0)
  | 16 | 17 => if isOnline (← get) i then vanish i else setOnline i true
  | 18 =>
    let sides ← pick 512
    let r ← get
    let isWhole := (List.range r.nodes.size).all (r.side · == 0)
    split fun j => if isWhole then sides >>> j % 2 else 0
  | 19 =>
    restart i
    -- The save file doesn't have conferences that aren't connected yet.
    if (chatOf (← get) i).isNone then setMember i false
  | 20 | 21 => wait (5000 + (← pick 90_000))
  | _ => wait (← pick 1000)

/-- The members that can reach member `i` through contacts who are members. -/
private def reachable (r : Run) (i : Nat) : List Nat :=
  let grow (seen : List Nat) : List Nat :=
    (List.range r.nodes.size).filter fun j =>
      (r.members[j]?.getD false) && (seen.contains j || seen.any fun k =>
        (r.nodes[k]?).any (·.lower.contacts.contains j))
  (List.range r.nodes.size).foldl (fun seen _ => grow seen) [i]

/-- Create a conference with all nodes. In this one, only the names of the members change. -/
private def createQuiet : Script Unit := do
  create 0
  discard <| call 0 (.setTitle · "quiet".toUTF8)
  for i in [1:(← get).nodes.size] do
    discard <| call (i - 1) (.invite · (keyOf i))
    deliverAll
    discard <| accept i
    wait 1000

private def script (steps : Nat) (hasQuiet : Bool) : Script Unit := do
  let n := (← get).nodes.size
  deliverAll
  if hasQuiet then createQuiet
  let quiet := (← get).id
  create 0
  setMember 0 true
  discard <| call 0 (.setTitle · "title".toUTF8)
  for i in [1:n] do
    if (← pick 3) != 0 then ask i; enter i; wait (← pick 1500)
  for _ in [0:steps] do step
  split fun _ => 0
  for i in [0:n] do setOnline i true
  -- We remove a silent member after a minute.
  wait 100_000
  -- Invite nodes again if the inviter left too early.
  for _ in [0:n] do
    for i in [0:n] do
      if (← isMember i) && !isConnected (← get) i then ask i; wait 1000
  for i in [0:n] do
    if (← isMember i) && !isConnected (← get) i then leave i true
  -- If a contact entered while we were away, neither of us knows that the other one is a member.
  -- No packet tells us. The user has to invite the contact.
  for i in [0:n] do
    for j in [0:n] do
      let r ← get
      let isContact := (r.nodes[i]?).any (·.lower.contacts.contains j)
      if isContact && isConnected r i && isConnected r j && !knows r i j && !knows r j i then
        discard <| call i (.invite · (keyOf j))
        wait 1000
  wait 50_000
  let mut done : List Nat := []
  for i in [0:n] do
    if !(← isMember i) || done.contains i then continue
    let circle := reachable (← get) i
    done := done ++ circle
    if circle.length < 2 then continue
    let r ← get
    let want := viewOf r i
    for j in circle do
      unless viewOf r j == want do
        fail s!"node {j} sees {viewOf r j}\n  but node {i} sees {want}"
      unless (want.map (·.2)).any (·.contains (j, nameOf r j)) do
        fail s!"node {i} doesn't see node {j} as {nameOf r j}: {want}"
    if (want.map (·.2)).any (·.any fun (j, _) => !r.members[j]?.getD false) then
      fail s!"node {i} sees somebody who left: {want}"
    for j in circle do
      let some message ← say j | fail s!"node {j} can't talk at the end"
      wait 1000
      for k in circle do
        let count := (((← get).nodes[k]?.map (·.heard)).getD #[]).filter (· == message) |>.size
        unless count == 1 do fail s!"node {k} heard the last message of node {j} {count} times"
  let r ← get
  for i in [0:n] do
    let heard := ((r.nodes[i]?.map (·.heard)).getD #[]).toList
    unless heard.eraseDups.length == heard.length do
      fail s!"node {i} heard a message twice: {heard}"
  if quiet.isNone then return
  modify ({ · with id := quiet })
  let r ← get
  let want := some ("quiet", (List.range n).map fun i => (i, nameOf r i))
  for i in [0:n] do
    unless viewOf r i == want do fail s!"node {i} sees {viewOf r i} in the quiet conference"

private def runScript (seed steps : Nat) : Run :=
  let n := 4 + seed % 6
  let random (k : Nat) : Nat := (k * 2654435761 + seed * 40503) / 7 % 100
  -- Make all neighbours contacts and add some random other pairs.
  let known (a b : Nat) : Bool := let (a, b) := pair a b; b == a + 1 || (a != b && random (a * n + b) < 20)
  let start := { newRun n seed known with askFirst := (List.range n).filter fun k => random (99 + k) < 50 }
  ((do connect; script steps (seed % 2 == 0) : Script Unit) start).2

def main (args : List String) : IO UInt32 := do
  let first := ((args[1]?).bind (·.toNat?)).getD 0
  let runs := ((args[0]?).bind (·.toNat?)).getD 24
  let mut checks : List Check := []
  for seed in [first : first + runs] do
    let r := runScript seed 60
    checks := checks ++ [equal s!"conference script {seed}" r.errors.toList []]
  run checks
