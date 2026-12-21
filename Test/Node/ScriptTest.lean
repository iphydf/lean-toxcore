import Test.Check
import Test.Network

/-!
Random scripts for three users who are contacts of each other and share a conference
and a closed group.

The script contains messages, profile changes, removed contacts, contact requests, and
outages. Devices sleep, crash, and restart from the save file. The network also loses,
repeats, delays, and reorders datagrams. Messages must arrive in order and only once. We only get a receipt for
messages that arrived. In the end we repair the network. All users must then see the right
profiles and receive all messages.
-/

open Tox Tox.Framework Tox.Net Tox.Wire Test
open scoped Test.FakeCrypto

private abbrev users : List Nat := [1, 2, 3]

private structure Run where
  net : Network
  random : UInt64
  /-- Number of messages that each user wrote. -/
  written : Array Nat := Array.replicate 4 0
  /-- Messages as (sender, receiver, number), by the ID that a receipt will name. -/
  waiting : Array ((Nat × Nat × UInt32) × Nat) := #[]
  confirmed : Array (Nat × Nat × Nat) := #[]
  /-- Pairs of users where the first one removed the second one. We ignore receipts until
  the second one is offline, because the old session can still confirm messages. -/
  removed : Array (Nat × Nat) := #[]
  heard : Array (Nat × Nat × Nat) := #[]
  heardInGroup : Array (Nat × String) := #[]
  heardInConference : Array (Nat × String) := #[]
  errors : Array String := #[]

private abbrev Script := StateM Run

private def fail (message : String) : Script Unit :=
  modify fun r => { r with errors := r.errors.push message }

/-- Return a random number below `n`. -/
private def pick (n : Nat) : Script Nat := do
  let r ← get
  let x := r.random * 6364136223846793005 + 1442695040888963407
  set { r with random := x }
  return (x >>> 33).toNat % max n 1

private def keyOf (n : Network) (i : Nat) : IdKey := (address n i).key

/-- Record all new messages and receipts, and accept contact requests. -/
private def listen : Script Unit := do
  let r ← get
  let net := r.net
  set { r with net := { net with events := #[] } }
  let user (key : IdKey) : Nat := (users.find? (keyOf net · == key)).getD 0
  for (i, event) in net.events do
    match event with
    | .messaging (.contactMessage key _ text) =>
      let number := ((String.fromUTF8? text).bind (·.toNat?)).getD 0
      modify fun r => { r with heard := r.heard.push (user key, i, number) }
    | .messaging (.contactRequest key _) =>
      modify fun r => { r with net := r.net.msg_ i (.addContactNoRequest key) }
    | .messaging (.contactConnection key none) =>
      modify fun r => { r with removed := r.removed.filter (· != (user key, i)) }
    | .messaging (.readReceipt key id) =>
      let some (_, number) := (← get).waiting.find? (·.1 == (i, user key, id)) | continue
      modify fun r => { r with confirmed := r.confirmed.push (i, user key, number) }
    | .group (.message _ _ _ text _) =>
      modify fun r => { r with heardInGroup := r.heardInGroup.push (i, render text) }
    | .conference (.message _ _ _ text) =>
      modify fun r => { r with heardInConference := r.heardInConference.push (i, render text) }
    | _ => pure ()

private def change (f : Network → Network) : Script Unit := do
  modify fun r => { r with net := f r.net }
  listen

private def wait (ms : Nat) : Script Unit := change (·.run ms)

/-- Send the next message number to a contact. -/
private def say (i j : Nat) : Script Bool := do
  let r ← get
  let number := (r.written[i]?.getD 0) + 1
  let (res, net) := r.net.callMessaging i (.sendMessage (keyOf r.net j) false (text s!"{number}"))
  let some (.ok id) := res | return false
  let waiting := r.waiting.filter fun (message, _) => message != (i, j, id)
  let new := if r.removed.contains (j, i) then #[] else #[((i, j, id), number)]
  set { r with net, written := r.written.modify i (· + 1), waiting := waiting ++ new }
  return true

private def sayToAll (i : Nat) (group : Bool) : Script (Option String) := do
  let r ← get
  let message := s!"{i}: {(r.written[i]?.getD 0) + 1}"
  let (ok, net) :=
    if group then
      let (res, net) := r.net.callGroup i (.sendMessage (club r.net i) false (text message))
      (match res with | some (.ok _) => true | _ => false, net)
    else
      let (res, net) := r.net.callConference i (.sendMessage (room r.net i) false (text message))
      (match res with | some (.ok _) => true | _ => false, net)
  if !ok then return none
  set { r with net, written := r.written.modify i (· + 1) }
  return some message

private def addAll (i : Nat) : Script Unit := do
  for j in users do
    if i != j then change fun n => n.msg_ i (.addContactNoRequest (keyOf n j))

private def ask (i j : Nat) : Script Unit :=
  change fun n => n.msg_ i (.addContact (address n j) (text "hello"))

/-- Let one of two users ask the other if they aren't contacts of each other. -/
private def askIfMissing (i j : Nat) : Script Unit := do
  let n := (← get).net
  let isContact (i j : Nat) : Bool := (contactState n i (keyOf n j)).isSome
  if !isContact i j then ask i j
  else if !isContact j i then ask j i

/-- Be away for a moment, or long enough that the others notice, or that they give up. -/
private def awayTime : Script Nat := do
  match ← pick 8 with
  | 0 | 1 | 2 | 3 | 4 => pick 10_000
  | 5 | 6 => return 40_000 + (← pick 90_000)
  | _ => return 600_000

private def step : Script Unit := do
  let i := 1 + (← pick 3)
  let j := 1 + (i + (← pick 2)) % 3
  match ← pick 26 with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => discard <| say i j
  | 7 | 8 => discard <| sayToAll i true
  | 9 | 10 => discard <| sayToAll i false
  | 11 => let k ← pick 100; change (·.msg_ i (.setName (text s!"name {k}")))
  | 12 => let k ← pick 100; change (·.msg_ i (.setStatusMessage (text s!"status {k}")))
  | 13 => let k ← pick 3; change (·.msg_ i (.setUserStatus (#[.none, .away, .busy][k]?.getD .none)))
  | 14 => let on := (← pick 2) == 0; change fun n => n.msg_ i (.setTyping (keyOf n j) on)
  | 15 =>
    change fun n => n.msg_ i (.deleteContact (keyOf n j))
    modify fun r => { r with
      removed := r.removed.push (i, j)
      waiting := r.waiting.filter fun ((a, b, _), _) => a != j || b != i }
  | 16 => if (← pick 2) == 0 then addAll i else ask i j
  | 17 | 18 =>
    change (·.unplug i)
    wait (← awayTime)
    change (·.plugIn i)
  | 19 =>
    change (·.switchOff i)
    wait (← awayTime)
    change (·.switchOn i)
  | 20 | 21 =>
    change (·.switchOff i)
    wait (← awayTime)
    change fun n => (n.switchOn i).restart i
    -- Message IDs start again. The save file also doesn't contain the conference messages
    -- that we received, so other peers can deliver old ones a second time.
    modify fun r => { r with
      removed := r.removed.filter (·.2 != i)
      waiting := r.waiting.filter fun (message, _) => message.1 != i
      heardInConference := r.heardInConference.filter (·.1 != i) }
  | 22 => wait (10_000 + (← pick 60_000))
  | _ => wait (← pick 1000)

private def profile (n : Network) (i : Nat) :
    Option ByteArray × Option ByteArray × Option Messaging.UserStatus :=
  (n.queryMessaging i .name, n.queryMessaging i .statusMessage, n.queryMessaging i .userStatus)

/-- Check that all users see and hear the others as they should. -/
private def finalChecks : Script Unit := do
  let before := (← get).written
  for i in users do
    for j in users do
      if i == j then continue
      let n := (← get).net
      let seen := (n.queryMessaging i (.contactInfo (keyOf n j))).join
      unless seen.any (·.state.isOnline) do fail s!"user {i} doesn't see user {j} online"
      let view := (seen.map (·.name), seen.map (·.statusMessage), seen.map (·.userStatus))
      unless view == profile n j do
        fail s!"user {i} sees user {j} as {repr (view.1.map render, view.2.1.map render, view.2.2)}"
      change fun n => n.msg_ i (.setTyping (keyOf n j) true)
      unless ← say i j do fail s!"user {i} can't write to user {j} at the end"
  let mut toAll : List (Nat × Bool × String) := []
  for i in users do
    for group in [true, false] do
      match ← sayToAll i group with
      | some message => toAll := (i, group, message) :: toAll
      | none => fail s!"user {i} can't talk in the {if group then "group" else "conference"}"
  wait 5000
  let r ← get
  for ((i, j, _), number) in r.waiting do
    if number > before[i]?.getD 0 then
      unless r.heard.contains (i, j, number) do fail s!"user {j} didn't hear user {i} at the end"
      unless r.confirmed.contains (i, j, number) do fail s!"user {i} got no receipt from user {j}"
  for i in users do
    for j in users do
      if i == j then continue
      let seen := (r.net.queryMessaging i (.contactInfo (keyOf r.net j))).join
      unless seen.any (·.typing) do fail s!"user {i} doesn't see user {j} typing"
    for (j, group, message) in toAll do
      if i != j then
        let heard := if group then r.heardInGroup else r.heardInConference
        unless heard.contains (i, message) do
          fail s!"user {i} didn't hear user {j} in the {if group then "group" else "conference"}"

private def increasing : List Nat → Bool
  | a :: b :: rest => a < b && increasing (b :: rest)
  | _ => true

private def script (steps : Nat) : Script Unit := do
  for _ in [0:steps] do step
  modify fun r => { r with net := { r.net with faults := { latency := r.net.faults.latency } } }
  for (i, j) in [(1, 2), (1, 3), (2, 3)] do askIfMissing i j
  -- Notice outages from the end of the script first.
  wait 60_000
  -- We search less and less often for a contact that is offline for a long time.
  for _ in [0:60] do
    let n := (← get).net
    let isOnline (i j : Nat) : Bool := (contactState n i (keyOf n j)).any (·.isOnline)
    if users.all fun i => users.all fun j => i == j || isOnline i j then break
    wait 10_000
  -- The conference and the group follow the contacts.
  wait 30_000
  finalChecks
  let r ← get
  for i in users do
    for j in users do
      let heard := (r.heard.filter fun (a, b, _) => a == i && b == j).toList.map (·.2.2)
      unless increasing heard do fail s!"user {j} heard user {i} out of order or twice: {heard}"
  for message in r.confirmed do
    unless r.heard.contains message do fail s!"a receipt for {message}, which nobody heard"
  for heard in [r.heardInGroup.toList, r.heardInConference.toList] do
    unless heard.eraseDups.length == heard.length do fail s!"heard twice: {heard}"
  if r.net.exhausted then fail "the network never calms down"

/-- Three contacts with a conference and a closed group. -/
private def company (noUdp : Array Nat) : Network :=
  let n := (networkWith noUdp (count := 8)).run 20_000
  let n := users.foldl (init := n) fun n i =>
    users.foldl (init := n) fun n j =>
      if i == j then n else n.msg_ i (.addContactNoRequest (keyOf n j))
  let n := n.run 30_000
  let n := (n.conference_ 1 (.create .text)).group_ 1 (.create .closed (text "club") (text "1"))
  [2, 3].foldl (init := n) fun n i =>
    let key := keyOf n i
    let n := ((n.conference_ 1 (.invite (room n 1) key)).group_ 1 (.invite (club n 1) key)).run 1000
    let n := match (n.invites.filter (·.1 == i)).back?, (n.groupInvites.filter (·.1 == i)).back? with
      | some (_, inviter, cookie), some (_, sender, data) =>
        (n.conference_ i (.join inviter cookie)).group_ i (.accept sender data (text s!"{i}") .empty)
      | _, _ => n
    n.run 3000

private def runScript (company : Network) (seed steps : Nat) : Run :=
  let random (salt k : Nat) : Nat := (k * 2654435761 + seed * 40503 + salt * 97) / 7 % 100
  let faults : Faults :=
    { lose := fun k => random 1 k < seed % 3 * 5
      repeated := fun k => random 2 k < 3
      reversed := fun k => random 3 k < 10
      latency := if (seed + seed / 4) % 2 == 0 then none
        else some fun k => .millis (10 + 2 * random 4 k) }
  let start : Run :=
    { net := { company with faults, events := #[] }, random := (seed * 7919 + 17).toUInt64 }
  (script steps start).2

def main (args : List String) : IO UInt32 := do
  let runs := ((args[0]?).bind (·.toNat?)).getD 4
  let first := ((args[1]?).bind (·.toNat?)).getD 0
  let steps := ((args[2]?).bind (·.toNat?)).getD 12
  -- Nobody, one, two, or all of them can only use a relay.
  let companies := [#[], #[1], #[1, 2], #[1, 2, 3]].map company
  let mut checks : List Check := []
  for seed in [first : first + runs] do
    let some start := companies[seed % 4]? | continue
    checks := checks ++ [equal s!"node script {seed}" (runScript start seed steps).errors.toList []]
  run checks
