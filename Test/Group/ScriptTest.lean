import Test.Check
import Test.Group.World

/-!
Random scripts for one group.

Each run plays a random script on up to six nodes. They talk, change their
names, the password, and other settings, get other roles, are kicked, leave, and
come back, while the network loses and delays datagrams or splits in two, and nodes
restart or are away for a while. Then the network works again. Soon after, all members must agree on
everything in the group, and a message from each must reach all others once.

Nodes outside the group try to get in with a wrong or an old password. This must never work. No
member may be ready to send its password to somebody who never had it.

A closed group only admits known members. A new member can lose all known members right
after joining. It can't come back then. Also, a member doesn't know that it has an old
password if only a single other member rejects it. Both must stay rare.
-/

open Tox Tox.Framework Tox.Group Test Test.GroupWorld
open scoped Test.FakeCrypto

private structure Run where
  world : World
  group : GId
  random : UInt64
  /-- Nodes that should be in the group. -/
  members : Array Bool
  /-- Nodes that were outside when the founder set the password. Nobody may tell it to them. -/
  outside : List Nat := []
  password : String := ""
  /-- Passwords that the nodes had so far. -/
  known : Array (List ByteArray) := #[]
  /-- Number of the last password, such as "password 1". We never use one again. -/
  passwords : Nat := 0
  /-- Number of messages that each node sent. -/
  sent : Array Nat
  /-- Pairs of members that see each other, in both directions. -/
  met : Array (Nat × Nat) := #[]
  cutOff : List Nat := []
  /-- Number of members that nobody told about a new password. -/
  untold : Nat := 0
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

private def isMember (r : Run) (i : Nat) : Bool := r.members[i]?.getD false

private def nodesOf (r : Run) : List Nat := List.range r.members.size
private def membersOf (r : Run) : List Nat := (nodesOf r).filter (isMember r)

/-- Check if node `i` has accepted node `j`. -/
private def sees (r : Run) (i j : Nat) : Bool :=
  ((r.world.chat? i r.group).bind (·.peer? (r.world.selfKey j r.group))).any (·.confirmed)

private def passwordsOf (r : Run) (i : Nat) : List ByteArray :=
  match r.world.chat? i r.group with
  | some c => (c.shared.map (·.state.password)).toList ++ c.joinPassword.toList
  | none => []

/-- Check that members don't send the password first to somebody who never had it. The founder tells
it to some lost members anyway. -/
private def checkLeaks : Script Unit := do
  let r ← get
  let heard (i : Nat) : List ByteArray := (r.world.events i).toList.filterMap fun
    | .password _ p => some p
    | _ => none
  let known := (nodesOf r).toArray.map fun i =>
    ((r.known[i]?.getD []) ++ passwordsOf r i ++ heard i).eraseDups
  set { r with known }
  for i in nodesOf r do
    let some c := r.world.chat? i r.group | continue
    if !c.hasShared || c.joinPassword.isSome || c.password.isEmpty then continue
    for j in nodesOf r do
      let some p := c.peer? (r.world.selfKey j r.group) | continue
      if c.canSendPassword p && !(known[j]?.getD []).contains c.password
          && !c.isFounderKey p.key && !(c.isFounder && c.timedOut.any (·.peer.key == p.key)) then
        fail s!"node {i} could send the password to node {j}"

private def checkOutside : Script Unit := do
  checkLeaks
  let r ← get
  for i in r.outside do
    if (passwordsOf r i).contains (text r.password) then
      fail s!"node {i} got the password"
      modify fun r => { r with outside := r.outside.erase i }

/-- Check if a node is running. It can still be without a network. -/
private def isOnline (r : Run) (i : Nat) : Bool := r.world.nodes[i]?.any (·.online)

private def call (i : Nat) (op : GId → Group.Op ByteArray (Except GroupError α)) :
    Script (Option (Except GroupError α)) := do
  let r ← get
  if !isOnline r i then return none
  let (world, result) := r.world.call i (op r.group)
  set { r with world }
  return result

/-- Enter the new password for rejected members, and for members of an open group that
lost everybody who has it. At the end, also do that in a closed group. -/
private def enterPasswords (atEnd : Bool := false) : Script Unit := do
  let r ← get
  let chat (i : Nat) := (r.world.chat? i r.group).filter fun _ => isMember r i
  let current (i : Nat) : Bool := (passwordsOf r i).contains (text r.password)
  let isOpen := (chat 0).any (·.isOpen)
  for i in [0:r.members.size] do
    let some c := chat i | continue
    let others := (List.range r.members.size).filter fun j => sees r i j && sees r j i
    let lost := !current i && !others.any current
    if atEnd && lost && c.hasShared && c.state != .disconnected then
      modify fun r => { r with untold := r.untold + 1 }
    if c.state == .disconnected || ((isOpen || atEnd) && lost) then
      discard <| call i (.rejoin · c.nick (text r.password))

private def wait (ms : Nat) : Script Unit := do
  modify fun r =>
    let r := { r with world := r.world.run ms }
    let nodes := membersOf r
    let new := (nodes.flatMap fun i => nodes.map (i, ·)).filter fun (i, j) =>
      sees r i j && sees r j i && !r.met.contains (i, j)
    { r with met := r.met ++ new }
  checkOutside
  enterPasswords

/-- Say the next numbered message of node `i`, such as "2:7". -/
private def say (i : Nat) : Script Bool := do
  let k := (← get).sent[i]?.getD 0
  match ← call i (.sendMessage · false (text s!"{i}:{k}")) with
  | some (.ok _) =>
    modify fun r => { r with sent := r.sent.modify i (· + 1) }
    return true
  | _ => return false

/-- Let node `i` accept an invite from a member. Returns `false` if nobody can invite it. -/
private def accept (i : Nat) (password : String) : Script Bool := do
  let r ← get
  let present (j : Nat) : Bool := isOnline r j && !r.world.unplugged.contains j
  let inviters := (membersOf r).filter fun j =>
    j != i && present i && present j && (r.world.chat? j r.group).any (·.state == .connected)
  let some inviter := inviters[← pick inviters.length]? | return false
  -- Leave the disconnected group first after a kick.
  if (r.world.chat? i r.group).isSome then
    discard <| call i (.leave · .empty)
  modify fun r => { r with world := r.world.inviteAndAccept r.group inviter i s!"nick {i}" password }
  return ((← get).world.chat? i r.group).isSome

/-- Bring node `i` into the group. -/
private def join (i : Nat) : Script Unit := do
  if ← accept i (← get).password then
    modify fun r =>
      { r with members := setAt r.members i true, outside := r.outside.erase i }

/-- Let node `i` try to get in with a wrong, an old, or no password. -/
private def knock (i : Nat) : Script Unit := do
  let r ← get
  let number ← pick (r.passwords + 1)
  let password := if (← pick 4) == 0 then "" else s!"password {number}"
  -- Members that were away can still have an old password or none. They let the node in.
  let accepted := (membersOf r).flatMap (passwordsOf r)
  if accepted.any fun p => p.isEmpty || (text password :: passwordsOf r i).contains p then return
  let nick := text s!"nick {i}"
  match ← pick 3 with
  | 0 => discard <| accept i password
  | 1 => discard <| call i (.join · nick (text password))
  | _ => discard <| call i (.rejoin · nick (text password))

private def remove (i : Nat) : Script Unit :=
  modify fun r =>
    { r with
      members := setAt r.members i false
      met := r.met.filter fun (a, b) => a != i && b != i }

/-- Bring a node back that is away. Put other nodes to sleep or unplug them. -/
private def leaveOrReturn (i : Nat) : Script Unit := do
  let r ← get
  let sleep := (← pick 2) == 0
  let world :=
    if !isOnline r i then r.world.setOnline i true
    else if r.world.unplugged.contains i then
      { r.world with unplugged := r.world.unplugged.erase i }
    else if sleep then r.world.setOnline i false
    else { r.world with unplugged := i :: r.world.unplugged }
  set { r with world }

/-- Split the network in two, or make it whole again. -/
private def splitOrJoin : Script Unit := do
  let n ← pick 64
  modify fun r =>
    let isSplit := (nodesOf r).any (r.world.part · != 0)
    { r with world := { r.world with part := if isSplit then fun _ => 0 else (n >>> · % 2) } }

private def findAnnounce (i j : Nat) : Script Unit :=
  modify fun r => { r with world := r.world.findAnnounce r.group i j }

/-- Set a new password or remove it. -/
private def setPassword (protect : Bool) : Script Unit := do
  let passwords := (← get).passwords + 1
  let password := if protect then s!"password {passwords}" else ""
  let others := (nodesOf (← get)).filter (!isMember (← get) ·)
  -- Without a password, nodes that still try to get in would succeed.
  if !protect then
    for i in others do discard <| call i (.leave · .empty)
  if let some (.ok _) ← call 0 (.setPassword · (text password)) then
    modify fun r =>
      -- The founder can miss that somebody was kicked.
      let remembers (i : Nat) : Bool :=
        (r.world.chat? 0 r.group).any (·.isRemembered (r.world.selfKey i r.group))
      let outside := if protect then others.filter fun i => !sees r 0 i && !remembers i else []
      { r with password, passwords, outside }

private def step : Script Unit := do
  let n := (← get).members.size
  let i ← pick n
  let j ← pick n
  let key := (← get).world.selfKey j (← get).group
  match ← pick 36 with
  | 0 | 1 | 2 | 3 | 4 | 5 => if isMember (← get) i then discard <| say i
  | 6 => discard <| call i (.setNick · (text s!"nick {← pick 100}"))
  | 7 => discard <| call i (.setStatus · (if (← pick 2) == 0 then .away else .busy))
  | 8 => discard <| call i (.setTopic · (text s!"topic {← pick 100}"))
  | 9 => discard <| call 0 (.setTopicLock · ((← pick 2) == 0))
  | 10 => discard <| call 0 (.setPeerLimit · (20 + (← pick 20)).toUInt16)
  | 11 => discard <| call 0 (.setPrivacy · (if (← pick 2) == 0 then .open_ else .closed))
  | 12 | 13 =>
    let role : Role := match ← pick 3 with | 0 => .moderator | 1 => .observer | _ => .user
    discard <| call (if (← pick 2) == 0 then 0 else i) (.setRole · key role)
  | 14 =>
    if j != 0 && (← pick 2) == 0 then
      if let some (.ok _) ← call (if (← pick 2) == 0 then 0 else i) (.kick · key) then
        -- A node that was offline hears of the kick only when it comes back.
        remove j
  | 15 =>
    if i != 0 && (← pick 2) == 0 && isMember (← get) i then
      if (← call i (.leave · (text "bye"))).isSome then remove i
  | 16 => if !isMember (← get) i then join i
  | 17 => setPassword ((← pick 3) != 0)
  | 18 => modify fun r => { r with world := r.world.restart i }
  | 19 | 20 | 21 => leaveOrReturn i
  | 22 | 23 | 24 => if !isMember (← get) i then knock i
  | 25 | 26 | 27 => findAnnounce i j
  | 28 => splitOrJoin
  -- Sometimes wait until the others notice that a member is away.
  | 29 | 30 => wait ((if (← pick 3) == 0 then 70000 else 5000) + (← pick 20000))
  | _ => wait (← pick 1500)

/-- The group as seen by one member. We sort the members by node number. -/
private structure View where
  name : String
  topic : String
  settings : UInt16 × Privacy × Bool × Voice
  members : List (Option (String × Role × Status))
  deriving BEq, Repr

private def viewOf (r : Run) (i : Nat) : Option View := do
  let node ← r.world.nodes[i]?
  let chat ← node.state.chats.get? r.group
  let str (b : ByteArray) := (String.fromUTF8? b).getD "?"
  let seen (j : Nat) : Option (String × Role × Status) :=
    if j == i then some (str chat.nick, chat.role, chat.status)
    else ((chat.peer? (r.world.selfKey j r.group)).filter (·.confirmed)).map fun p =>
      (str p.nick, p.role, p.status)
  let shared ← chat.shared
  some
    { name := str shared.state.name, topic := str chat.topicBytes
      settings := (shared.state.maxPeers, shared.state.privacy, chat.topicLocked, shared.state.voice)
      members := (nodesOf r).map seen }

/-- Get the numbers of all messages from node `j` to node `i`. -/
private def heard (r : Run) (i j : Nat) : List Nat :=
  ((r.world.events i).filterMap fun
    | .message _ _ _ t _ =>
      match (String.fromUTF8? t).map (·.splitOn ":") with
      | some [from_, k] => if from_.toNat? == some j then k.toNat? else none
      | _ => none
    | _ => none).toList

private def increasing : List Nat → Bool
  | a :: b :: rest => a < b && increasing (b :: rest)
  | _ => true

/-- Members that have a path to the founder through others who have met. -/
private def reachable (r : Run) : List Nat :=
  let nodes := List.range r.members.size
  nodes.foldl (init := [0]) fun inside _ =>
    nodes.filter fun i => inside.contains i || inside.any fun j => r.met.contains (i, j)

private def script (steps : Nat) : Script Unit := do
  let n := (← get).members.size
  if (← pick 2) == 0 then setPassword true
  for i in [1:n - 1] do
    join i
    wait (← pick 4000)
  for _ in [0:steps] do
    step
    checkOutside
  -- Repair the network and wait until timed out members can come back.
  modify fun r =>
    let nodes := r.world.nodes.map ({ · with online := true })
    { r with world := { r.world with
        nodes, unplugged := [], part := fun _ => 0
        lost := fun _ => false, delayed := fun _ => false } }
  -- It can take 10 minutes to find a member who says that a password is old.
  for _ in [0:12] do wait 60_000
  enterPasswords (atEnd := true)
  for i in (nodesOf (← get)).filter (!isMember (← get) ·) do knock i
  wait 1000
  -- Members of open groups also find each other through announcements.
  for i in [0:n] do
    for j in [0:n] do findAnnounce i j
  -- In closed groups, it can take 10 minutes to find a lost member.
  for _ in [0:11] do wait 60_000
  let r ← get
  let inside := reachable r
  let cutOff := (membersOf r).filter (!inside.contains ·)
  set { r with cutOff, members := (Array.range n).map inside.contains }
  -- Allow all members to talk.
  discard <| call 0 (.setVoice · .all)
  for i in inside do
    if ((← get).world.chat? i (← get).group).any (·.role == .observer) then
      discard <| call 0 (.setRole · ((← get).world.selfKey i (← get).group) .user)
  wait 60_000
  let r ← get
  let want := viewOf r 0
  for i in inside do
    let view := viewOf r i
    unless view == want && view.isSome do
      fail s!"node {i} sees {repr view}\n  but node 0 sees {repr want}"
  let mut last : Array (Option Nat) := Array.replicate n none
  for i in inside do
    let k := (← get).sent[i]?.getD 0
    if ← say i then last := setAt last i (some k)
    -- A founder can't send after a restart while it is alone.
    else if inside.length > 1 then fail s!"node {i} can't send at the end"
  wait 30_000
  let r ← get
  for i in inside do
    for j in inside do
      if i != j then
        let ks := heard r i j
        unless increasing ks do fail s!"node {i} heard node {j} out of order or twice: {ks}"
        if let some (some k) := last[j]? then
          unless ks.contains k do fail s!"node {i} missed the last message of node {j}"
  for i in inside do
    for j in r.outside do
      if sees r i j then fail s!"node {i} let node {j} in"
  unless r.world.healthy do fail "broken timers, indices, or sizes"

private def runScript (seed steps : Nat) : Run :=
  let n := 4 + seed % 3
  let (world, group) := (World.new n (relays := seed % 2 == 0)).createGroup 0 .closed "Group" "nick 0"
  let random (salt k : Nat) : Nat := (k * 2654435761 + seed * 40503 + salt * 97) / 7 % 100
  let start : Run :=
    { world := { world with
        lost := fun k => random 1 k < seed % 4 * 5
        delayed := fun k => random 2 k < 10
        latency := if seed % 4 < 2 then none else some fun k => .millis (10 + 3 * random 3 k) }
      group
      random := (seed * 7919 + 17).toUInt64
      members := setAt (Array.replicate n false) 0 true
      sent := Array.replicate n 0 }
  (script steps start).2

def main (args : List String) : IO UInt32 := do
  let first := ((args[1]?).bind (·.toNat?)).getD 0
  let runs := ((args[0]?).bind (·.toNat?)).getD 20
  let mut checks : List Check := []
  let mut cutOff := 0
  let mut untold := 0
  for seed in [first : first + runs] do
    let r := runScript seed 40
    checks := checks ++ [equal s!"group script {seed}" r.errors.toList []]
    cutOff := cutOff + r.cutOff.length
    untold := untold + r.untold
  run <| checks ++
    [holds s!"{cutOff} members cut off and {untold} without the new password in {runs} runs"
      ((cutOff + untold) * 25 ≤ runs + 25)]
