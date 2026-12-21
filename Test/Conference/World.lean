import Std.Data.TreeMap
import Test.FakeCrypto
import Tox.Conference.Layer

/-!
Simulated network of `Conference` layers for tests.

Packets from one node to another arrive in order, but we mix packets from different nodes. A
test can take nodes offline, restart them and split the network. If a node vanishes, its sessions
end after 32 seconds. All packets in this time are lost.
-/

namespace Test.ConferenceWorld

open Tox Tox.Crypto Tox.Framework Tox.Conference
open scoped Test.FakeCrypto

local instance : Ord (Nat × Nat) := lexOrd

abbrev Sec := FakeCrypto.Secret
abbrev IdKey := PublicKey ByteArray .identity
abbrev Below := Conference.Below ByteArray
abbrev CState := Conference.State ByteArray

def cLayer : Layer ByteArray Sec (Conference.interface ByteArray) Below CState
    (Conference.Saved ByteArray) :=
  Conference.layer ByteArray Sec

def keyOf (i : Nat) : IdKey :=
  ((FakeCrypto.entropyOfNat (5000 + i)).secretKey (role := .identity)).1.publicKey

def nodeIdOf (i : Nat) : PublicKey ByteArray .node :=
  ((FakeCrypto.entropyOfNat (6000 + i)).secretKey (role := .node)).1.publicKey

/-- The layers below the conferences of one node. -/
structure Lower where
  self : Nat
  peerCount : Nat
  contacts : Array Nat
  /-- The epoch of each established session. -/
  up : Std.TreeMap Nat Nat := {}
  refs : Std.TreeMap Nat Nat := {}
  /-- Events for other nodes. -/
  out : Array (Nat × Below.Event) := #[]
  /-- Peers that we closed the session with. -/
  closed : Array Nat := #[]

def Lower.index? (w : Lower) (key : IdKey) : Option Nat :=
  (List.range w.peerCount).find? (keyOf · == key)

def infoOf (peer epoch : Nat) : Session.SessionInfo ByteArray :=
  { epoch := ⟨epoch⟩, handshake := .classic, node := nodeIdOf peer, lastRoute := .udp }

private def Lower.send (w : Lower) (key : IdKey) (event : Session.Epoch → Below.Event) :
    Except Session.Refused UInt32 × Lower :=
  match w.index? key with
  | some i =>
    match w.up[i]? with
    | some epoch => (.ok 1, { w with out := w.out.push (i, event ⟨epoch⟩) })
    | none => (.error .notEstablished, w)
  | none => (.error .unknown, w)

def runLower {γ : Type} (op : Below.Op γ) (w : Lower) (ctx : StepCtx ByteArray Sec) :
    γ × Lower × StepCtx ByteArray Sec :=
  let self := keyOf w.self
  match op with
  | .inl (.use _ key _) =>
    let i := (w.index? key).getD 0
    ( { session := w.up[i]?.map (infoOf i), dataReady := true }
    , { w with refs := w.refs.insert i (w.refs[i]?.getD 0 + 1) }, ctx )
  | .inl (.release _ key) =>
    let i := (w.index? key).getD 0
    let left := w.refs[i]?.getD 0 - 1
    let w := { w with refs := if left == 0 then w.refs.erase i else w.refs.insert i left }
    match w.up[i]? with
    | some epoch =>
      if left == 0 && !w.contacts.contains i then
        (true, { w with
          up := w.up.erase i
          closed := w.closed.push i
          out := w.out.push (i, .inl (.down self ⟨epoch⟩)) }, ctx)
      else (false, w, ctx)
    | none => (false, w, ctx)
  | .inl (.send key _ type payload) =>
    let (res, w) := w.send key fun epoch => .inl (.reliable self epoch type payload)
    (res, w, ctx)
  | .inl (.sendUnreliable key type payload) =>
    let (res, w) := w.send key fun epoch => .inl (.unreliable self epoch type payload)
    (res.map fun _ => (), w, ctx)
  | .inl (.window _) => (64, w, ctx)
  | .inl (.nodeId key) => ((w.index? key).map nodeIdOf, w, ctx)
  | .inl (.addr _) => (none, w, ctx)
  | .inl .selfKeys => ((self, nodeIdOf w.self), w, ctx)
  | .inl .selfConnection => (some .udp, w, ctx)
  | .inl (.sendData ..) => (.error .notReady, w, ctx)
  | .inr .selfId => (self, w, ctx)
  | .inr .onlineContacts => ((w.contacts.filter w.up.contains).map keyOf, w, ctx)
  | .inr (.isContactOnline key) =>
    ((w.index? key).any fun i => w.contacts.contains i && w.up.contains i, w, ctx)
  | .inr (.contactAddr _) => (none, w, ctx)
  | .inr (.sendContactPacket key type data) =>
    if !(w.index? key).any w.contacts.contains then (.error .unknownContact, w, ctx)
    else
      let (res, w) := w.send key fun _ => .inr (.internal (.contactPacket self type data))
      (match res with | .ok _ => .ok () | .error _ => .error .offline, w, ctx)

structure Node where
  state : CState
  lower : Lower
  online : Bool := true
  invites : Array (IdKey × ByteArray) := #[]
  /-- New messages. We clear these when the node restarts or leaves. -/
  heard : Array String := #[]

structure Run where
  nodes : Array Node
  /-- Undelivered packets by sender and receiver. -/
  queues : Std.TreeMap (Nat × Nat) (Array Below.Event) := {}
  /-- Pairs of nodes, lower number first, that have a session. -/
  links : Std.TreeMap (Nat × Nat) Nat := {}
  /-- Vanished nodes. We end their sessions at this time. -/
  vanished : List (Nat × Time) := []
  /-- The side of each node in a split network. -/
  side : Nat → Nat := fun _ => 0
  /-- These nodes send a peer query before `dataOnline`, like c-toxcore. -/
  askFirst : List Nat := []
  epoch : Nat := 1
  now : Time := Time.ofSeconds 1000
  steps : Nat := 0
  random : UInt64
  id : Option Conference.Id := none
  members : Array Bool
  sent : Array Nat
  errors : Array String := #[]

abbrev Script := StateM Run

def fail (message : String) : Script Unit :=
  modify fun r => { r with errors := r.errors.push message }

/-- Return a random number below `n`. -/
def pick (n : Nat) : Script Nat := do
  let r ← get
  let x := r.random * 6364136223846793005 + 1442695040888963407
  set { r with random := x }
  return (x >>> 33).toNat % max n 1

private def enqueue (src dst : Nat) (events : Array Below.Event) : Script Unit :=
  modify fun r =>
    { r with queues := r.queues.insert (src, dst) (r.queues[(src, dst)]?.getD #[] ++ events) }

def pair (a b : Nat) : Nat × Nat := (min a b, max a b)

/-- Start a session between contacts and between nodes that both asked for one. -/
def connect : Script Unit := do
  let r ← get
  for a in [0:r.nodes.size] do
    for b in [a + 1:r.nodes.size] do
      let (some na, some nb) := (r.nodes[a]?, r.nodes[b]?) | continue
      let contacts := na.lower.contacts.contains b
      let wanted := contacts || (na.lower.refs.contains b && nb.lower.refs.contains a)
      if na.online && nb.online && r.side a == r.side b && wanted
          && !(← get).links.contains (a, b) then
        let epoch := (← get).epoch
        modify fun r => { r with links := r.links.insert (a, b) epoch, epoch := epoch + 1 }
        let up (peer : Nat) : Array Below.Event :=
          #[.inl (.up (keyOf peer) (infoOf peer epoch))]
            ++ if contacts then #[.inr (.client (.contactConnection (keyOf peer) (some .udp)))] else #[]
        enqueue a b (up a)
        enqueue b a (up b)

private def clockOf (r : Run) : Clock :=
  ⟨r.now, UnixTime.ofSeconds (1_700_000_000 + r.now.toSeconds)⟩

/-- Swap each `dataOnline` with a peer query to the same node that follows it. -/
private def queriesFirst (out : Array (Nat × Below.Event)) : Array (Nat × Below.Event) :=
  let kindOf : Below.Event → Option (UInt8 × ByteArray)
    | .inl (.reliable _ _ kind payload) => some (kind, payload)
    | _ => none
  let isQuery (e : Below.Event) : Bool := (kindOf e).any fun (kind, payload) =>
    kind == dataDirect && payload[2]? == some directPeerQuery
  let isOnline (e : Below.Event) : Bool := (kindOf e).any (·.1 == dataOnline)
  out.foldl (init := #[]) fun acc (to, e) =>
    match acc.back? with
    | some (to', before) =>
      if to == to' && isQuery e && isOnline before then (acc.pop.push (to, e)).push (to, before)
      else acc.push (to, e)
    | none => acc.push (to, e)

/-- Run a handler on node `i` and collect the sent packets. -/
def runOn (i : Nat) (h : Handler ByteArray Sec Below (Conference.Event ByteArray) CState α) :
    Script (Option α) := do
  let r ← get
  let some n := r.nodes[i]? | return none
  let ctx : StepCtx ByteArray Sec :=
    { clock := clockOf r, entropy := FakeCrypto.entropyOfNat (100_000 + r.steps), keys := .empty }
  let (a, state, lower, ctx, events) :=
    Handler.run runLower h n.state { n.lower with out := #[], closed := #[] } ctx
  for message in errors ctx do fail s!"node {i}: {message}"
  let mut invites := n.invites
  let mut heard := n.heard
  for event in events do
    match event with
    | .invite contact _ cookie => invites := invites.push (contact, cookie)
    | .message id _ _ t =>
      if r.id != some id then fail s!"node {i} heard a message in the wrong conference"
      heard := heard.push ((String.fromUTF8? t).getD "?")
    | _ => pure ()
  let links := lower.closed.foldl (fun l j => l.erase (pair i j)) r.links
  set { r with
    nodes := r.nodes.setIfInBounds i { n with state, lower, invites, heard }
    links, steps := r.steps + 1 }
  for (j, event) in if r.askFirst.contains i then queriesFirst lower.out else lower.out do
    enqueue i j #[event]
  unless state.chats.indexValid && (cLayer.sizes state).all (fun s => s.limit.all (s.count ≤ ·)) do
    fail s!"node {i}: broken timers or sizes"
  connect
  return some a

/-- Deliver one packet to node `dst`. A packet of an old session is lost. -/
private def deliver (src dst : Nat) (event : Below.Event) : Script Unit := do
  let some n := (← get).nodes[dst]? | return
  let setUp (up : Std.TreeMap Nat Nat) : Script Unit :=
    modify fun r => { r with nodes := r.nodes.modify dst fun n => { n with lower := { n.lower with up } } }
  let current := n.lower.up[src]?
  let ok ← match event with
    | .inl (.up _ info) => do setUp (n.lower.up.insert src info.epoch.value); pure true
    | .inl (.down _ epoch) =>
      if current == some epoch.value then setUp (n.lower.up.erase src); pure true else pure false
    | .inl (.reliable _ epoch ..) | .inl (.unreliable _ epoch ..) => pure (current == some epoch.value)
    | _ => pure (current.isSome || (event matches .inr (.client (.contactConnection _ none))))
  if ok then discard <| runOn dst (cLayer.handleEvent event)

/-- Deliver the packets from `src` to `dst` that are on the way. -/
def deliverFrom (src dst : Nat) : Script Unit := do
  let queue := (← get).queues[(src, dst)]?.getD #[]
  modify fun r => { r with queues := r.queues.erase (src, dst) }
  for event in queue do deliver src dst event

/-- Check if a packet has to wait because one of the two nodes can't be reached. -/
private def isHeld (r : Run) (src dst : Nat) (event : Below.Event) : Bool :=
  let isPacket := event matches
    .inl (.reliable ..) | .inl (.unreliable ..) | .inr (.internal (.contactPacket ..))
  isPacket && r.vanished.any fun (i, _) => i == src || i == dst

/-- Deliver all packets, taking the pairs of nodes in random order. -/
def deliverAll : (fuel : Nat := 20000) → Script Unit
  | 0 => fail "the packets never stop"
  | fuel + 1 => do
    let r ← get
    let waiting := r.queues.toArray.filter fun ((src, dst), queue) =>
      queue[0]?.any (!isHeld r src dst ·)
    let some ((src, dst), queue) := waiting[← pick waiting.size]? | return
    let some event := queue[0]? | return
    modify fun r => { r with queues := r.queues.insert (src, dst) (queue.extract 1 queue.size) }
    deliver src dst event
    deliverAll fuel

/-- End the sessions of these pairs of nodes. Packets that are on the way get lost. -/
private def breakLinks (cut : Nat → Nat → Bool) : Script Unit := do
  for ((a, b), epoch) in (← get).links.toArray do
    if !cut a b then continue
    modify fun r => { r with
      links := r.links.erase (a, b)
      queues := (r.queues.erase (a, b)).erase (b, a) }
    let contacts := ((← get).nodes[a]?).any (·.lower.contacts.contains b)
    let down (peer : Nat) : Array Below.Event :=
      #[.inl (.down (keyOf peer) ⟨epoch⟩)]
        ++ if contacts then #[.inr (.client (.contactConnection (keyOf peer) none))] else #[]
    enqueue a b (down a)
    enqueue b a (down b)

/-- Take a node offline or bring it back. All others notice at once. -/
def setOnline (i : Nat) (online : Bool) : Script Unit := do
  modify fun r => { r with
    nodes := r.nodes.modify i ({ · with online })
    vanished := r.vanished.filter (·.1 != i) }
  if !online then breakLinks fun a b => a == i || b == i
  connect

/-- Nobody can reach node `i` any more. Its sessions end after 32 seconds. If it comes back
earlier, all packets still arrive. -/
def vanish (i : Nat) : Script Unit :=
  modify fun r => { r with vanished := (i, r.now + Duration.seconds 32) :: r.vanished }

/-- Pass time, firing each timer when it is due. -/
def wait (ms : Nat) : Script Unit := do
  let stop := (← get).now + Duration.millis ms
  for _ in [0:5000] do
    deliverAll
    let r ← get
    let next := r.nodes.foldl (fun t n => Time.earliest t (cLayer.latest n.state)) none
    let next := r.vanished.foldl (fun t (_, ends) => Time.earliest t (some ends)) next
    match next with
    | some t =>
      if t > stop then break
      modify fun r => { r with now := Time.max r.now t }
      for (i, ends) in r.vanished do
        if ends ≤ (← get).now then setOnline i false
      for i in [0:r.nodes.size] do
        if ((← get).nodes[i]?.bind (cLayer.latest ·.state)).any (· ≤ (← get).now) then
          discard <| runOn i cLayer.handleTimer
    | none => break
  modify fun r => { r with now := stop }

def call (i : Nat) (op : Conference.Id → Conference.ClientOp ByteArray (Except ConferenceError α)) :
    Script Bool := do
  let some id := (← get).id | return false
  let res ← runOn i (Handler.quiet (cLayer.call (.inl (op id))))
  return match res with | some (.ok _) => true | _ => false

/-- Create the conference of this test on node `i`. -/
def create (i : Nat) : Script Unit := do
  let created ← runOn i (Handler.quiet (cLayer.call (.inl (.create .text))))
  modify fun r => { r with id := match created with | some (.ok id) => some id | _ => none }

/-- Accept the newest invite on node `i`. -/
def accept (i : Nat) : Script Bool := do
  let some (contact, cookie) := ((← get).nodes[i]?.map (·.invites)).bind (·.back?) | return false
  let res ← runOn i (Handler.quiet (cLayer.call (.inl (.join contact cookie))))
  return res matches some (.ok _)

def rename (i : Nat) (name : String) : Script Unit := do
  discard <| runOn i (Handler.quiet (cLayer.call (.inr (.setName name.toUTF8))))

/-- Split the network. Give all nodes the same side to repair it. -/
def split (side : Nat → Nat) : Script Unit := do
  modify ({ · with side })
  breakLinks fun a b => side a != side b
  connect

/-- Start node `i` with these saved conferences. -/
private def startNode (r : Run) (i : Nat) (name : ByteArray) (contacts : Array Nat)
    (saved : Conference.Saved ByteArray := {}) : Node :=
  let lower : Lower := { self := i, peerCount := r.members.size, contacts }
  let ctx : StepCtx ByteArray Sec :=
    { clock := clockOf r, entropy := FakeCrypto.entropyOfNat (r.steps * 100 + i), keys := .empty }
  let (state, _, lower, _, _) :=
    Handler.run runLower (Conference.init (keyOf i) (nodeIdOf i) name saved) () lower ctx
  { state, lower }

/-- Check if others can reach node `i`. -/
def isOnline (r : Run) (i : Nat) : Bool :=
  r.nodes[i]?.any (·.online) && !r.vanished.any (·.1 == i)

/-- Stop node `i`. The others get what it says before that. -/
def stop (i : Nat) : Script Unit := do
  discard <| runOn i (Handler.quiet cLayer.stop)
  deliverAll

/-- Save and restart node `i`. If it had vanished, it stays offline. -/
def restart (i : Nat) : Script Unit := do
  let wasOnline := isOnline (← get) i
  setOnline i false
  let r ← get
  let some n := r.nodes[i]? | return
  let saved := cLayer.save n.state (clockOf r).unix
  -- The order of saved conferences doesn't matter.
  let saved := { saved with chats := saved.chats.reverse }
  let started := startNode r i n.state.selfName n.lower.contacts saved
  set { r with
    nodes := r.nodes.setIfInBounds i
      { n with state := started.state, lower := started.lower, heard := #[] }
    steps := r.steps + 1
    queues := (List.range r.nodes.size).foldl (fun q j => q.erase (j, i)) r.queues }
  if wasOnline then setOnline i true

/-- Say the next numbered message of node `i`, such as "2:7". -/
def say (i : Nat) : Script (Option String) := do
  let message := s!"{i}:{(← get).sent[i]?.getD 0}"
  if ← call i (.sendMessage · false message.toUTF8) then
    modify fun r => { r with sent := r.sent.modify i (· + 1) }
    return some message
  return none

/-- Get the title and the names of all members on node `i`. -/
def viewOf (r : Run) (i : Nat) : Option (String × List (Nat × String)) := do
  let n ← r.nodes[i]?
  let chat ← n.state.getChat? (← r.id)
  let str (b : ByteArray) := (String.fromUTF8? b).getD "?"
  let members := chat.peers.toList.filterMap fun p =>
    (n.lower.index? p.key).map fun j => (j, str p.name)
  some (str chat.title, members.mergeSort fun a b => a.1 ≤ b.1)

def nameOf (r : Run) (i : Nat) : String :=
  ((r.nodes[i]?.map (·.state.selfName)).bind String.fromUTF8?).getD "?"

/-- Nodes with the names "name 0" to "name n - 1". -/
def newRun (n seed : Nat) (known : Nat → Nat → Bool) : Run :=
  let r : Run :=
    { nodes := #[], random := (seed * 7919 + 17).toUInt64
      members := Array.replicate n false, sent := Array.replicate n 0, steps := seed }
  let nodes := (Array.range n).map fun i =>
    startNode r i s!"name {i}".toUTF8 ((Array.range n).filter fun j => j != i && known i j)
  { r with nodes, steps := 0 }

end Test.ConferenceWorld
