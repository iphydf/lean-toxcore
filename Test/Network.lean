import Test.FakeCrypto
import Tox.Node.Bootstrap
import Tox.Node.Node
import Tox.Node.Save

/-!
Deterministic simulated network of full nodes and bootstrap nodes for tests. Time
jumps from one `latest` deadline to the next. A test can make the network lose,
repeat, and reorder datagrams, and switch peers off.
-/

namespace Test

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire
open scoped Test.FakeCrypto

abbrev Sec := FakeCrypto.Secret
abbrev FullNode := Node ByteArray Sec
abbrev BootNode := Node.Bootstrap ByteArray Sec
abbrev IdKey := PublicKey ByteArray .identity
abbrev ToxAddr := Messaging.Address ByteArray

/-- Network participant: a standalone bootstrap node (optionally hosting a TCP
relay) or a full user node. -/
inductive Participant where
  | plain (node : BootNode) (hasRelay : Bool)
  | user (node : FullNode)

def text (s : String) : ByteArray := s.toUTF8

def render (data : ByteArray) : String :=
  (String.fromUTF8? data).getD (toHex data)

def renderRoute : Option Transport → String
  | none => "none"
  | some .udp => "udp"
  | some .tcp => "tcp"

def describe : Api.Event ByteArray → String
  | .messaging (.selfConnection r) => s!"self {renderRoute r}"
  | .messaging (.contactRequest _ message) => s!"request {render message}"
  | .messaging (.contactConnection _ r) => s!"conn {renderRoute r}"
  | .messaging (.contactName _ name) => s!"name {render name}"
  | .messaging (.contactStatusMessage _ message) => s!"status message {render message}"
  | .messaging (.contactStatus _ status) => s!"status {status.toUInt8}"
  | .messaging (.contactTyping _ typing) => s!"typing {typing}"
  | .messaging (.contactMessage _ action message) =>
    s!"{if action then "action" else "message"} {render message}"
  | .messaging (.readReceipt _ id) => s!"receipt {id}"
  | .messaging (.fileOffer _ file _ _ _ _) => s!"file offer {file.id}"
  | .messaging (.fileControl ..) => "file control"
  | .messaging (.fileData _ file position data) => s!"file data {file.id} {position} {data.size}"
  | .messaging (.fileChunkRequest _ file position length) =>
    s!"file chunk {file.id} {position} {length}"
  | .messaging (.contactReliable _ data) => s!"reliable {data.toList}"
  | .messaging (.contactUnreliable _ data) => s!"unreliable {data.toList}"
  | .messaging (.contactWindow _) => "contact window"
  | .conference (.invite ..) => "conference invite"
  | .conference (.connected _) => "conference connected"
  | .conference (.message _ _ action message) =>
    s!"conference {if action then "action" else "message"} {render message}"
  | .conference (.peerName _ _ name) => s!"conference name {render name}"
  | .conference (.peersChanged _) => "conference peers"
  | .conference (.title _ _ title) => s!"conference title {render title}"
  | .conference (.unreliable _ _ data) => s!"conference unreliable {data.toList}"
  | .group (.invite _ _ name) => s!"group invite {render name}"
  | .group (.removed _) => "group removed"
  | .group (.joined _) => "group joined"
  | .group (.peerJoined _ _) => "group peer joined"
  | .group (.peerExited _ _ _ nick message) =>
    s!"group exit {render nick} {render message}"
  | .group (.message _ _ action message _) =>
    s!"group {if action then "action" else "message"} {render message}"
  | .group (.topic _ _ topic) => s!"group topic {render topic}"
  | .group _ => "group other"

/-- Network faults. Each function gets the number of a datagram or a delivery round. -/
structure Faults where
  lose : Nat → Bool := fun _ => false
  /-- Deliver a datagram twice. -/
  repeated : Nat → Bool := fun _ => false
  /-- Deliver the datagrams of a round in reverse order. Streams keep their order. -/
  reversed : Nat → Bool := fun _ => false
  /-- Travel time of a datagram. Without it, everything arrives at once. -/
  latency : Option (Nat → Duration) := none
  /-- Replace the data between two peers. The number counts datagrams and stream writes. -/
  tampered : (sender receiver number : Nat) → ByteArray → Array ByteArray := fun _ _ _ data => #[data]

/-- Queued I/O event awaiting delivery to a participant. -/
inductive Work where
  | datagram (to source : SocketAddr) (data : ByteArray)
  | accepted (to : Nat) (stream : StreamId)
  | bytes (to : Nat) (stream : StreamId) (data : ByteArray)
  | closed (to : Nat) (stream : StreamId)

/-- Check if this is something that arrives at the end `stream` of a stream to peer `i`. -/
def Work.isFor (i : Nat) (stream : StreamId) : Work → Bool
  | .datagram .. => false
  | .accepted to name | .bytes to name _ | .closed to name => to == i && name == stream

def latestOf : Participant → Option Time
  | .plain b _ => b.latest
  | .user node => node.latest

structure Network where
  peers : Array (SocketAddr × Participant) := #[]
  /-- The next deadline of each peer. It takes long to compute, and only changes in a step. -/
  deadlines : Array (Option Time) := #[]
  queue : Array Work := #[]
  /-- Work on the way with its arrival time, see `Faults.latency`. -/
  travelling : Array (Time × Work) := #[]
  /-- Open TCP streams pairing the initiating and accepting `(peer, stream)`. -/
  streams : Array ((Nat × StreamId) × (Nat × StreamId)) := #[]
  accepted : UInt64 := 0
  /-- The first peers host a relay. -/
  relays : Nat := 1
  /-- Users that start connections with the Noise handshake. The others don't know it. -/
  noise : Array Nat := #[]
  /-- Peers with UDP disabled (both `Options.udp := false` and dropped packets). -/
  noUdp : Array Nat := #[]
  /-- Peers that are switched off. They neither wake up nor receive anything. -/
  asleep : Array Nat := #[]
  /-- Peers without a network. They keep running, but nothing gets in or out. -/
  unplugged : Array Nat := #[]
  /-- Peers in a tunnel. Nobody gets an error for lost packets. TCP sends its data again at the end. -/
  tunnel : Array Nat := #[]
  /-- Stream data that waits for the end of the tunnel. -/
  held : Array Work := #[]
  faults : Faults := {}
  /-- Number of datagrams sent and rounds delivered, for `faults`. -/
  datagrams : Nat := 0
  rounds : Nat := 0
  now : Time := Time.ofSeconds 1700000000
  steps : Nat := 0
  exhausted : Bool := false
  events : Array (Nat × Api.Event ByteArray) := #[]
  /-- Received conference invites as `(recipient, sender, cookie)`. -/
  invites : Array (Nat × IdKey × ByteArray) := #[]
  /-- Received group invites as `(recipient, sender, invite)`. -/
  groupInvites : Array (Nat × IdKey × Group.InviteData ByteArray) := #[]

def host (i : Nat) : SocketAddr :=
  let ip := (Bytes.ofByteArray? (.mk #[5, 6, (i / 256).toUInt8, (i % 256).toUInt8])).getD default
  ⟨.v4 ip, 33445⟩

/-- Return the number of the peer that has an address from `host`. -/
def peerAt (addr : SocketAddr) : Nat :=
  match addr.ip with
  | .v4 ip => ((ip.data[2]?).getD 0).toNat * 256 + ((ip.data[3]?).getD 0).toNat
  | .v6 _ => 0

namespace Network

/-- Store the state of peer `i` after a step. -/
def setPeer (n : Network) (i : Nat) (peer : SocketAddr × Participant) : Network :=
  { n with
    peers := n.peers.setIfInBounds i peer
    deadlines := n.deadlines.setIfInBounds i (latestOf peer.2)
    steps := n.steps + 1 }

def addPeer (n : Network) (peer : SocketAddr × Participant) : Network :=
  { n with
    peers := n.peers.push peer, deadlines := n.deadlines.push (latestOf peer.2)
    steps := n.steps + 1 }

def clock (n : Network) : Clock :=
  { now := n.now, unix := UnixTime.ofSeconds n.now.toSeconds }

def entropy (n : Network) : Entropy ByteArray Sec :=
  FakeCrypto.entropyOfNat n.steps

/-- Return the remote endpoint of `stream` on peer `i`. -/
def otherEnd (n : Network) (i : Nat) (stream : StreamId) : Option (Nat × StreamId) :=
  n.streams.findSome? fun (a, b) =>
    if a == (i, stream) then some b else if b == (i, stream) then some a else none

/-- Check if stream data can't arrive now, because one of the peers is in the tunnel. -/
def isHeld (n : Network) : Work → Bool
  | .datagram .. => false
  | .accepted to stream | .bytes to stream _ | .closed to stream =>
    n.tunnel.contains to || (n.otherEnd to stream).any (n.tunnel.contains ·.1)

/-- Send `work` through the network. -/
def post (n : Network) (work : Work) : Network :=
  match n.faults.latency with
  | none => { n with queue := n.queue.push work }
  | some latency =>
    -- Don't reorder stream data.
    let time := if work matches .datagram .. then latency n.datagrams else .millis 40
    -- Let more packets arrive at the same time. The test is much faster this way.
    let arrival := Time.ofMillis ((n.now + time).toMillis / 10 * 10 + 10)
    { n with travelling := n.travelling.push (arrival, work) }

/-- Queue outgoing I/O operations emitted by peer `i`. -/
def carry (n : Network) (i : Nat) (source : SocketAddr)
    (outs : Array (Io.Out ByteArray)) : Network :=
  outs.foldl (init := n) fun n out =>
    match out with
    | .send to data =>
      if n.noUdp.contains i || n.unplugged.contains i || n.tunnel.contains i then n
      else
        let k := n.datagrams
        let copies := if n.faults.lose k then 0 else if n.faults.repeated k then 2 else 1
        let arriving := n.faults.tampered i (peerAt to) k data
        (Array.replicate copies arriving).flatten.foldl (init := { n with datagrams := k + 1 })
          fun n data => n.post (.datagram to source data)
    | .broadcast _ _ => n
    | .connect stream addr =>
      let found := n.peers.findIdx? fun (a, p) =>
        a.ip == addr.ip && match p with | .plain _ hasRelay => hasRelay | .user _ => false
      match if n.unplugged.contains i then none else found.filter (!n.unplugged.contains ·) with
      | some server =>
        let name : StreamId := ⟨true, n.accepted⟩
        { n with
          accepted := n.accepted + 1
          streams := n.streams.push ((i, stream), (server, name)) }.post (.accepted server name)
      | none => n.post (.closed i stream)
    | .write stream data =>
      match n.otherEnd i stream with
      | some (to, name) =>
        let arriving := n.faults.tampered i to n.datagrams data
        arriving.foldl (init := { n with datagrams := n.datagrams + 1 })
          fun n data => n.post (.bytes to name data)
      | none => n
    | .close stream =>
      match n.otherEnd i stream with
      | some (to, name) =>
        let n := { n with
          streams := n.streams.filter fun (a, b) => a != (i, stream) && b != (i, stream) }
        -- The other end doesn't get to know this, and never receives the data that waits.
        if n.tunnel.contains i then { n with held := n.held.filter (!·.isFor to name) }
        else n.post (.closed to name)
      | none => n

def recordEvents (n : Network) (i : Nat) (evs : Array (Api.Event ByteArray)) :
    Network :=
  { n with
    events := n.events ++ evs.map (i, ·)
    invites := n.invites ++ evs.filterMap fun
      | .conference (.invite sender _ cookie) => some (i, sender, cookie)
      | _ => none
    groupInvites := n.groupInvites ++ evs.filterMap fun
      | .group (.invite sender data _) => some (i, sender, data)
      | _ => none }

/-- Feed `events` into peer `i` in one step. -/
def feedAll (n : Network) (i : Nat) (events : Array (Io.Event ByteArray)) : Network :=
  if n.asleep.contains i then n
  else match n.peers[i]? with
  | some (source, .plain b hasRelay) =>
    let (b, out) := b.step n.clock n.entropy (.io events)
    let n := n.setPeer i (source, .plain b hasRelay)
    n.carry i source out.io
  | some (source, .user node) =>
    let (node, out) := node.step n.clock n.entropy (.io events)
    let n := n.setPeer i (source, .user node)
    (n.recordEvents i out.events).carry i source out.io
  | none => n

/-- Feed one `Io.Event` into peer `i`. -/
def feedIo (n : Network) (i : Nat) (ev : Io.Event ByteArray) : Network :=
  n.feedAll i #[ev]

/-- Feed one `Node.Input` into user peer `i`. -/
def stepUser (n : Network) (i : Nat) (input : Node.Input ByteArray) : Network :=
  match n.peers[i]? with
  | some (source, .user node) =>
    let (node, out) := node.step n.clock n.entropy input
    let n := n.setPeer i (source, .user node)
    (n.recordEvents i out.events).carry i source out.io
  | _ => n

/-- Wake peer `i` at `n.now`. -/
def wakePeer (n : Network) (i : Nat) : Network :=
  match n.peers[i]? with
  | some (source, .plain b hasRelay) =>
    let (b, out) := b.step n.clock n.entropy .wakeUp
    let n := n.setPeer i (source, .plain b hasRelay)
    n.carry i source out.io
  | some (_, .user _) => n.stepUser i .wakeUp
  | none => n

/-- Call a `Messaging.ClientOp` on user peer `i`. -/
def callMessaging (n : Network) (i : Nat) (op : Messaging.ClientOp ByteArray α) :
    Option α × Network :=
  match n.peers[i]? with
  | some (source, .user node) =>
    let (res, node, out) := node.callMessaging n.clock n.entropy op
    let n := n.setPeer i (source, .user node)
    (some res, n.carry i source out.io)
  | _ => (none, n)

def msg_ (n : Network) (i : Nat) (op : Messaging.ClientOp ByteArray α) : Network :=
  (n.callMessaging i op).2

/-- Call a `Conference.ClientOp` on user peer `i`. -/
def callConference (n : Network) (i : Nat) (op : Conference.ClientOp ByteArray α) :
    Option α × Network :=
  match n.peers[i]? with
  | some (source, .user node) =>
    let (res, node, out) := node.callConference n.clock n.entropy op
    let n := n.setPeer i (source, .user node)
    (some res, n.carry i source out.io)
  | _ => (none, n)

def conference_ (n : Network) (i : Nat) (op : Conference.ClientOp ByteArray α) : Network :=
  (n.callConference i op).2

/-- Call a `Group.Op` on user peer `i`. -/
def callGroup (n : Network) (i : Nat) (op : Group.Op ByteArray α) :
    Option α × Network :=
  match n.peers[i]? with
  | some (source, .user node) =>
    let (res, node, out) := node.callGroup n.clock n.entropy op
    let n := n.setPeer i (source, .user node)
    (some res, n.carry i source out.io)
  | _ => (none, n)

def group_ (n : Network) (i : Nat) (op : Group.Op ByteArray α) : Network :=
  (n.callGroup i op).2

/-- Read-only helper returning the result of a `Messaging.ClientOp` without
advancing the network. -/
def queryMessaging (n : Network) (i : Nat) (op : Messaging.ClientOp ByteArray α) :
    Option α :=
  (n.callMessaging i op).1

def queryConference (n : Network) (i : Nat) (op : Conference.ClientOp ByteArray α) :
    Option α :=
  (n.callConference i op).1

def queryGroup (n : Network) (i : Nat) (op : Group.Op ByteArray α) : Option α :=
  (n.callGroup i op).1

def handshakeOf (n : Network) (i : Nat) : Session.HandshakeMode :=
  if n.noise.contains i then .preferNoise else .classic

/-- Add a participant. The first `relays` peers are bootstrap nodes that also host a TCP relay. -/
def add (n : Network) (isUser : Bool) (initialClientWindow : Nat := 1_000_000) : Network :=
  let i := n.peers.size
  let addr := host i
  let udp := !n.noUdp.contains i
  if isUser then
    let opts : Node.Options := { udp, initialClientWindow, handshakeMode := n.handshakeOf i }
    let (node, out, _) := Node.start opts n.clock n.entropy
    let n := n.addPeer (addr, .user node)
    n.carry i addr out
  else
    let hasRelay := i < n.relays
    let opts : Node.Bootstrap.Options := { udp, relayServer := hasRelay }
    let (b, out, _) := Node.Bootstrap.start opts n.clock n.entropy
    let n := n.addPeer (addr, .plain b hasRelay)
    n.carry i addr out

/-- Forget all streams of peer `i`, with the data that is still on the way to it. -/
def dropStreams (n : Network) (i : Nat) : Network :=
  { n with
    streams := n.streams.filter fun (a, b) => a.1 != i && b.1 != i
    travelling := n.travelling.filter fun
      | (_, .accepted to _) | (_, .bytes to _ _) | (_, .closed to _) => to != i
      | _ => true }

/-- Replace user peer `i` with a newly started node and carry startup outputs. -/
def replaceUser (n : Network) (i : Nat) (node : FullNode)
    (out : Array (Io.Out ByteArray)) : Network :=
  match n.peers[i]? with
  | some (addr, _) =>
    let closed := n.streams.filterMap fun (a, b) =>
      if a.1 == i then some (Work.closed b.1 b.2)
      else if b.1 == i then some (Work.closed a.1 a.2)
      else none
    let n := { n.dropStreams i with queue := n.queue ++ closed }.setPeer i (addr, .user node)
    n.carry i addr out
  | none => n

/-- Disconnect peer `i` from the network. This closes all streams without telling the
other side. -/
def unplug (n : Network) (i : Nat) : Network :=
  let mine (e : Nat × StreamId) : Bool := e.1 == i
  let broken := n.streams.flatMap fun (a, b) => #[a, b].filter mine
  { n.dropStreams i with
    unplugged := n.unplugged.push i
    queue := n.queue ++ broken.map fun (_, stream) => .closed i stream }

/-- Move peer `i` to another network, where it has the address `addr`. Its streams stop working without
an error. -/
def moveTo (n : Network) (i : Nat) (addr : SocketAddr) : Network :=
  let n := n.dropStreams i
  { n with peers := n.peers.modify i fun (_, p) => (addr, p) }

def move (n : Network) (i : Nat) : Network :=
  (n.peers[i]?).elim n fun (addr, _) => n.moveTo i { addr with port := addr.port + 1 }

def enterTunnel (n : Network) (i : Nat) : Network :=
  { n with tunnel := n.tunnel.push i }

/-- End the outage of peer `i`. Data for streams that are closed by now is lost. -/
def leaveTunnel (n : Network) (i : Nat) : Network :=
  let n := { n with tunnel := n.tunnel.filter (· != i) }
  let (later, now) := n.held.partition n.isHeld
  let isOpen : Work → Bool
    | .accepted to stream | .bytes to stream _ => (n.otherEnd to stream).isSome
    | _ => true
  { n with held := later, queue := n.queue ++ now.filter isOpen }

def plugIn (n : Network) (i : Nat) : Network :=
  { n with unplugged := n.unplugged.filter (· != i) }

def switchOff (n : Network) (i : Nat) : Network :=
  { n with asleep := n.asleep.push i }

def switchOn (n : Network) (i : Nat) : Network :=
  { n with asleep := n.asleep.filter (· != i) }

/-- Restart user peer `i` from the save file without a clean shutdown. -/
def restart (n : Network) (i : Nat) : Network :=
  let codec : Save.SecretCodec Sec := ⟨fun b => ⟨Fixed.ofConcrete b⟩, fun s => s.bytes.toConcrete⟩
  let saved := match n.peers[i]? with
    | some (_, .user node) => Node.Save.decodeNode? codec (Node.Save.encodeNode codec node n.clock.unix)
    | _ => none
  match saved with
  | some (key, saved, keys) =>
    let opts : Node.Options :=
      { udp := !n.noUdp.contains i
        initialClientWindow := 1_000_000
        handshakeMode := n.handshakeOf i }
    let (node, out, _) :=
      Node.start opts n.clock n.entropy (identityKey := some key) (saved := saved) (keys := keys)
    n.replaceUser i node out
  | none => n

/-- Get the peer and the event for this work. Returns `none` if a datagram gets lost. -/
def event? (n : Network) : Work → Option (Nat × Io.Event ByteArray)
  | .datagram to source data => do
    let i ← n.peers.findIdx? (·.1 == to)
    guard !(n.noUdp.contains i || n.unplugged.contains i || n.tunnel.contains i)
    some (i, .datagram source data)
  | .accepted to stream => some (to, .accepted stream)
  | .bytes to stream data => some (to, .streamData stream data)
  | .closed to stream => some (to, .streamClosed stream)

/-- Put events in a row for the same peer together. -/
def together (events : Array (Nat × Io.Event ByteArray)) :
    Array (Nat × Array (Io.Event ByteArray)) :=
  events.foldl (init := #[]) fun out (i, ev) =>
    match out.back? with
    | some (j, row) => if i == j then out.pop.push (j, row.push ev) else out.push (i, #[ev])
    | none => #[(i, #[ev])]

/-- Deliver queued I/O events until the queue is empty or `fuel` runs out. In every other round,
a peer handles events in a row in one step. -/
def deliver (n : Network) : Nat → Network
  | 0 => if n.queue.isEmpty then n else { n with exhausted := true }
  | fuel + 1 =>
    if n.queue.isEmpty then n
    else
      let queue :=
        if n.faults.reversed n.rounds then
          let (datagrams, streams) := n.queue.partition (· matches .datagram ..)
          datagrams.reverse ++ streams
        else n.queue
      let (held, arriving) := queue.partition n.isHeld
      let events := arriving.filterMap n.event?
      let steps :=
        if n.rounds % 2 == 0 then events.map fun (i, ev) => (i, #[ev]) else together events
      let n := { n with queue := #[], held := n.held ++ held, rounds := n.rounds + 1 }
      (steps.foldl (fun n (i, events) => n.feedAll i events) n).deliver fuel

/-- Get the next deadline of peer `i`. Returns `none` if the peer is switched off. -/
def deadline (n : Network) (i : Nat) : Option Time :=
  if n.asleep.contains i then none else (n.deadlines[i]?).join

def nextWake (n : Network) : Option Time :=
  (Array.range n.peers.size).foldl (fun acc i => Time.earliest acc (n.deadline i)) none

def duePeers (n : Network) (now : Time) : Array Nat :=
  (Array.range n.peers.size).filter fun i => (n.deadline i).any (· ≤ now)

def nextArrival (n : Network) : Option Time :=
  n.travelling.foldl (fun acc (t, _) => Time.earliest acc (some t)) none

/-- Deliver all work that arrives by now. -/
def arrive (n : Network) : Network :=
  let (due, later) := n.travelling.partition fun (t, _) => t ≤ n.now
  { n with queue := n.queue ++ due.map Prod.snd, travelling := later }.deliver 200

/-- Advance the network by `ms` milliseconds, jumping directly to the next arrival or
the soonest `latest` deadline and waking only due peers. -/
def run (n : Network) (ms : Nat) (fuel : Nat := 500_000) : Network :=
  let stopAt := n.now + Duration.millis ms
  go stopAt fuel (n.deliver 200)
where
  go (stopAt : Time) : Nat → Network → Network
    | 0, n => { n with exhausted := true }
    | fuel + 1, n =>
      match Time.earliest n.nextWake n.nextArrival with
      | none => { n with now := stopAt }
      | some t =>
        if t > stopAt then { n with now := stopAt }
        else
          let now := Time.max n.now t
          let n := { n with now }.arrive
          let due := n.duePeers now
          let n := due.foldl (fun n i => n.wakePeer i) n
          go stopAt fuel (n.deliver 200)

def user? (n : Network) (i : Nat) : Option FullNode :=
  match n.peers[i]? with
  | some (_, .user node) => some node
  | _ => none

def info? (n : Network) (i : Nat) : Option (NodeInfo ByteArray) :=
  match n.peers[i]? with
  | some (addr, .plain b _) => some ⟨addr, b.nodePublic⟩
  | _ => none

def firstInfo? (n : Network) : Option (NodeInfo ByteArray) := n.info? 0

private def describeEvents (n : Network) (i : Nat) : List String :=
  ((n.events.filter (·.1 == i)).map (describe ·.2)).toList

/-- Recorded events for peer `i`, excluding `selfConnection` events. -/
def eventsOf (n : Network) (i : Nat) : List String :=
  (n.describeEvents i).filter (!·.startsWith "self")

def selfEventsOf (n : Network) (i : Nat) : List String :=
  (n.describeEvents i).filter (·.startsWith "self")

end Network

/-- Create peers bootstrapped from peer 0 (by default well above the 5-peer minimum
for circuits and public group discovery). The four peers after the relays are full user
nodes. Peers in `noUdp` run with `udp := false` and connect to peer 0 as a TCP relay. -/
def networkWith (noUdp : Array Nat) (windowOf : Nat → Nat := fun _ => 1_000_000)
    (count : Nat := 20) (relays : Nat := 1) (noise : Array Nat := #[]) : Network :=
  let n := (List.range count).foldl (init := ({ noUdp, relays, noise } : Network)) fun n i =>
    n.add (relays ≤ i && i < relays + 4) (windowOf i)
  match n.firstInfo? with
  | some info =>
    (List.range count).foldl (init := n) fun n i =>
      if i == 0 then n
      else
        let n := n.feedIo i (.bootstrap info)
        if noUdp.contains i then n.feedIo i (.addRelay info) else n
  | none => n

def address (n : Network) (i : Nat) : ToxAddr :=
  (n.queryMessaging i .address).getD ⟨⟨default⟩, default⟩

def selfConnectionOf (n : Network) (i : Nat) : Option Transport :=
  (n.queryMessaging i .selfConnection).join

def contactState (n : Network) (i : Nat) (key : IdKey) : Option Messaging.ContactState :=
  ((n.queryMessaging i (.contactInfo key)).join).map (·.state)

/-- Check if `b` is online for peer `a`. -/
def isOnline (n : Network) (a b : Nat) : Bool :=
  (contactState n a (address n b).key).any (·.isOnline)

/-- Get the number of seconds until peers `a` and `b` see each other. Give up after `limit`. -/
def Network.secondsUntilSeen (n : Network) (a b : Nat) (limit : Nat := 100) : Option Nat :=
  let (_, seen) := (List.range limit).foldl (init := (n, none)) fun (n, seen) k =>
    if seen.isSome then (n, seen)
    else
      let n := n.run 1000
      (n, if isOnline n a b && isOnline n b a then some (k + 1) else none)
  seen

def room (n : Network) (i : Nat) : Conference.Id :=
  ((n.queryConference i .list).bind (·[0]?)).getD ⟨.text, default⟩

def club (n : Network) (i : Nat) : Group.GroupId ByteArray :=
  ((n.queryGroup i .list).bind (·[0]?)).getD ⟨default⟩

/-- Add peers `a` and `b` as mutual contacts. -/
def befriendPair (n : Network) (a b : Nat) : Network :=
  let requested := (n.msg_ a (.addContact (address n b) (text "hi"))).run 20000
  (requested.msg_ b (.addContactNoRequest (address n a).key)).run 20000

/-- Name both relays to a peer. -/
private def nameRelays (n : Network) (i : Nat) : Network :=
  [0, 1].foldl (init := n) fun n r =>
    match n.info? r with
    | some info => n.feedIo i (.addRelay info)
    | none => n

/-- Create a network with two relays (peers 0 and 1) and two contacts (peers 2 and 3). Peer 4 is a
contact of peer 2 without UDP. This keeps peer 2 connected to the relays. We drop the datagrams of
`blocked` peers without an error. -/
def twoContacts (noUdp : Array Nat) (blocked : Array Nat := #[]) (noise : Array Nat := #[])
    (start : Network → Network := id) : Network :=
  let latency (k : Nat) : Duration := .millis (10 + k * 7919 % 60)
  let n := { networkWith (noUdp.push 4) (count := 9) (relays := 2) (noise := noise) with
    faults := { latency := some latency }, noUdp := noUdp.push 4 ++ blocked }
  -- `start` can change the network before the contacts are added.
  let n := ([2, 3, 4].foldl nameRelays (start n)).run 20_000
  let add (n : Network) (a b : Nat) : Network := n.msg_ a (.addContactNoRequest (address n b).key)
  (add (add (add (add n 3 2) 2 3) 2 4) 4 2).run 100_000

/-- Settle `n`, connect peers `a` and `b` as contacts, and send "hello". -/
def befriend (n : Network) (a b : Nat) : Network :=
  let settled := n.run 30000
  let requested := (settled.msg_ a (.addContact (address settled b) (text "hi"))).run 30000
  let paired := (requested.msg_ b (.addContactNoRequest (address settled a).key)).run 30000
  (paired.msg_ a (.sendMessage (address settled b).key false (text "hello"))).run 1000

end Test
