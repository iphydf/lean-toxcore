import Std.Data.TreeMap
import Test.FakeCrypto
import Tox.Group.Layer
import Tox.Save.Group

/-!
Deterministic simulated network of `Group` layers for tests. The lower layers are
fakes that carry packets between the nodes. A test can lose and delay datagrams
and take nodes offline.
-/

namespace Test.GroupWorld

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Tox.Group
open scoped Test.FakeCrypto

abbrev Sec := FakeCrypto.Secret
abbrev GState := Group.State ByteArray Sec
abbrev GChat := Group.Chat ByteArray Sec
abbrev GEvent := Group.Event ByteArray
abbrev GDelivery := Group.Delivery ByteArray Sec
abbrev GId := GroupId ByteArray
abbrev MKey := PublicKey ByteArray .member
abbrev IKey := PublicKey ByteArray .identity
abbrev Endpoint := Overlay.EndpointId .member

def gLayer : Layer ByteArray Sec (Group.interface ByteArray) (Group.Below ByteArray)
    GState (Group.Saved ByteArray) :=
  Group.layer ByteArray Sec

def start : Time := Time.ofSeconds 1_700_000_000
def unixStart : UnixTime := UnixTime.ofSeconds 1_700_000_000

def text (s : String) : ByteArray := s.toUTF8

def v4 (a b c d : UInt8) (port : Nat) : SocketAddr :=
  ⟨.v4 ⟨⟨#[a, b, c, d]⟩, rfl⟩, port.toUInt16⟩

def addrOf (n : Nat) : SocketAddr :=
  v4 93 184 216 (1 + n).toUInt8 (1000 + n)

def identity (n : Nat) : IKey :=
  ((FakeCrypto.entropyOfNat (5000 + n)).secretKey (role := .identity)).1.publicKey

def relayOf (n i : Nat) : NodeInfo ByteArray :=
  let key := ((FakeCrypto.entropyOfNat (7000 + 10 * n + i)).secretKey (role := .node)).1.publicKey
  ⟨v4 198 51 100 1 (2000 + 10 * n + i), key⟩

def sharedRelay : NodeInfo ByteArray := relayOf 9 0

def memberIndex? (key : IKey) : Option Nat :=
  (List.range 64).find? fun i => identity i == key

def zeroGId : GId := ⟨Fixed.zero 32⟩
def zeroMKey : MKey := PublicKey.zero .member

def setAt (xs : Array α) (i : Nat) (x : α) : Array α :=
  if h : i < xs.size then xs.set i x h else xs

def isOk : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

def ok? : Except ε α → Option α
  | .ok a => some a
  | .error _ => none

def err? : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

structure SimPeer where
  addr : Option SocketAddr := none
  relays : Array (NodeInfo ByteArray) := #[]

structure SimEndpoint where
  pub : MKey
  peers : Std.TreeMap MKey SimPeer := {}

inductive Work where
  | datagram (to : Nat) (source : SocketAddr) (bytes : ByteArray)
  | relayed (relay : PublicKey ByteArray .node) (sender target : MKey) (bytes : ByteArray)
  | relayedOob (relay : PublicKey ByteArray .node) (sender target : MKey) (tied : Bool)
      (bytes : ByteArray)
  | fromContact (to sender : Nat) (data : ByteArray)

structure SimLower where
  idx : Nat
  /-- True if the DHT works for this node. -/
  online : Bool := true
  udp : Bool := true
  relayOnly : Bool := false
  /-- Packets only reach us through relays. The ones that we send directly still arrive. -/
  knocks : Bool := false
  selfAddr : Option SocketAddr := none
  lanAddrs : Array SocketAddr := #[]
  endpointRelays : Array (NodeInfo ByteArray) := #[]
  sharedRelays : Array (NodeInfo ByteArray) := #[]
  onlineContacts : Array IKey := #[]
  nextEndpoint : Nat := 1
  endpoints : Std.TreeMap Endpoint SimEndpoint := {}
  closedEndpoints : Array Endpoint := #[]
  searches : Std.TreeMap GId (Option (PublicAnnounce ByteArray)) := {}
  ownGroups : Std.TreeMap GId (GroupAnnounce ByteArray) := {}
  outbox : Array Work := #[]
  /-- Records the relay of each `listenOn` call. -/
  listening : Array (PublicKey ByteArray .node) := #[]
  /-- Records `send` and `remove` calls to verify exit ACK ordering. -/
  trace : Array String := #[]

def runEndpointOp {γ : Type} (op : Overlay.EndpointOp ByteArray .member γ) (w : SimLower) :
    γ × SimLower :=
  match op with
  | .openEndpoint _ pub _ =>
    let id : Endpoint := ⟨w.nextEndpoint⟩
    let snap : Overlay.EndpointSnapshot ByteArray :=
      { selfAddr := w.selfAddr, endpointRelays := w.endpointRelays, sharedRelays := w.sharedRelays }
    let w := { w with nextEndpoint := w.nextEndpoint + 1, endpoints := w.endpoints.insert id { pub } }
    ((id, snap), w)
  | .closeEndpoint endpoint =>
    ((), { w with endpoints := w.endpoints.erase endpoint, closedEndpoints := w.closedEndpoints.push endpoint })
  | .addPeer endpoint peer addr =>
    match w.endpoints[endpoint]? with
    | none => (none, w)
    | some sp =>
      let sp := { sp with peers := sp.peers.insert peer { addr } }
      let tr := if w.udp && !w.relayOnly && addr.isSome then some Transport.udp else none
      (tr, { w with endpoints := w.endpoints.insert endpoint sp })
  | .removePeer endpoint peer =>
    match w.endpoints[endpoint]? with
    | none => ((), w)
    | some sp =>
      let sp := { sp with peers := sp.peers.erase peer }
      ((), { w with endpoints := w.endpoints.insert endpoint sp, trace := w.trace.push "remove" })
  | .setPeerAddr endpoint peer addr replace =>
    match w.endpoints[endpoint]? with
    | none => (none, w)
    | some sp =>
      match sp.peers.get? peer with
      | none => (none, w)
      | some p =>
        let nextAddr := if replace || p.addr.isNone then some addr else p.addr
        let sp := { sp with peers := sp.peers.insert peer { p with addr := nextAddr } }
        let tr := if w.udp && !w.relayOnly && nextAddr.isSome then some Transport.udp else none
        (tr, { w with endpoints := w.endpoints.insert endpoint sp })
  | .peerAddr endpoint peer =>
    (w.endpoints[endpoint]?.bind fun sp => (sp.peers.get? peer).bind (·.addr), w)
  | .addPeerRelay endpoint peer relay =>
    match w.endpoints[endpoint]? with
    | none => (false, w)
    | some sp =>
      match sp.peers.get? peer with
      | none => (false, w)
      | some p =>
        let rs := if p.relays.any (·.key == relay.key) then p.relays else p.relays.push relay
        let sp := { sp with peers := sp.peers.insert peer { p with relays := rs } }
        (true, { w with endpoints := w.endpoints.insert endpoint sp })
  | .listenOn _ relay => ((), { w with listening := w.listening.push relay.key })
  | .peerSilent .. => (true, w)
  | .routes .. => (#[], w)
  | .useRelay .. => (none, w)
  | .checkRelays .. => ((), w)
  | .send endpoint peer _ data =>
    match w.endpoints[endpoint]? with
    | none => ({}, w)
    | some sp =>
      match sp.peers.get? peer with
      | none => ({}, w)
      | some p => Id.run do
        let mut out := w.outbox
        let mut direct := false
        let mut relay := false
        let relayed := w.relayOnly || !w.udp || w.knocks
        if !relayed then
          if let some addr := p.addr then
            if addr.port.toNat ≥ 1000 then
              out := out.push (.datagram (addr.port.toNat - 1000) (addrOf w.idx) data)
              direct := true
        if !direct then
          if let some r := p.relays[0]? <|> w.endpointRelays[0]? then
            if relayed then
              out := out.push (.relayed r.key sp.pub peer data)
              relay := true
        let trace := if direct || relay then w.trace.push "send" else w.trace
        let knock := if w.knocks then p.addr else none
        ({ direct, relay, knock }, { w with outbox := out, trace })
  | .sendOn endpoint route data =>
    match w.endpoints[endpoint]? with
    | none => (false, w)
    | some sp =>
      match route with
      | .oob r peer tied =>
        (true, { w with outbox := w.outbox.push (.relayedOob r sp.pub peer tied data) })
      | .relay r peer =>
        (true, { w with outbox := w.outbox.push (.relayed r sp.pub peer data) })
      | .direct addr =>
        if w.udp && !w.relayOnly && addr.port.toNat ≥ 1000 then
          (true, { w with outbox := w.outbox.push (.datagram (addr.port.toNat - 1000) (addrOf w.idx) data) })
        else (false, w)
  | .authenticated endpoint peer route =>
    let tr := match route with
      | .direct _ => some Transport.udp
      | .relay .. | .oob .. => some Transport.tcp
    match w.endpoints[endpoint]?, route with
    | some sp, .direct addr =>
      match sp.peers.get? peer with
      | some p =>
        let sp := { sp with peers := sp.peers.insert peer { p with addr := some addr } }
        (tr, { w with endpoints := w.endpoints.insert endpoint sp })
      | none => (tr, w)
    | _, _ => (tr, w)
  | .endpointRelays _ => (w.endpointRelays, w)

def runNetOp {γ : Type} (op : Overlay.NetOp ByteArray γ) (w : SimLower) : γ × SimLower :=
  match op with
  | .addSharedRelay _ => ((), w)
  | .sharedRelays => (w.sharedRelays, w)
  | .selfAddr => (w.selfAddr, w)
  | .dhtReach => ({ connected := w.online, beyondLan := w.online }, w)
  | .nodeId => (PublicKey.zero .node, w)
  | .closeNodes _ => (#[], w)
  | .randomNodes => (#[], w)
  | .lanAddrs => (w.lanAddrs, w)
  | .closest _ _ => (.empty, w)
  | .sendDatagram _ _ => (false, w)
  | .askNode _ _ => ((), w)
  | .routeDhtRequest _ _ => (0, w)
  | .setOnionRelaysWanted _ => (#[], w)
  | .sendOnion _ _ _ => (false, w)

def runRendezvous {γ : Type} (op : Rendezvous.Op ByteArray γ) (w : SimLower) :
    γ × SimLower :=
  match op with
  | .searchGroup chatId ann => ((), { w with searches := w.searches.insert chatId ann })
  | .stopGroup chatId => ((), { w with searches := w.searches.erase chatId })
  | .watch _ => (false, w)
  | .unwatch _ => ((), w)
  | .setNodeId _ _ => ((), w)
  | .clearNodeId _ => ((), w)
  | .setOnline _ _ => ((), w)
  | .sendData _ _ => (0, w)
  | .isAnnounced => (false, w)

def runMessaging {γ : Type} (op : Messaging.InternalOp ByteArray γ) (w : SimLower) :
    γ × SimLower :=
  match op with
  | .selfId => (identity w.idx, w)
  | .onlineContacts => (w.onlineContacts, w)
  | .isContactOnline key => (w.onlineContacts.contains key, w)
  | .contactAddr key =>
    if w.relayOnly || !w.udp then (none, w)
    else ((memberIndex? key).map addrOf, w)
  | .sendContactPacket key .group data =>
    if w.onlineContacts.contains key then
      match memberIndex? key with
      | some to => (.ok (), { w with outbox := w.outbox.push (.fromContact to w.idx data) })
      | none => (.error .unknownContact, w)
    else (.error .offline, w)
  | .sendContactPacket _ _ _ => (.error .badType, w)

def runOnionRouter {γ : Type} (op : OnionRouter.Op ByteArray γ) (w : SimLower) :
    γ × SimLower :=
  match op with
  | .setOwnGroup chatId (some ann) => ((), { w with ownGroups := w.ownGroups.insert chatId ann })
  | .setOwnGroup chatId none => ((), { w with ownGroups := w.ownGroups.erase chatId })

def runBelow {γ : Type} (op : (Group.Below ByteArray).Op γ) (w : SimLower)
    (ctx : StepCtx ByteArray Sec) : γ × SimLower × StepCtx ByteArray Sec :=
  let (res, w') := match op with
    | .inl (.inl n) => runNetOp n w
    | .inl (.inr p) => runEndpointOp p w
    | .inr (.inl o) => runOnionRouter o w
    | .inr (.inr (.inl r)) => runRendezvous r w
    | .inr (.inr (.inr m)) => runMessaging m w
  (res, w', ctx)

structure Node where
  state : GState
  lower : SimLower
  ctx : StepCtx ByteArray Sec
  events : Array GEvent := #[]
  invites : Array (IKey × InviteData ByteArray × ByteArray) := #[]
  online : Bool := true

def mkNode (i n : Nat) (relays : Bool := false) (relayOnly : Bool := false)
    (udp : Bool := true) (withContacts : Bool := true)
    (saved : Group.Saved ByteArray := {}) (keys : KeyRing ByteArray Sec := .empty)
    (selfAddrOverride : Option (Option SocketAddr) := none) (now : Time := start)
    (seed : Nat := 100 + i) (lan : Bool := false) (maxPeers : Nat := maxPeersCap) : Node :=
  let rs :=
    if relayOnly then #[sharedRelay]
    else if relays then (Array.range 3).map (relayOf i)
    else #[]
  let contacts :=
    if withContacts then ((Array.range n).filter (· != i)).map identity else #[]
  let selfAddr := selfAddrOverride.getD (some (addrOf i))
  let lower : SimLower :=
    { idx := i, udp, relayOnly, selfAddr, endpointRelays := rs, sharedRelays := rs
      onlineContacts := contacts }
  let ctx : StepCtx ByteArray Sec :=
    { clock := ⟨now, unixStart⟩, entropy := FakeCrypto.entropyOfNat seed, keys }
  let cfg : Group.Config := { udp, lan, maxPeers }
  let (st, _, lower, ctx, _) := Handler.run runBelow (Group.init cfg saved) () lower ctx
  { state := st, lower := { lower with outbox := #[] }, ctx }

structure World where
  nodes : Array Node
  now : Time := start
  /-- Check if the network loses or delays the datagram with this number. -/
  lost : Nat → Bool := fun _ => false
  delayed : Nat → Bool := fun _ => false
  datagrams : Nat := 0
  /-- Nodes without a network. They keep running, but nothing gets in or out. -/
  unplugged : List Nat := []
  /-- The part of the network that each node is in. Nothing gets from one part to another. -/
  part : Nat → Nat := fun _ => 0
  /-- c-toxcore contacts don't answer probes. -/
  probes : Bool := true
  /-- Check if the network lets a datagram through. It gets the sender and the receiver. -/
  passes : Nat → Nat → ByteArray → Bool := fun _ _ _ => true
  /-- Keep all datagrams that this node receives in `tape`. -/
  tapped : Option Nat := none
  tape : Array ByteArray := #[]
  /-- Travel time of the packet with this number. Without it, packets arrive at once. -/
  latency : Option (Nat → Duration) := none
  packets : Nat := 0
  /-- Undelivered packets with arrival times. -/
  travelling : Array (Time × Work) := #[]
  wakeups : Nat := 0
  indexOk : Bool := true
  sizesOk : Bool := true

namespace World

def new (n : Nat) (relays : Bool := false) (relayOnly : Bool := false)
    (udp : Bool := true) (withContacts : Bool := true) (lan : Bool := false)
    (maxPeers : Nat := maxPeersCap) : World :=
  { nodes := (Array.range n).map fun i =>
      mkNode i n relays relayOnly udp withContacts (lan := lan) (maxPeers := maxPeers) }

def checkSizes (s : GState) : Bool :=
  (gLayer.sizes s).all fun sz => match sz.limit with | some lim => sz.count ≤ lim | none => true

def runH (w : World) (i : Nat)
    (h : Handler ByteArray Sec (Group.Below ByteArray) GEvent GState α) :
    World × Option α × Array Work :=
  match w.nodes[i]? with
  | none => (w, none, #[])
  | some nd =>
    let ctx := { nd.ctx with clock := ⟨w.now, unixStart⟩ }
    let lower := { nd.lower with outbox := #[] }
    let (a, st, lower, ctx, evs) := Handler.run runBelow h nd.state lower ctx
    let work := lower.outbox
    let invites := evs.foldl (init := nd.invites) fun acc e =>
      match e with
      | .invite f d name => acc.push (f, d, name)
      | _ => acc
    let nd' :=
      { nd with state := st, lower := { lower with outbox := #[] }, ctx
                events := nd.events ++ evs, invites }
    let w' :=
      { w with
        nodes := setAt w.nodes i nd'
        indexOk := w.indexOk && st.indicesValid
        sizesOk := w.sizesOk && checkSizes st }
    (w', some a, work)

def runQ (w : World) (i : Nat)
    (h : Handler ByteArray Sec (Group.Below ByteArray) Empty GState α) :
    World × Option α × Array Work :=
  w.runH i (Handler.quiet h)

def findEndpoint (w : World) (target : MKey) : Option (Nat × Endpoint) :=
  (List.range w.nodes.size).findSome? fun i =>
    w.nodes[i]?.bind fun nd =>
      nd.lower.endpoints.foldl (init := none) fun found pid sp =>
        if sp.pub == target then some (i, pid) else found

/-- Deliver one packet and return all answers. -/
def deliver (w : World) (item : Work) : World × Array Work :=
  let online (i : Nat) : Bool := w.nodes[i]?.any (·.online)
  let hear (i : Nat) (ev : (Group.Below ByteArray).Event) : World × Array Work :=
    let (w, _, more) := w.runH i (gLayer.handleEvent ev)
    (w, more)
  match item with
  | .datagram to source bytes =>
    hear to (.inl (.datagram .group (bytes[0]?.getD 0) source none bytes))
  | .relayed r sender target bytes =>
    match (w.findEndpoint target).filter (online ·.1) with
    | none => (w, #[])
    | some (to, pid) => hear to (.inl (.groupRelayed pid (.relay r sender) bytes))
  | .relayedOob r sender target tied bytes =>
    match (w.findEndpoint target).filter (online ·.1) with
    | none => (w, #[])
    | some (to, pid) => hear to (.inl (.groupRelayed pid (.oob r sender tied) bytes))
  | .fromContact to sender data =>
    if !online to then (w, #[])
    else hear to (.inr (.inr (.inr (.internal (.contactPacket (identity sender) .group data)))))

/-- Count a packet. Returns `false` if the network loses it. -/
private def arrives (w : World) (item : Work) : World × Bool :=
  let connected (i j : Option Nat) : Bool :=
    [i, j].all (·.all (!w.unplugged.contains ·))
      && i.all fun i => j.all fun j => w.part i == w.part j
  let node (key : MKey) : Option Nat := (w.findEndpoint key).map (·.1)
  match item with
  | .datagram to source bytes =>
    let w := { w with datagrams := w.datagrams + 1 }
    let sender := (List.range w.nodes.size).find? (addrOf · == source)
    let ok := !w.lost w.datagrams && w.nodes[to]?.any (·.online) && connected to sender
      && sender.all (w.passes · to bytes)
    (if ok && w.tapped == some to then { w with tape := w.tape.push bytes } else w, ok)
  | .relayed _ sender target _ | .relayedOob _ sender target _ _ =>
    (w, connected (node sender) (node target))
  | .fromContact to sender data =>
    let isProbe := (Wire.decode (α := ContactPacket ByteArray) data) matches some (.probe ..)
    (w, connected to sender && (w.probes || !isProbe))

/-- Send packets. Without a travel time, deliver them and all answers at once. -/
def pump (w : World) (work : Array Work) : World :=
  match w.latency with
  | some latency =>
    work.foldl (init := w) fun w item =>
      -- Relays and contacts keep the order of packets.
      let time := if item matches .datagram .. then latency w.packets else .millis 60
      { w with packets := w.packets + 1, travelling := w.travelling.push (w.now + time, item) }
  | none => go 200000 w work.toList
where
  go : Nat → World → List Work → World
    | 0, w, _ => w
    | _, w, [] => w
    | fuel + 1, w, item :: rest =>
      let (w, ok) := w.arrives item
      if !ok then go fuel w rest
      else if item matches .datagram .. && w.delayed w.datagrams then go fuel w (rest ++ [item])
      else
        let (w, more) := w.deliver item
        go fuel w (rest ++ more.toList)

def call (w : World) (i : Nat) (op : Group.Op ByteArray α) : World × Option α :=
  let (w, res, work) := w.runQ i (gLayer.call op)
  (w.pump work, res)

def call_ (w : World) (i : Nat) (op : Group.Op ByteArray α) : World :=
  (w.call i op).1

def hear (w : World) (i : Nat) (ev : (Group.Below ByteArray).Event) : World :=
  let (w, _, work) := w.runH i (gLayer.handleEvent ev)
  w.pump work

/-- Let node `i` find the announcement of node `j` if both search for an open group. -/
def findAnnounce (w : World) (gid : GId) (i j : Nat) : World :=
  let search (k : Nat) := w.nodes[k]?.bind (·.lower.searches[gid]?)
  match search i, (search j).join with
  | some _, some found =>
    if i == j || w.unplugged.contains i || !w.nodes[i]?.any (·.online) then w
    else w.hear i (.inr (.inr (.inl (.groupAnnounces gid (BoundedArray.truncate #[found.announce])))))
  | _, _ => w

def wakeOneRaw (w : World) (i : Nat) : World × Array Work :=
  let (w, _, work) := w.runH i gLayer.handleTimer
  ({ w with wakeups := w.wakeups + 1 }, work)

def wakeOne (w : World) (i : Nat) : World :=
  let (w, work) := w.wakeOneRaw i
  w.pump work

/-- Get the time and node of the next timer. -/
private def nextTimer (w : World) : Option (Time × Nat) :=
  (List.range w.nodes.size).foldl (init := none) fun best i =>
    match (w.nodes[i]?.filter (·.online)).bind (gLayer.latest ·.state) with
    | none => best
    | some t => if best.all (t < ·.1) then some (t, i) else best

/-- Get the arrival time and index of the next packet. -/
private def nextArrival (w : World) : Option (Time × Nat) :=
  w.travelling.size.fold (init := none) fun k _ best =>
    let t := w.travelling[k].1
    if best.all (t < ·.1) then some (t, k) else best

/-- Advance to `w.now + ms` by jumping directly to the next arrival or the soonest
`layer.latest`. -/
def run (w : World) (ms : Nat) : World :=
  let stop := w.now + Duration.millis ms
  go (if w.latency.isSome then 1_000_000 else 5000) stop w
where
  go : Nat → Time → World → World
    | 0, stop, w => { w with now := Time.max w.now stop }
    | fuel + 1, stop, w =>
      let timer? := w.nextTimer.filter (Time.max w.now ·.1 ≤ stop)
      match w.nextArrival.filter fun (t, _) => t ≤ stop && timer?.all (t ≤ ·.1) with
      | some (t, k) =>
        let item? := w.travelling[k]?
        let w := { w with now := Time.max w.now t, travelling := w.travelling.eraseIdxIfInBounds k }
        match item? with
        | none => go fuel stop w
        | some (_, item) =>
          let (w, ok) := w.arrives item
          if !ok then go fuel stop w
          else
            let (w, more) := w.deliver item
            go fuel stop (w.pump more)
      | none =>
        match timer? with
        | none => { w with now := stop }
        | some (t, i) => go fuel stop (({ w with now := Time.max w.now t }).wakeOne i)

def createGroup (w : World) (i : Nat) (privacy : Privacy) (name nick : String) :
    World × GId :=
  let (w, res) := w.call i (.create privacy (text name) (text nick))
  (w, (res.bind ok?).getD zeroGId)

def inviteAndAccept (w : World) (gid : GId) (inviter invitee : Nat)
    (nick : String) (password : String := "") : World :=
  let w := w.call_ inviter (.invite gid (identity invitee))
  let w := if w.latency.isSome then w.run 100 else w
  match w.nodes[invitee]?.bind (·.invites.back?) with
  | some (sender, inv, _) => w.call_ invitee (.accept sender inv (text nick) (text password))
  | none => w

def chat? (w : World) (i : Nat) (gid : GId) : Option GChat :=
  w.nodes[i]?.bind fun nd => nd.state.chats.get? gid

def selfKey (w : World) (i : Nat) (gid : GId) : MKey :=
  ((w.chat? i gid).map (·.selfKey.encryption)).getD zeroMKey

def countOf (w : World) (i : Nat) (gid : GId) : Nat :=
  ((w.chat? i gid).map (·.confirmedCount)).getD 0

def roleOf (w : World) (i j : Nat) (gid : GId) : Option Role :=
  (w.chat? i gid).bind fun c => (c.peer? (w.selfKey j gid)).map (·.role)

def events (w : World) (i : Nat) : Array GEvent :=
  (w.nodes[i]?.map (·.events)).getD #[]

def clearEvents (w : World) : World :=
  { w with nodes := w.nodes.map fun nd => { nd with events := #[] } }

def setOnline (w : World) (i : Nat) (online : Bool) : World :=
  { w with nodes := w.nodes.modify i fun nd => { nd with online } }

/-- Restart node `i` from the save file without a clean shutdown. -/
def restart (w : World) (i : Nat) : World :=
  let codec : Save.SecretCodec Sec := ⟨fun b => ⟨Fixed.ofConcrete b⟩, fun s => s.bytes.toConcrete⟩
  let start (nd : Node) : Node :=
    let raw := Save.Group.exportSaved codec nd.ctx.keys (gLayer.save nd.state unixStart)
    let file := Save.Group.encodeSection codec raw
    let (memory, members) := (Save.Group.encodeMemory raw.chats, Save.Group.encodeMembers raw.chats)
    let raw := Save.Group.decodeMemory memory (Save.Group.decodeSection codec file)
    let raw := Save.Group.decodeMembers members raw
    let (saved, keys) := Save.Group.importSaved codec .empty raw
    let ctx := { nd.ctx with clock := ⟨w.now, unixStart⟩, keys }
    let lower := { nd.lower with endpoints := {}, searches := {}, ownGroups := {} }
    let (state, _, lower, ctx, _) :=
      Handler.run runBelow (Group.init nd.state.cfg saved) () lower ctx
    { nd with state, lower := { lower with outbox := #[] }, ctx }
  { w with nodes := w.nodes.modify i start }

def setRoom (w : World) (i : Nat) (room : Nat) : World :=
  { w with nodes := w.nodes.modify i fun nd =>
      { nd with ctx := { nd.ctx with clientWindow := room } } }

def keyCounts (w : World) (i : Nat) : Nat × Nat :=
  match w.nodes[i]? with
  | some nd => (nd.ctx.keys.boxCount, nd.ctx.keys.signCount)
  | none => (0, 0)

def healthy (w : World) : Bool :=
  w.nodes.all (errors ·.ctx |>.isEmpty) && w.indexOk && w.sizesOk

end World

def has (evs : Array GEvent) (p : GEvent → Bool) : Bool := evs.any p

def contains (bytes part : ByteArray) : Bool :=
  (List.range (bytes.size + 1 - part.size)).any fun i => bytes.extract i (i + part.size) == part

/-- Read a data packet without its key. `FakeCrypto` only puts a tag in front of the content. -/
def plain? (bytes : ByteArray) : Option (Plain ByteArray) := do
  let .data reliable _ _ cipher ← (Wire.codec (α := Packet ByteArray)).decode bytes | none
  Plain.decode? (cipher.extract macSize cipher.size) reliable

def isMessage (want : ByteArray) : GEvent → Bool
  | .message _ _ false t _ => t == want
  | _ => false

/-- Make two changes at almost the same time. We cut off the first one after each
datagram, or only after every few. Returns the cuts after which the members don't agree in
the end. -/
def crossed (w : World) (first second : World → World) (agree : World → Bool)
    (every : Nat := 1) (wait : Nat := 30_000) : List Nat :=
  let count := (first w).datagrams - w.datagrams
  ((List.range (count / every + 1)).map (· * every)).filter fun arrived =>
    let half := first { w with lost := (· > w.datagrams + arrived) }
    let both := second { half with lost := fun _ => false }
    !agree (both.run wait)

def mkThree : World × GId :=
  let (w, gid) := (World.new 4).createGroup 0 .closed "Group" "alice"
  let w := (w.inviteAndAccept gid 0 1 "bob").run 3000
  let w := (w.inviteAndAccept gid 1 2 "carol").run 15000
  (w, gid)

def sealData (sk : SharedKey Sec) (sender : MKey) (type : UInt8)
    (num : Option UInt64) (body : ByteArray) (seed : Nat) : ByteArray :=
  let plain : Plain ByteArray := ⟨type, num, body⟩
  let (nonce, cipher, _) := sk.sealFreshRaw plain.encode (FakeCrypto.entropyOfNat seed)
  Wire.encode (Packet.data num.isSome sender nonce cipher)

def injectUdpWork (w : World) (to : Nat) (src : SocketAddr) (bytes : ByteArray) :
    World × Array Work :=
  let kind := bytes[0]?.getD 0
  let (w', _, wk) := w.runH to (gLayer.handleEvent (.inl (.datagram .group kind src none bytes)))
  (w', wk)

def sealHandshakeRaw (senderSk : SecretKey Sec .member) (target : MKey)
    (hs : Handshake ByteArray) (seed : Nat) : Option ByteArray := do
  let sk ← senderSk.shared target
  let (nonce, cipher, _) := sk.sealFreshRaw (Wire.encode hs) (FakeCrypto.entropyOfNat seed)
  some (Wire.encode (Packet.handshake senderSk.publicKey target nonce cipher))

def decodePlain? (sk : SharedKey Sec) (item : Work) : Option (Plain ByteArray) := do
  let .datagram _ _ bytes := item | none
  let .data reliable _ nonce cipher ← (Wire.codec (α := Packet ByteArray)).decode bytes | none
  let raw ← sk.openRaw nonce cipher
  Plain.decode? raw reliable

def runOnChat (w : World) (i : Nat) (gid : GId) (act : ChatE ByteArray Sec α) :
    World × Option α × Array Work :=
  let (w', r, wk) := w.runH i do
    let some old := (← get).chats.get? gid | return none
    let (res, next) ← Handler.runOn old act
    modify fun s => s.put (some old) next
    return some res
  (w', r.join, wk)

/-- Make the probe with which node `i` asks node `to` if it is in the group. -/
def probeFrom (w : World) (gid : GId) (i to : Nat) : ContactPacket ByteArray :=
  let salt := Fixed.zero 32
  (runOnChat w i gid (Chat.probeFor (identity to) salt)).2.1.join.getD
    (.probe salt (probeDigest gid salt) (Fixed.zero _))

end Test.GroupWorld
