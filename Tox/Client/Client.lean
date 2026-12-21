import Std.Async
import Std.Sync.Channel
import Tox.Api.Interface
import Tox.Crypto.Sodium
import Tox.Node.Node
import Tox.Node.Save
import Tox.Save.Conference
import Tox.Save.Save
import Tox.Io.Dns
import Tox.Io.Files
import Tox.Io.Proxy
import Tox.Io.Runtime
import Tox.Io.Tcp
import Tox.Io.Udp

/-!
High-level Tox client API for applications.

`Tox.start` creates a background client that manages sockets, clocks, and the
profile file. Callers receive events one by one using `next` and can call client
methods from any task. `Tox.run` does the same for applications that only react
to events:

    def main : IO Unit :=
      (Tox.run { profile := some "echo.tox" } fun tox event => do
        match event with
        | .messaging (.contactRequest sender _) => discard <| tox.acceptContact sender
        | .messaging (.contactMessage sender action text) =>
          discard <| tox.sendMessage sender text action
        | _ => pure ()).block

All contacts, groups, and members are identified by public key. Text fields are
raw bytes from the network. We do not decode them here, so callers should decode
them for display.

Each client method wraps a `Node` call on the `Api` interface. Use
`callMessaging`, `callConference`, `callGroup`, or `call` to run operations
directly.
-/

namespace Tox

open Std.Async
open Crypto Net Wire Io
open scoped Tox.Crypto.Sodium

abbrev Event := Api.Event ByteArray
abbrev Address := Messaging.Address ByteArray

namespace Address
abbrev toBytes (a : Address) : ByteArray := Messaging.Address.toBytes a
abbrev ofBytes? (data : ByteArray) : Option Address := Messaging.Address.ofBytes? data
end Address

export Messaging (UserStatus AddError FileId FileControl ChunkError)

structure Options where
  /-- Path to the profile file (keys, contacts, and groups). If the file exists,
  it is loaded on startup and rewritten when the profile changes. If unset, the
  profile is discarded on exit. -/
  profile : Option System.FilePath := none
  /-- Initial savedata bytes (in c-toxcore format) to load instead of the
  profile file. -/
  initial : Option ByteArray := none
  /-- UDP port to bind (0 selects a free port). -/
  port : UInt16 := 0
  /-- Enable UDP transport. If false, no UDP socket is opened and all traffic
  uses TCP relays. -/
  udp : Bool := true
  /-- Enable dual-stack IPv6 sockets. If false, bind IPv4-only sockets. -/
  ipv6 : Bool := true
  /-- If set, run a TCP relay server on this port. Set `localDiscovery := false`
  on a public relay so clients cannot forward onion packets to the local network. -/
  relayPort : Option UInt16 := none
  /-- Enable local peer discovery to announce this node and accept peers on the local
  network. -/
  localDiscovery : Bool := true
  /-- Handshake policy for peer sessions. -/
  handshakeMode : Session.HandshakeMode := .preferNoise
  /-- Enable the onion router layer. If unset, this defaults to
  `udp || relayPort.isSome`. -/
  onionRouter : Option Bool := none
  /-- Enable the legacy conference layer. -/
  conferences : Bool := true
  /-- Enable the group chat layer. -/
  groups : Bool := true
  /-- Target client's window shared between queued client events and the node. -/
  clientWindow : Nat := 16384
  /-- Optional proxy for outgoing TCP connections. We don't use UDP then. It can't go
  through the proxy, and would show our address. -/
  proxy : Option Io.Proxy := none
  /-- Optional callback for log records emitted by the node. -/
  onLog : Option (Framework.Log → IO Unit) := none
  /-- Bootstrap nodes used to join the DHT. -/
  bootstrap : Array (NodeInfo ByteArray) := #[]
  /-- Initial TCP relays to connect to. -/
  relays : Array (NodeInfo ByteArray) := #[]
  /-- How often to turn to `bootstrap` and `relays` again while we're offline. -/
  joinInterval : Duration := .seconds 30
  /-- Optional seed used to generate keys for a new profile. Tests can set this
  to produce deterministic keys in every run. -/
  seed : Option (Bytes 32) := none

def Options.usesUdp (options : Options) : Bool :=
  options.udp && options.proxy.isNone

/-- Public identity key of a user. -/
abbrev UserKey := PublicKey ByteArray .identity
/-- Public node ID of a node. -/
abbrev NodeId := PublicKey ByteArray .node
/-- Public signing key identifying a group. -/
abbrev GroupId := Group.GroupId ByteArray
/-- Public key of a group member. Each user uses a separate key in every
group. -/
abbrev GroupMember := PublicKey ByteArray .member
abbrev ConferenceId := Conference.Id
abbrev ConferenceMember := Conference.MemberInfo ByteArray
abbrev ConferenceOfflinePeer := Conference.OfflinePeerInfo ByteArray
abbrev GroupSendResult := Group.SendResult ByteArray

structure ContactInfo where
  key : UserKey
  online : Bool
  route : Option Transport
  name : ByteArray
  statusMessage : ByteArray
  status : UserStatus
  typing : Bool
  /-- When the contact was last online (seconds since 1970, or 0 if unknown). -/
  lastSeen : UInt64

structure GroupInfo where
  id : GroupId
  name : ByteArray
  topic : ByteArray
  /-- True if the group is closed (invite-only). -/
  closed : Bool
  peerLimit : UInt16
  /-- Voice policy (roles allowed to speak). -/
  voice : Group.Voice
  /-- True if topic changes are restricted to moderators and the founder. -/
  topicLocked : Bool
  password : ByteArray
  /-- Local member key in this group. -/
  self : GroupMember
  nick : ByteArray
  role : Group.Role
  status : Group.Status
  /-- True if currently connected (not joining or leaving). -/
  connected : Bool

abbrev GroupMemberInfo := Group.GroupMemberInfo ByteArray

private abbrev LiveNode := Node ByteArray Sodium.Secret
private abbrev LiveEntropy := Entropy ByteArray Sodium.Secret

private def secretCodec : Save.SecretCodec Sodium.Secret :=
  ⟨Sodium.Secret.ofBytes, Sodium.Secret.toBytes⟩

/-- Serialise a node profile in c-toxcore savedata format. Returns empty bytes
if the identity secret or messaging section is missing. -/
def saveBytes (node : Node ByteArray Sodium.Secret) (unix : UnixTime) : ByteArray :=
  Node.Save.encodeNode secretCodec node unix

/-- Queued node operation and callbacks to run on completion or shutdown. -/
private structure Command where
  run : LiveNode → Clock → LiveEntropy → LiveNode × Node.StepOut ByteArray × BaseIO Unit
  cancel : BaseIO Unit := pure ()
  fromNode : Bool := false
  mutates : Bool := true

private def noopCommand : Command :=
  { run := fun n _ _ => (n, {}, pure ()), mutates := false }

private instance : Inhabited Command := ⟨noopCommand⟩

/-- A running Tox client. -/
structure Client where
  private commands : Std.CloseableChannel Command
  private events : Std.CloseableChannel (Event × Bool)
  private stopping : IO.Ref Bool
  private stopped : IO.Promise Unit
  private taken : IO.Ref Nat
  private needsWindow : IO.Ref Bool
  private wakePending : IO.Ref Bool
  private timing : IO.Ref StepTiming
  /-- When to check next if we're offline, and join the network again if we are. -/
  private joinAt : IO.Ref Time
  private windowCap : Nat
  private ipv6 : Bool
  /-- The bound local UDP port (0 when UDP is disabled). -/
  port : UInt16

namespace Client

/-- Minimum interval between throttled profile writes. -/
private def saveInterval : Duration := Duration.seconds 1

private def splitEntropy (e : LiveEntropy) : LiveEntropy × LiveEntropy :=
  let (s, e') := e.secretKey (role := .node)
  (⟨s.secret, 0⟩, e')

private def mergeOut (a b : Node.StepOut ByteArray) : Node.StepOut ByteArray :=
  { io := a.io ++ b.io, events := a.events ++ b.events, logs := a.logs ++ b.logs }

/-- Runtime sockets, profile path, and log sink for the client. -/
private structure World where
  udp : Option Udp
  tcp : Tcp
  profile : Option System.FilePath
  onLog : Option (Framework.Log → IO Unit)
  /-- Nodes and relays to join the network with. -/
  entries : Array (Io.Event ByteArray)
  joinInterval : Duration

/-- Profile persistence state for throttled saves. -/
private structure SaveState where
  written : ByteArray := .empty
  dirty : Bool := false
  lastSaved : Option Time := none

private def markDirty (w : World) (save : SaveState) : SaveState :=
  if w.profile.isSome then { save with dirty := true } else save

private def emitLogs (onLog : Option (Framework.Log → IO Unit)) (logs : Array Framework.Log) : IO Unit := do
  let some sink := onLog | return
  for entry in logs do
    try sink entry catch _ => pure ()

/-- True for events that should flush the profile before callers observe them. -/
private def isProfileEvent : Event → Bool
  | .messaging (.contactConnection ..) | .messaging (.contactName ..)
  | .messaging (.contactStatusMessage ..) | .messaging (.contactStatus ..) => true
  | .conference (.connected ..) | .conference (.title ..)
  | .conference (.peersChanged ..) | .conference (.peerName ..) => true
  | .group (.custom ..) | .group (.customPrivate ..) => false
  | .group _ => true
  | _ => false

/-- Write the profile if it changed since the last save. Round the Unix timestamp
to whole minutes so last-seen times change at most once a minute. The client
keeps running if this fails (e.g. on a full disk) and tries again after
`saveInterval`. -/
private def writeProfile (w : World) (node : LiveNode) (save : SaveState) (now : Time) :
    Async SaveState := do
  let some path := w.profile | return { save with dirty := false }
  let unix ← readUnix
  let rounded := UnixTime.ofSeconds (unix.seconds / 60 * 60)
  let bytes := saveBytes node rounded
  let next : SaveState := { written := save.written, dirty := false, lastSaved := some now }
  if bytes == save.written || bytes.isEmpty then return next
  try
    Io.replaceFile path bytes
    return { next with written := bytes }
  catch e =>
    emitLogs w.onLog #[{ level := .error, layer := none, message := s!"can't save the profile: {e}" }]
    return { next with dirty := true }

private def saveDue (w : World) (save : SaveState) (now : Time) : Option Time :=
  if w.profile.isNone || !save.dirty then none
  else
    match save.lastSaved with
    | none => some now
    | some t => some (t + saveInterval)

private def flushDirty (w : World) (node : LiveNode) (save : SaveState) (now : Time) :
    Async SaveState := do
  match saveDue w save now with
  | some due => if due ≤ now then writeProfile w node save now else pure save
  | none => pure save

/-- Dispatch outgoing network actions to the sockets. -/
private def deliverIo (w : World) (outputs : Array (Io.Out ByteArray)) : Async Unit := do
  for output in outputs do
    match output with
    | .send to data =>
      if let some udp := w.udp then udp.send to data
    | .broadcast port data =>
      if let some udp := w.udp then udp.broadcast port data
    | .connect stream addr => w.tcp.connect stream addr
    | .write stream bytes => w.tcp.write stream bytes
    | .close stream => w.tcp.close stream

/-- Dispatch logs and outgoing network actions, flush the profile before any
profile-relevant event, and forward events to the caller. `fromNode` is `true`
for events emitted by `Node.step` (which `Node` charged against `clientWindow`),
and `false` for events synthesised from a `Node.call` result. -/
private def deliver (w : World) (client : Client) (node : LiveNode)
    (out : Node.StepOut ByteArray) (save : SaveState) (fromNode : Bool) : Async SaveState := do
  emitLogs w.onLog out.logs
  deliverIo w out.io
  if out.events.isEmpty then return save
  let save ←
    if w.profile.isSome && out.events.any isProfileEvent then
      writeProfile w node save (← readNow)
    else pure save
  for e in out.events do
    discard <| client.events.send (e, fromNode)
  return save

private def runStep (client : Client) (node : LiveNode) (input : Node.Input ByteArray) :
    IO (LiveNode × Node.StepOut ByteArray) := do
  let clock ← readClock
  let entropy ← Sodium.freshEntropy
  let t0 ← IO.monoNanosNow
  let res := node.step clock entropy input
  let t1 ← IO.monoNanosNow
  client.timing.modify (·.record (t1 - t0))
  return res

/-- Return the exact count of `Node.step` events consumed by the caller once
the node holds buffered events or is below half of `client.windowCap`. -/
private def refillWindow (w : World) (client : Client) (node : LiveNode) (save : SaveState) :
    Async (LiveNode × SaveState) := do
  client.wakePending.set false
  let low := node.buffered || node.clientWindow * 2 < client.windowCap
  client.needsWindow.set low
  if low then
    let count ← client.taken.swap 0
    if count > 0 then
      let (node, out) ← runStep client node (.clientTook count)
      let save ← deliver w client node out (markDirty w save) true
      client.needsWindow.set (node.buffered || node.clientWindow * 2 < client.windowCap)
      return (node, save)
  return (node, save)

private def stepInput (w : World) (client : Client) (node : LiveNode) (save : SaveState)
    (input : Node.Input ByteArray) : Async (LiveNode × SaveState) := do
  let (node, out) ← runStep client node input
  let save ← deliver w client node out (markDirty w save) true
  refillWindow w client node save

private def isOffline (node : LiveNode) : IO Bool := do
  let (route, _, _) :=
    node.callMessaging (← readClock) (← Sodium.freshEntropy) (.selfConnection (β := ByteArray))
  return route.isNone

/-- Join the network, or join it again if we're offline for `joinInterval`. The node
asks each bootstrap node only once, and may have no relay left after an outage. -/
private def joinIfOffline (w : World) (client : Client) (node : LiveNode) (save : SaveState)
    (now : Time) : Async (LiveNode × SaveState) := do
  if w.entries.isEmpty || now < (← client.joinAt.get) then return (node, save)
  client.joinAt.set (now + w.joinInterval)
  if ← isOffline node then stepInput w client node save (.io w.entries) else return (node, save)

private def onEventTaken (client : Client) (fromNode : Bool) : BaseIO Unit := do
  if !fromNode then return
  client.taken.modify (· + 1)
  if ← client.needsWindow.get then
    let shouldWake ← client.wakePending.modifyGet fun pending => (!pending, true)
    if shouldWake then
      discard <| client.commands.trySend noopCommand

/-- Close the command channel and cancel all queued callers so none hang. -/
private def failPendingCommands (client : Client) : BaseIO Unit := do
  client.stopping.set true
  discard <| client.commands.close.toBaseIO
  while let some cmd ← client.commands.tryRecv do
    cmd.cancel

/-- Tell everybody that the client has stopped. -/
private def finish (client : Client) : Async Unit := do
  discard <| client.events.close.toBaseIO
  client.stopped.resolve ()

private def shutdown (w : World) (client : Client) (node : LiveNode) (save : SaveState) :
    Async Unit := do
  client.failPendingCommands
  try discard <| writeProfile w node save (← readNow) catch _ => pure ()
  let (_, out) := node.stop (← readClock) (← Sodium.freshEntropy)
  emitLogs w.onLog out.logs
  deliverIo w out.io
  w.tcp.flushAndClose
  client.finish

/-- Result of waiting in the event loop. -/
private inductive Arrival where
  | datagram (data : ByteArray) (source : Option SocketAddr)
  | stream (event : StreamEvent)
  | command (command : Command)
  | nothing

/-- Wait for one arrival and handle it. Returns `none` after shutting down. -/
private def iterate (w : World) (client : Client) (node : LiveNode) (save : SaveState) :
    Async (Option (LiveNode × SaveState)) := do
  if ← client.stopping.get then
    shutdown w client node save
    return none
  let (node, save) ← refillWindow w client node save
  let time ← readNow
  -- Wake when due. Always poll sockets afterwards so a busy node still reads
  -- incoming packets.
  let (node, save) ←
    if node.latest.any (· ≤ time) then stepInput w client node save .wakeUp
    else pure (node, save)
  let (node, save) ← joinIfOffline w client node save time
  let save ← flushDirty w node save (← readNow)
  if ← client.stopping.get then
    shutdown w client node save
    return none
  let now ← readNow
  let joinAt ← if w.entries.isEmpty then pure none else some <$> client.joinAt.get
  let due := Time.earliest joinAt (Time.earliest node.latest (saveDue w save now))
  let wait :=
    if node.buffered && (← client.taken.get) > 0 then 1
    else waitMs now due
  let baseCases : Array (Selectable Arrival) := #[
    .case w.tcp.events.recvSelector fun event => pure (Arrival.stream event),
    .case client.commands.recvSelector fun
      | some command => pure (Arrival.command command)
      | none => pure Arrival.nothing,
    .case (← Selector.sleep (.ofNat wait)) fun _ => pure Arrival.nothing ]
  let cases := match w.udp with
    | some udp =>
      #[.case udp.recvSelector fun received => pure (Arrival.datagram received.1 received.2)]
        ++ baseCases
    | none => baseCases
  let arrival ← Selectable.one cases
  let next (input : Node.Input ByteArray) : Async (Option (LiveNode × SaveState)) :=
    some <$> stepInput w client node save input
  match arrival with
  | .datagram data (some source) => next (.io #[.datagram source data])
  | .stream (.accepted stream) => next (.io #[.accepted stream])
  | .stream (.data stream bytes) => next (.io #[.streamData stream bytes])
  | .stream (.closed stream) => next (.io #[.streamClosed stream])
  | .stream (.blocked stream blocked) => next (.io #[.streamWritable stream (!blocked)])
  | .command command =>
    if ← client.stopping.get then
      command.cancel
      shutdown w client node save
      return none
    let clock ← readClock
    let entropy ← Sodium.freshEntropy
    let (node, out, done) ←
      if command.fromNode then
        let t0 ← IO.monoNanosNow
        let res := command.run node clock entropy
        let t1 ← IO.monoNanosNow
        client.timing.modify (·.record (t1 - t0))
        pure res
      else
        pure (command.run node clock entropy)
    let save := if command.mutates then markDirty w save else save
    let save ←
      try deliver w client node out save command.fromNode
      catch e =>
        command.cancel
        throw e
    done
    some <$> refillWindow w client node save
  | _ => return some (node, save)

/-- Run the client until it's stopped. This must not recurse: if an arrival is
already waiting, `Async` runs the rest on the same stack. -/
private def loop (w : World) (client : Client) (node : LiveNode) (save : SaveState) :
    Async Unit := do
  let mut state := (node, save)
  repeat
    let next ←
      try iterate w client state.1 state.2
      catch e =>
        emitLogs w.onLog #[{ level := .error, layer := none, message := s!"the client stops: {e}" }]
        shutdown w client state.1 (markDirty w state.2)
        pure none
    match next with
    | some next => state := next
    | none => break

end Client

/-- Create the initial node and startup I/O outputs from these options. This
fails if the profile cannot be read or parsed. -/
def initial (options : Options) (clock : Clock) :
    IO (Node ByteArray Sodium.Secret × Array (Io.Out ByteArray)) := do
  let saved ← match options.initial, options.profile with
    | some bytes, _ => pure (some bytes)
    | none, some path => do
      if ← path.pathExists then pure (some (← IO.FS.readBinFile path)) else pure none
    | none, none => pure none
  let (identityKey, nodeSaved, keys) ← match saved with
    | some bytes =>
      let some (idKey, ns, keys) := Node.Save.decodeNode? secretCodec bytes
        | throw (IO.userError "the profile is no Tox save file")
      pure (some idKey, ns, keys)
    | none => pure (none, {}, KeyRing.empty)
  let nodeOpts : Node.Options :=
    { udp := options.usesUdp
      ipv6 := options.ipv6
      lan := options.localDiscovery
      relayServer := options.relayPort.isSome
      onionRouter := options.onionRouter.getD (options.usesUdp || options.relayPort.isSome)
      conferences := options.conferences
      groups := options.groups
      handshakeMode := options.handshakeMode
      initialClientWindow := options.clientWindow }
  let entropy ← match options.seed with
    | some seed => pure (Sodium.entropyOfSeed seed)
    | none => Sodium.freshEntropy
  let (node, ioOut, logs) :=
    Node.start nodeOpts clock entropy (identityKey := identityKey) (saved := nodeSaved)
      (keys := keys)
  Client.emitLogs options.onLog logs
  return (node, ioOut)

/-- Start a background client that runs until `stop` is called. This fails if
the profile cannot be read, the proxy is invalid, or a port cannot be bound. -/
def start (options : Options := {}) : Async Client := do
  if let some proxy := options.proxy then
    if let .error err := proxy.validate then
      throw (IO.userError err)
  let clock ← readClock
  let (node, outputs) ← initial options clock
  let (udp, boundPort) ←
    if options.usesUdp then
      let sock ← Udp.open options.port options.ipv6
      pure (some sock, ← sock.port)
    else
      pure (none, 0)
  let tcp ← Tcp.new options.proxy options.ipv6
  let world : Client.World :=
    { udp, tcp, profile := options.profile, onLog := options.onLog
      entries := options.bootstrap.map .bootstrap ++ options.relays.map .addRelay
      joinInterval := options.joinInterval }
  let client : Client :=
    { commands := ← Std.CloseableChannel.new
      events := ← Std.CloseableChannel.new
      stopping := ← IO.mkRef false
      stopped := ← IO.Promise.new
      taken := ← IO.mkRef 0
      needsWindow := ← IO.mkRef false
      wakePending := ← IO.mkRef false
      timing := ← IO.mkRef {}
      joinAt := ← IO.mkRef clock.now
      windowCap := options.clientWindow
      ipv6 := options.ipv6
      port := boundPort }
  let (node, save) ←
    try
      let relayPort ← match options.relayPort with
        | some port => tcp.listenPort port options.ipv6
        | none => pure none
      -- Deliver startup outputs first, such as saved relay connections.
      Client.deliverIo world outputs
      let save : Client.SaveState := { dirty := options.profile.isSome }
      -- We can't reach our own relay through a proxy.
      let (node, save) ← match relayPort.filter fun _ => options.proxy.isNone with
        | some port =>
          let own : NodeInfo ByteArray := ⟨⟨Net.Ip.localhost, port⟩, node.nodePublic⟩
          Client.stepInput world client node save (.io #[.addRelay own])
        | none => pure (node, save)
      Client.joinIfOffline world client node save clock.now
    catch e =>
      client.failPendingCommands
      tcp.closeAll
      client.finish
      throw e
  background do
    try Client.loop world client node save
    finally
      client.failPendingCommands
      tcp.closeAll
      client.finish
  return client

namespace Client

private def submit (client : Client)
    (f : LiveNode → Clock → LiveEntropy → α × LiveNode × Node.StepOut ByteArray)
    (fromNode : Bool := false) (mutates : Bool := true) : Async α := do
  if ← client.stopping.get then
    throw (IO.userError "the Tox client has stopped")
  let promise : IO.Promise (Option α) ← IO.Promise.new
  let command : Command :=
    { run := fun node clock entropy =>
        let (a, node, out) := f node clock entropy
        (node, out, promise.resolve (some a))
      cancel := promise.resolve none
      fromNode
      mutates }
  if !(← client.commands.trySend command) then
    throw (IO.userError "the Tox client has stopped")
  match ← await promise.result? with
  | some (some a) => return a
  | _ => throw (IO.userError "the Tox client has stopped")

/-- Run a node operation on the client loop and return the result. -/
def call (client : Client)
    (f : Node ByteArray Sodium.Secret → Clock → Entropy ByteArray Sodium.Secret →
      α × Node ByteArray Sodium.Secret × Node.StepOut ByteArray) : Async α :=
  client.submit f

private def step (client : Client) (input : Node.Input ByteArray) : Async Unit :=
  client.submit (fromNode := true) fun node clock entropy =>
    let (node, out) := node.step clock entropy input
    ((), node, out)

/-- Run one `Messaging.ClientOp` on the client loop. -/
def callMessaging (client : Client) (op : Messaging.ClientOp ByteArray α) : Async α :=
  client.call fun node clock entropy => node.callMessaging clock entropy op

private def queryMessaging (client : Client) (op : Messaging.ClientOp ByteArray α) : Async α :=
  client.submit (mutates := false) fun node clock entropy => node.callMessaging clock entropy op

/-- Run one `Conference.ClientOp` on the client loop. -/
def callConference (client : Client) (op : Conference.ClientOp ByteArray α) : Async α :=
  client.call fun node clock entropy => node.callConference clock entropy op

private def queryConference (client : Client) (op : Conference.ClientOp ByteArray α) : Async α :=
  client.submit (mutates := false) fun node clock entropy => node.callConference clock entropy op

/-- Run one `Group.Op` on the client loop without synthesising extra events. -/
def callGroup (client : Client) (op : Group.Op ByteArray α) : Async α :=
  client.call fun node clock entropy => node.callGroup clock entropy op

private def queryGroup (client : Client) (op : Group.Op ByteArray α) : Async α :=
  client.submit (mutates := false) fun node clock entropy => node.callGroup clock entropy op

private def callGroupEmit (client : Client) (op : Group.Op ByteArray α)
    (finish : α → γ × Array Event) : Async γ :=
  client.call fun node clock entropy =>
    let (res, node, out) := node.callGroup clock entropy op
    let (value, extra) := finish res
    (value, node, { out with events := out.events ++ extra })

private def collectInfos (client : Client)
    (list : LiveNode → Clock → LiveEntropy → Array κ × LiveNode × Node.StepOut ByteArray)
    (fetch : LiveNode → Clock → LiveEntropy → κ → Option α × LiveNode × Node.StepOut ByteArray)
    (convert : α → Option γ) : Async (Array γ) :=
  client.submit (mutates := false) fun node clock entropy =>
    let (e0, entropy) := splitEntropy entropy
    let (keys, node, out) := list node clock e0
    let (infos, node, out, _) := keys.foldl (init := (#[], node, out, entropy))
      fun (acc, node, out, e) key =>
        let (ek, e) := splitEntropy e
        let (info?, node, out') := fetch node clock ek key
        let acc := match info?.bind convert with
          | some info => acc.push info
          | none => acc
        (acc, node, mergeOut out out', e)
    (infos, node, out)

/-- Read a value from the current node state. -/
def read (client : Client) (f : Node ByteArray Sodium.Secret → α) : Async α :=
  client.submit (mutates := false) fun node _ _ => (f node, node, {})

private def taken? (client : Client) : Option (Event × Bool) → BaseIO (Option Event)
  | some (ev, fromNode) => do
    client.onEventTaken fromNode
    return some ev
  | none => return none

/-- Wait for the next event. Returns `none` once the client has stopped and there are no more. -/
def next (client : Client) : Async (Option Event) := do
  client.taken? (← await (← client.events.recv))

/-- Selector yielding the next event while updating backpressure accounting. -/
def nextSelector (client : Client) : Selector (Option Event) :=
  mapSelectorM client.events.recvSelector client.taken?

/-- Wait up to `timeoutMs` milliseconds for the next event. -/
def nextTimeout (client : Client) (timeoutMs : Nat) : Async (Option Event) := do
  Selectable.one #[
    .case client.nextSelector pure,
    .case (← Selector.sleep (.ofNat (max timeoutMs 1))) fun _ => pure none ]

/-- Stop the client, save the profile, flush outgoing TCP writes, and wait until
the background loop finishes. -/
def stop (client : Client) : Async Unit := do
  client.stopping.set true
  -- Close the command channel to reject new calls and wake the loop.
  discard <| client.commands.close.toBaseIO
  discard <| await client.stopped.result?

/-! ### Self -/

/-- Return the Tox address that others use to add us. -/
def address (client : Client) : Async Address :=
  client.queryMessaging .address

def nospam (client : Client) : Async Messaging.Nospam :=
  client.queryMessaging .nospam

/-- Set the 4-byte nospam value used in our Tox address. -/
def setNospam (client : Client) (nospam : Messaging.Nospam) : Async Unit :=
  client.callMessaging (.setNospam nospam)

def publicKey (client : Client) : Async UserKey :=
  client.read (·.identityPublic)

def nodeId (client : Client) : Async NodeId :=
  client.read (·.nodePublic)

/-- Export the 32-byte identity secret key for backup or migration. -/
def exportIdentitySecret (client : Client) : Async (Option (Bytes 32)) :=
  client.read fun node => node.exportIdentitySecret.map Sodium.secretToBytes

/-- Return a human-readable status snapshot across active layers. -/
def status (client : Client) : Async String :=
  client.submit (mutates := false) fun node clock _ => (node.status clock.now, node, {})

/-- Return runtime counters collected by the node. -/
def metrics (client : Client) : Async Framework.Metrics :=
  client.read (·.metrics)

/-- Return inner packet counts reported by active layers. -/
def layerCounts (client : Client) : Async (List (Framework.LayerId × Framework.PacketCounts)) :=
  client.read (·.layerCounts)

/-- Return collection sizes across the key ring and active layers. -/
def sizes (client : Client) : Async (List Framework.Size) :=
  client.read (·.sizes)

/-- Return step count and duration totals measured on the client loop. -/
def stepTiming (client : Client) : Async StepTiming := do
  return ← client.timing.get

def name (client : Client) : Async ByteArray :=
  client.queryMessaging .name

/-- Set the local display name. Returns false if the name is too long. -/
def setName (client : Client) (name : ByteArray) : Async Bool :=
  Except.isOk <$> client.callMessaging (.setName name)

def statusMessage (client : Client) : Async ByteArray :=
  client.queryMessaging .statusMessage

/-- Set the local status message. Returns false if the message is too long. -/
def setStatusMessage (client : Client) (message : ByteArray) : Async Bool :=
  Except.isOk <$> client.callMessaging (.setStatusMessage message)

def userStatus (client : Client) : Async UserStatus :=
  client.queryMessaging .userStatus

def setStatus (client : Client) (status : UserStatus) : Async Unit :=
  client.callMessaging (.setUserStatus status)

/-- Generate a new nospam value. This invalidates the old address for incoming
contact requests. -/
def newAddress (client : Client) : Async Address :=
  client.call fun node clock entropy =>
    let (nospam, entropy) := entropy.bytes 4
    let (e1, e2) := splitEntropy entropy
    let ((), node, out1) := node.callMessaging clock e1 (.setNospam nospam)
    let (addr, node, out2) := node.callMessaging clock e2 .address
    (addr, node, mergeOut out1 out2)

/-- Check whether contacts can find us. -/
def isConnected (client : Client) : Async Bool :=
  Option.isSome <$> client.queryMessaging .selfConnection

/-- Bootstrap into the DHT using a known node. -/
def bootstrap (client : Client) (peer : NodeInfo ByteArray) : Async Unit :=
  client.step (.io #[.bootstrap peer])

/-- Resolve `host` and bootstrap into the DHT using each returned address.
Returns the number of resolved addresses passed to the node. -/
def bootstrapHost (client : Client) (host : String) (port : UInt16) (key : NodeId) :
    Async Nat := do
  let addrs ← resolveHost host port client.ipv6
  for addr in addrs do
    client.bootstrap ⟨addr, key⟩
  return addrs.size

/-- Add and connect to a known TCP relay. -/
def addRelay (client : Client) (relay : NodeInfo ByteArray) : Async Unit :=
  client.step (.io #[.addRelay relay])

/-- Resolve `host` and add each returned address as a TCP relay. Returns the
number of resolved addresses passed to the node. -/
def addRelayHost (client : Client) (host : String) (port : UInt16) (key : NodeId) :
    Async Nat := do
  let addrs ← resolveHost host port client.ipv6
  for addr in addrs do
    client.addRelay ⟨addr, key⟩
  return addrs.size

/-- Serialise the current profile in savedata format. -/
def profile (client : Client) : Async ByteArray :=
  client.submit (mutates := false) fun node clock _ => (saveBytes node clock.unix, node, {})

/-! ### Contacts -/

private def addError? : Except AddError Unit → Option AddError
  | .ok () => none
  | .error e => some e

/-- Send a contact request to the given address. -/
def addContact (client : Client) (address : Address) (message : ByteArray) :
    Async (Option AddError) :=
  addError? <$> client.callMessaging (.addContact address message)

/-- Add a contact by public key (for example to accept a request) without sending
a request. -/
def acceptContact (client : Client) (key : UserKey) : Async (Option AddError) :=
  addError? <$> client.callMessaging (.addContactNoRequest key)

def removeContact (client : Client) (key : UserKey) : Async Unit :=
  discard <| client.callMessaging (.deleteContact key)

private def toContactInfo (f : Messaging.ContactInfo ByteArray) : ContactInfo where
  key := f.key
  online := f.state.isOnline
  route := f.state.route?
  name := f.name
  statusMessage := f.statusMessage
  status := f.userStatus
  typing := f.typing
  lastSeen := (f.lastSeen.map (·.toUInt64)).getD 0

def contacts (client : Client) : Async (Array ContactInfo) :=
  client.collectInfos
    (fun node clock e => node.callMessaging clock e .contacts)
    (fun node clock e key => node.callMessaging clock e (.contactInfo key))
    (some ∘ toContactInfo)

def contactInfo? (client : Client) (key : UserKey) : Async (Option ContactInfo) :=
  (·.map toContactInfo) <$> client.queryMessaging (.contactInfo key)

/-- Return the number of paced reliable send slots currently open for a contact. -/
def contactWindow (client : Client) (contact : UserKey) : Async Nat :=
  client.queryMessaging (.contactWindow contact)

/-- Send a message to an online contact and return its message ID. A matching
read receipt confirms delivery. -/
def sendMessage (client : Client) (contact : UserKey) (text : ByteArray) (action : Bool := false) :
    Async (Option UInt32) :=
  Except.toOption <$> client.callMessaging (.sendMessage contact action text)

/-- Set our typing indicator for the given contact. -/
def setTyping (client : Client) (contact : UserKey) (typing : Bool) : Async Unit :=
  discard <| client.callMessaging (.setTyping contact typing)

/-- Send a custom reliable packet to a contact (delivered in order). The first
byte must be 69 (ToxAV MSI) or in the range 160 to 191. -/
def sendReliable (client : Client) (contact : UserKey) (data : ByteArray) : Async Bool :=
  Except.isOk <$> client.callMessaging (.sendReliable contact data)

/-- Send a custom unreliable packet to a contact (may be dropped). The first byte must
be in 192 to 198 or 200 to 254 (199 is reserved for conferences). -/
def sendUnreliable (client : Client) (contact : UserKey) (data : ByteArray) : Async Bool :=
  Except.isOk <$> client.callMessaging (.sendUnreliable contact data)

/-! ### Files -/

/-- Offer a file to a contact and return the file identifier. Send requested
chunks with `sendFileChunk`. -/
def sendFile (client : Client) (contact : UserKey) (name : ByteArray) (size : Option UInt64)
    (kind : UInt32 := 0) : Async (Option FileId) :=
  client.call fun node clock entropy =>
    let (fileId, entropy) := entropy.bytes 32
    let (res, node, out) := node.callMessaging clock entropy (.sendFile contact kind size fileId name)
    (res.toOption, node, out)

/-- Accept, pause, seek, or cancel a file transfer. -/
def controlFile (client : Client) (contact : UserKey) (file : FileId) (control : FileControl) :
    Async Bool :=
  Except.isOk <$> client.callMessaging (.controlFile contact file control)

/-- Send a requested file chunk. If this returns `.error .later`, the connection
has no room yet and the caller should retry. -/
def sendFileChunk (client : Client) (contact : UserKey) (file : FileId) (position : UInt64)
    (data : ByteArray) : Async (Except ChunkError Unit) :=
  client.callMessaging (.sendFileChunk contact file position data)

/-- Return the 32-byte file ID of an active transfer, if it exists. -/
def fileId (client : Client) (contact : UserKey) (file : FileId) : Async (Option (Bytes 32)) :=
  client.queryMessaging (.fileId contact file)

/-! ### Groups -/

/-- Create a new group (open or invite-only) and return the group ID. Anyone
with the key can join an open group, while closed groups require an invite. -/
def groupNew (client : Client) (name nick : ByteArray) (closed : Bool := true) :
    Async (Option GroupId) :=
  let privacy : Group.Privacy := if closed then .closed else .open_
  Except.toOption <$> client.callGroup (.create privacy name nick)

/-- Join an open group by key. Returns false if the group is already joined
(use `groupRejoin` to reconnect) or the arguments are invalid. -/
def groupJoin (client : Client) (group : GroupId) (nick : ByteArray)
    (password : ByteArray := .empty) : Async Bool :=
  Except.isOk <$> client.callGroup (.join group nick password)

/-- Reconnect to an existing active or disconnected group. An empty `nick`
keeps the current nickname, and an empty `password` clears any earlier join
password override. -/
def groupRejoin (client : Client) (group : GroupId) (nick : ByteArray := .empty)
    (password : ByteArray := .empty) : Async Bool :=
  client.callGroupEmit (.rejoin group nick password) fun
    | .ok exited => (true, Api.groupExitedEvents group exited)
    | .error _ => (false, #[])

/-- Accept a group invite from a contact using the invite payload. Returns the
group ID. -/
def groupAccept (client : Client) (contact : UserKey) (invite : Group.InviteData ByteArray)
    (nick : ByteArray) (password : ByteArray := .empty) : Async (Option GroupId) :=
  Except.toOption <$> client.callGroup (.accept contact invite nick password)

/-- Invite an online contact to the group. -/
def groupInvite (client : Client) (group : GroupId) (contact : UserKey) : Async Unit :=
  discard <| client.callGroup (.invite group contact)

/-- Leave the group permanently. -/
def groupLeave (client : Client) (group : GroupId) (message : ByteArray := .empty) : Async Unit :=
  client.callGroupEmit (.leave group message) fun
    | .ok res => ((), Api.groupLeaveEvents group res)
    | .error _ => ((), #[])

/-- Disconnect from the group for now without leaving permanently (use
`groupRejoin` to reconnect). -/
def groupDisconnect (client : Client) (group : GroupId) : Async Bool :=
  client.callGroupEmit (.disconnect group) fun
    | .ok exited => (true, Api.groupExitedEvents group exited)
    | .error _ => (false, #[])

/-- Send a message to all members in the group. Returns the message ID and
any members skipped because the send window was full. -/
def groupSendMessageFull (client : Client) (group : GroupId) (text : ByteArray)
    (action : Bool := false) : Async (Option GroupSendResult) :=
  Except.toOption <$> client.callGroup (.sendMessage group action text)

/-- Send a message to all members in the group and return the message ID. -/
def groupSendMessage (client : Client) (group : GroupId) (text : ByteArray)
    (action : Bool := false) : Async (Option UInt32) :=
  (·.map (·.id)) <$> client.groupSendMessageFull group text action

/-- Send a private message to one member in the group and return the message
number. -/
def groupSendPrivate (client : Client) (group : GroupId) (member : GroupMember) (text : ByteArray)
    (action : Bool := false) : Async (Option UInt32) :=
  Except.toOption <$> client.callGroup (.sendPrivate group member action text)

/-- Send a custom packet to all group members. -/
def groupSendPacket (client : Client) (group : GroupId) (data : ByteArray)
    (reliable : Bool := true) : Async Bool :=
  Except.isOk <$> client.callGroup (.sendCustom group reliable data)

/-- Send a private custom packet to one member in the group. -/
def groupSendPrivatePacket (client : Client) (group : GroupId) (member : GroupMember)
    (data : ByteArray) (reliable : Bool := true) : Async Bool :=
  Except.isOk <$> client.callGroup (.sendCustomPrivate group member reliable data)

def groupSetNick (client : Client) (group : GroupId) (nick : ByteArray) : Async Bool :=
  Except.isOk <$> client.callGroup (.setNick group nick)

def groupSetStatus (client : Client) (group : GroupId) (status : Group.Status) : Async Bool :=
  Except.isOk <$> client.callGroup (.setStatus group status)

/-- Set the group topic. This is restricted to moderators and the founder if the
topic is locked. -/
def groupSetTopic (client : Client) (group : GroupId) (topic : ByteArray) : Async Bool :=
  Except.isOk <$> client.callGroup (.setTopic group topic)

/-- Ignore or unignore a member in the group. -/
def groupIgnore (client : Client) (group : GroupId) (member : GroupMember) (ignored : Bool) :
    Async Bool :=
  Except.isOk <$> client.callGroup (.setIgnored group member ignored)

/-- Change the role of a member in the group. Moderators can assign or remove
the observer role, while only the founder can add or remove moderators. -/
def groupSetRole (client : Client) (group : GroupId) (member : GroupMember) (role : Group.Role) :
    Async Bool :=
  Except.isOk <$> client.callGroup (.setRole group member role)

/-- Kick a member from the group. -/
def groupKick (client : Client) (group : GroupId) (member : GroupMember) : Async Bool :=
  client.callGroupEmit (.kick group member) fun
    | .ok (some p) => (true, Api.groupExitedEvents group #[p])
    | .ok none => (true, #[])
    | .error _ => (false, #[])

/-- Set the group peer limit (founder only, like the settings below). -/
def groupSetPeerLimit (client : Client) (group : GroupId) (limit : UInt16) : Async Bool :=
  Except.isOk <$> client.callGroup (.setPeerLimit group limit)

def groupSetClosed (client : Client) (group : GroupId) (closed : Bool) : Async Bool :=
  let privacy : Group.Privacy := if closed then .closed else .open_
  client.callGroupEmit (.setPrivacy group privacy) fun
    | .ok changed => (true, Api.groupPrivacyEvents group privacy changed)
    | .error _ => (false, #[])

/-- Set the password required to join the group. An empty password clears it. -/
def groupSetPassword (client : Client) (group : GroupId) (password : ByteArray) : Async Bool :=
  Except.isOk <$> client.callGroup (.setPassword group password)

def groupSetVoice (client : Client) (group : GroupId) (voice : Group.Voice) : Async Bool :=
  Except.isOk <$> client.callGroup (.setVoice group voice)

def groupSetTopicLock (client : Client) (group : GroupId) (locked : Bool) : Async Bool :=
  Except.isOk <$> client.callGroup (.setTopicLock group locked)

private def toGroupInfo (g : Group.GroupInfo ByteArray) : GroupInfo where
  id := g.id
  name := g.name
  topic := g.topic
  closed := g.privacy.isClosed
  peerLimit := g.peerLimit
  voice := g.voice
  topicLocked := g.topicLocked
  password := g.password
  self := g.self
  nick := g.nick
  role := g.role
  status := g.status
  connected := g.state == .connected

/-- Return all joined groups (except those currently leaving). -/
def groups (client : Client) : Async (Array GroupInfo) :=
  client.collectInfos
    (fun node clock e => node.callGroup clock e .list)
    (fun node clock e id => node.callGroup clock e (.info id))
    fun g => if g.state == .leaving then none else some (toGroupInfo g)

def group? (client : Client) (group : GroupId) : Async (Option GroupInfo) :=
  (·.map toGroupInfo) <$> client.queryGroup (.info group)

/-- Return confirmed members in the group (excluding self). -/
def groupMembers (client : Client) (group : GroupId) : Async (Array GroupMemberInfo) :=
  client.queryGroup (.members group)

/-- Serialise one group as a save file that has nothing else in it. Returns `none` if the
group is unknown or a signing key handle is missing. -/
def groupSaveOne (client : Client) (group : GroupId) : Async (Option ByteArray) :=
  client.submit (mutates := false) fun node clock entropy =>
    let (saved?, node, out) := node.callGroup clock entropy (.saveOne group)
    (saved?.bind (Node.Save.encodeGroup? secretCodec node.keys), node, out)

/-! ### Conferences -/

/-- Create a text conference (or an audio conference if `audio` is true) and
return its ID. -/
def conferenceNew (client : Client) (audio : Bool := false) : Async (Option ConferenceId) :=
  Except.toOption <$> client.callConference (.create (if audio then .av else .text))

/-- Invite an online contact to the conference. -/
def conferenceInvite (client : Client) (conference : ConferenceId) (contact : UserKey) :
    Async Bool :=
  Except.isOk <$> client.callConference (.invite conference contact)

/-- Join a conference from a contact invite using the invite cookie. -/
def conferenceJoin (client : Client) (contact : UserKey) (cookie : ByteArray) :
    Async (Option ConferenceId) :=
  Except.toOption <$> client.callConference (.join contact cookie)

/-- Leave a conference (permanently if `forGood` is true, or disconnect to
rejoin later). -/
def conferenceLeave (client : Client) (conference : ConferenceId) (forGood : Bool := true) :
    Async Unit :=
  discard <| client.callConference (.leave conference forGood)

def conferenceSendMessage (client : Client) (conference : ConferenceId) (text : ByteArray)
    (action : Bool := false) : Async Bool :=
  Except.isOk <$> client.callConference (.sendMessage conference action text)

def conferenceSetTitle (client : Client) (conference : ConferenceId) (title : ByteArray) :
    Async Bool :=
  Except.isOk <$> client.callConference (.setTitle conference title)

/-- Send an unreliable packet (for example audio) to an audio conference. -/
def conferenceSendUnreliable (client : Client) (conference : ConferenceId) (data : ByteArray) :
    Async Bool :=
  Except.isOk <$> client.callConference (.sendUnreliable conference data)

/-- Return the IDs of all joined conferences. -/
def conferences (client : Client) : Async (Array ConferenceId) :=
  client.queryConference .list

def conferenceTitle (client : Client) (conference : ConferenceId) : Async ByteArray :=
  (·.getD .empty) <$> client.queryConference (.title conference)

/-- Return all members in the conference (including self). -/
def conferenceMembers (client : Client) (conference : ConferenceId) :
    Async (Array ConferenceMember) :=
  client.queryConference (.peers conference)

/-- Return offline offline peers kept for the conference. -/
def conferenceOfflinePeers (client : Client) (conference : ConferenceId) :
    Async (Array ConferenceOfflinePeer) :=
  client.queryConference (.offlinePeers conference)

/-- Set the maximum number of offline peers to keep for the conference. -/
def conferenceSetMaxOffline (client : Client) (conference : ConferenceId) (limit : Nat) :
    Async Bool :=
  Except.isOk <$> client.callConference (.setMaxOffline conference limit)

/-- Check whether the conference is joined and not stopped. -/
def conferenceIsConnected (client : Client) (conference : ConferenceId) : Async Bool :=
  client.queryConference (.isConnected conference)

/-- Serialise one conference in c-toxcore save format. Returns `none` if the
conference is unknown. -/
def conferenceSaveOne (client : Client) (conference : ConferenceId) : Async (Option ByteArray) :=
  (·.map Save.Conference.encodeOne) <$> client.queryConference (.saveOne conference)

/-- Pass each event to `handle` until somebody stops the client. -/
def handleEvents (client : Client) (handle : Client → Event → Async Unit) : Async Unit := do
  repeat
    if ← client.stopping.get then break
    let some event ← client.next | break
    handle client event

end Client

/-- Run a client and pass each event to `handle`. This ends when `handle` stops the client. -/
def run (options : Options) (handle : Client → Event → Async Unit) : Async Unit := do
  let client ← start options
  try client.handleEvents handle
  finally client.stop

end Tox
