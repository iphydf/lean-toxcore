import Std.Async
import Tox.Crypto.Sodium
import Tox.Node.Bootstrap
import Tox.Node.Info
import Tox.Io.Dns
import Tox.Io.Runtime
import Tox.Io.Tcp
import Tox.Io.Udp

/-!
Standalone DHT node running on the real network. This node joins the DHT,
forwards onion packets, and stores announce entries.

    dht_node SECONDS [--port PORT] [--message TEXT] [--ipv6|--no-ipv6] [--lan]
             [HOST PORT KEY | HOST:PORT:KEY]...

Bootstrap from the given nodes (IPv4 or IPv6 addresses and hex keys), run for
`SECONDS` seconds, and print the routing table size. If the routing table is still
empty when the run finishes, exit with status 1.

If `--port` is set, the node binds to that port and also runs a TCP relay on
the same port. It responds to bootstrap info requests with the reported
version and message.
-/

open Std.Async
open Tox Tox.Crypto Tox.Net Tox.Wire Tox.Io
open scoped Tox.Crypto.Sodium

abbrev Boot := Node.Bootstrap ByteArray Sodium.Secret

private def parseNode (host : String) (port : UInt16) (key : String) :
    Option (NodeInfo ByteArray) := do
  guard (port != 0)
  return ⟨⟨← parseIp host, port⟩, ⟨Fixed.ofConcrete (← Bytes.ofHex? key)⟩⟩

private def parseNodeSpec (spec : String) : Option (NodeInfo ByteArray) := do
  let (host, port, key) ← parseNodeInfo spec
  parseNode host port key

structure Options where
  port : Option UInt16 := none
  message : String := ""
  ipv6 : Bool := true
  lan : Bool := false
  nodes : List (NodeInfo ByteArray) := []

def parseOptions (options : Options := {}) : List String → Option Options
  | [] => some options
  | "--port" :: port :: rest => do
    parseOptions { options with port := some (← parsePort port) } rest
  | "--message" :: message :: rest => parseOptions { options with message } rest
  | "--ipv6" :: rest => parseOptions { options with ipv6 := true } rest
  | "--no-ipv6" :: rest => parseOptions { options with ipv6 := false } rest
  | "--lan" :: rest => parseOptions { options with lan := true } rest
  | arg :: rest =>
    if let some node := parseNodeSpec arg then
      parseOptions { options with nodes := options.nodes ++ [node] } rest
    else
      match rest with
      | port :: key :: tail => do
        let node ← parseNode arg (← parsePort port) key
        parseOptions { options with nodes := options.nodes ++ [node] } tail
      | _ => none

/-- Version number reported in bootstrap info responses. -/
def version : UInt32 := 1

/-- Node sockets and the bootstrap info message. -/
structure World where
  udp : Udp
  tcp : Tcp
  message : ByteArray

/-- Dispatch outgoing I/O operations to the UDP and TCP sockets. -/
def deliver (w : World) (outputs : Array (Io.Out ByteArray)) : Async Unit := do
  for output in outputs do
    match output with
    | .send to data => w.udp.send to data
    | .broadcast port data => w.udp.broadcast port data
    | .connect stream addr => w.tcp.connect stream addr
    | .write stream bytes => w.tcp.write stream bytes
    | .close stream => w.tcp.close stream

/-- Print warning and error log records to stderr. -/
def printLogs (logs : Array Framework.Log) : IO Unit := do
  for entry in logs do
    let level? := match entry.level with
      | .warn => some "warn"
      | .error => some "error"
      | .debug | .info => none
    if let some level := level? then
      let tag := match entry.layer with
        | some layer => s!" [{Node.layerName layer}]"
        | none => ""
      IO.eprintln s!"{level}{tag}: {entry.message}"

/-- Run one step using the current clock and fresh entropy, then send outgoing
packets and stream updates. -/
def step (w : World) (node : Boot) (input : Node.Bootstrap.Input ByteArray) : Async Boot := do
  let (node, out) := node.step (← readClock) (← Sodium.freshEntropy) input
  printLogs out.logs
  deliver w out.io
  return node

/-- Print a line and flush stdout immediately (even when stdout is not a TTY). -/
def say (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

def report (node : Boot) : IO Unit :=
  say s!"routing table: {node.routingTableSize} nodes, announces: {node.announceCount}, relay clients: {node.clientCount}"

inductive Arrival where
  | datagram (data : ByteArray) (source : Option SocketAddr)
  | stream (event : StreamEvent)
  | nothing

/-- Handle one arrival and return the node and next report time. The `Bool` is
false once `stop` has passed. -/
def iterate (w : World) (node : Boot) (stop next : Time) : Async (Bool × Boot × Time) := do
  let time ← readNow
  if stop ≤ time then return (false, node, next)
  let next ←
    if next ≤ time then
      report node
      pure (time + Duration.seconds 5)
    else pure next
  -- Wake when due. We still poll the sockets on every iteration.
  let node ← if node.latest.any (· ≤ time) then step w node .wakeUp else pure node
  let now ← readNow
  if stop ≤ now then return (false, node, next)
  let due := (next :: node.latest.toList).foldl Time.min stop
  let wait := waitMs now (some due)
  let arrival ← Selectable.one #[
    .case w.udp.recvSelector fun received => pure (Arrival.datagram received.1 received.2),
    .case w.tcp.events.recvSelector fun event => pure (Arrival.stream event),
    .case (← Selector.sleep (.ofNat wait)) fun _ => pure Arrival.nothing ]
  let next' (input : Node.Bootstrap.Input ByteArray) : Async (Bool × Boot × Time) := do
    return (true, ← step w node input, next)
  match arrival with
  | .datagram data (some source) =>
    if let some response := Node.Info.answer version w.message data then
      w.udp.send source response
      return (true, node, next)
    else
      next' (.io #[.datagram source data])
  | .stream (.accepted stream) => next' (.io #[.accepted stream])
  | .stream (.data stream bytes) => next' (.io #[.streamData stream bytes])
  | .stream (.closed stream) => next' (.io #[.streamClosed stream])
  | .stream (.blocked stream blocked) => next' (.io #[.streamWritable stream (!blocked)])
  | _ => return (true, node, next)

/-- Run the node until `stop`. This must not recurse: if an arrival is already
waiting, `Async` runs the rest on the same stack. -/
def loop (w : World) (node : Boot) (stop next : Time) : Async Boot := do
  let mut node := node
  let mut next := next
  repeat
    let (running, node', next') ← iterate w node stop next
    node := node'
    next := next'
    if !running then break
  return node

def main (args : List String) : IO UInt32 := do
  let (some seconds, some options) := (args.head?.bind (·.toNat?), parseOptions {} args.tail)
    | IO.eprintln "usage: dht_node SECONDS [--port PORT] [--message TEXT] [--ipv6|--no-ipv6] [--lan] [HOST PORT KEY | HOST:PORT:KEY]..."
      return 2
  let udp ← Udp.open (options.port.getD 0) options.ipv6
  say s!"listening on port {← udp.port}"
  let startClock ← readClock
  let (node, startOut, startLogs) :=
    Node.Bootstrap.start
      { ipv6 := options.ipv6, lan := options.lan, relayServer := options.port.isSome }
      startClock (← Sodium.freshEntropy)
  printLogs startLogs
  let run : Async Nat := do
    let w : World := ⟨udp, ← Tcp.new (ipv6 := options.ipv6), options.message.toUTF8⟩
    if let some port := options.port then
      w.tcp.listen port options.ipv6
    -- Print the key after listening so callers can connect right away.
    say s!"Node ID: {toHex node.nodePublic.bytes.data}"
    deliver w startOut
    let mut node := node
    for peer in options.nodes do
      node ← step w node (.io #[.bootstrap peer])
    node ← loop w node (startClock.now + Duration.seconds seconds) startClock.now
    -- Report and read routingTableSize before stop, in case stop clears clients.
    report node
    let close := node.routingTableSize
    let (_, stopOut) := node.stop (← readClock) (← Sodium.freshEntropy)
    printLogs stopOut.logs
    deliver w stopOut.io
    w.tcp.flushAndClose
    return close
  let close ← run.block
  return if close == 0 then 1 else 0
