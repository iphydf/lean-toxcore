import Std.Async
import Std.Data.HashMap
import Std.Sync.Channel
import Std.Sync.Mutex
import Tox.Net.Address
import Tox.Io.Dns
import Tox.Io.Proxy

/-!
TCP connection manager for a node. The core decides which streams to open,
write to, and close. This module reports incoming data and stream events in
arrival order.
-/

namespace Tox.Io

open Std.Async Std.Net
open Tox.Net (SocketAddr StreamId)

/-- Event reported for a TCP stream. -/
inductive StreamEvent where
  /-- Incoming connection accepted from a peer. -/
  | accepted (stream : StreamId)
  | data (stream : StreamId) (bytes : ByteArray)
  /-- The stream closed or failed to connect. -/
  | closed (stream : StreamId)
  /-- Write backpressure changed (queued bytes crossed the high or low watermark). -/
  | blocked (stream : StreamId) (blocked : Bool)

instance : Inhabited StreamEvent := ⟨.closed ⟨false, 0⟩⟩

/-- Maximum number of bytes read per socket receive. -/
def maxRead : UInt64 := 16384

/-- Default capacity of the bounded `Tcp.events` channel. -/
def eventCapacity : Nat := 1024

/-- High watermark for queued outgoing bytes. A stream becomes blocked above
this limit until the queue drops back to `lowWater`. -/
def highWater : Nat := 256 * 1024
def lowWater : Nat := 64 * 1024

/-- Delay in milliseconds before retrying after a failed `accept`. -/
private def acceptRetryMs : Nat := 50

private structure QueueState where
  waiting : Nat := 0
  blocked : Bool := false
  /-- True while one `.blocked` event is waiting for room in `events`. -/
  sending : Bool := false

private structure Stream where
  /-- Queue of outgoing byte chunks. Closing this channel stops the writer. -/
  outgoing : Std.CloseableChannel ByteArray
  /-- Closed when the stream is stopped locally or fails. -/
  stop : Std.CloseableChannel Unit
  /-- Queued byte count and backpressure flag, updated together. -/
  queue : Std.Mutex QueueState
  /-- Resolved once the writer exits (or connecting fails). -/
  done : IO.Promise Unit

structure Tcp where
  events : Std.Channel StreamEvent
  private capacity : Nat
  private proxy : Option Proxy
  private ipv6 : Bool
  private streams : IO.Ref (Std.HashMap StreamId Stream)
  private writers : IO.Ref (Std.HashMap StreamId (IO.Promise Unit))
  private listeners : IO.Ref (Std.HashMap UInt64 (IO.Promise Unit))
  private nextListener : IO.Ref UInt64
  private listenStop : Std.CloseableChannel Unit
  private accepted : IO.Ref UInt64
  private stopping : IO.Ref Bool

namespace Tcp

/-- Create a TCP manager. If `proxy` is set, it is validated and used for all
outgoing streams. `ipv6` controls proxy hostname lookup. -/
def new (proxy : Option Proxy := none) (ipv6 : Bool := true)
    (capacity : Nat := eventCapacity) : IO Tcp := do
  if let some p := proxy then
    if let .error err := p.validate then
      throw (IO.userError err)
  let cap := max capacity 1
  return {
    events := ← Std.Channel.new (some cap)
    capacity := cap
    proxy
    ipv6
    streams := ← IO.mkRef {}
    writers := ← IO.mkRef {}
    listeners := ← IO.mkRef {}
    nextListener := ← IO.mkRef 0
    listenStop := ← Std.CloseableChannel.new
    accepted := ← IO.mkRef 0
    stopping := ← IO.mkRef false
  }

private def isStopped (tcp : Tcp) (stream : Stream) : BaseIO Bool := do
  return (← tcp.stopping.get) || (← stream.stop.isClosed)

/-- Queue an event without waiting for channel space. Used only for control
events so writers and cleanup paths never block on a full queue. -/
private def tell (tcp : Tcp) (event : StreamEvent) : BaseIO Unit := do
  if ← tcp.stopping.get then return
  discard <| tcp.events.send event

/-- Send an event and wait for channel space, returning false if `stop` closes
first. This applies backpressure to readers and listeners without blocking
shutdown. -/
private def tellWait (tcp : Tcp) (stop : Std.CloseableChannel Unit)
    (event : StreamEvent) : Async Bool := do
  if (← tcp.stopping.get) || (← stop.isClosed) then return false
  if ← tcp.events.trySend event then return true
  let task ← tcp.events.send event
  let sent : Std.CloseableChannel Unit ← Std.CloseableChannel.new
  BaseIO.chainTask task fun _ =>
    discard <| sent.close.toBaseIO
  let ok ← Selectable.one #[
    .case sent.recvSelector fun _ => pure true,
    .case stop.recvSelector fun _ => pure false ]
  return ok && !(← stop.isClosed)

private def drainEvents (tcp : Tcp) : BaseIO Unit := do
  for _ in [0:tcp.capacity] do
    if (← tcp.events.tryRecv).isNone then break

private def finishWriter (tcp : Tcp) (id : StreamId) (stream : Stream) : IO Unit := do
  tcp.writers.modify (·.erase id)
  stream.done.resolve ()

/-- Remove a stream atomically and close the channels. This returns true if the
stream was still registered, so at most one caller emits `.closed`. -/
private def forget (tcp : Tcp) (id : StreamId) : IO Bool := do
  let removed ← tcp.streams.modifyGet fun m => (m[id]?, m.erase id)
  let some stream := removed | return false
  try stream.outgoing.close catch _ => pure ()
  try stream.stop.close catch _ => pure ()
  return true

/-- Register a new stream unless `closeAll` has already started. -/
private def register? (tcp : Tcp) (id : StreamId) : IO (Option Stream) := do
  if ← tcp.stopping.get then return none
  let done ← IO.Promise.new
  let stream : Stream :=
    ⟨← Std.CloseableChannel.new, ← Std.CloseableChannel.new, ← Std.Mutex.new {}, done⟩
  tcp.writers.modify (·.insert id done)
  tcp.streams.modify (·.insert id stream)
  if ← tcp.stopping.get then
    discard <| tcp.forget id
    tcp.finishWriter id stream
    return none
  return some stream

private def finishUnblock (tcp : Tcp) (id : StreamId) (stream : Stream) : BaseIO Unit :=
  stream.queue.atomically do
    let q ← get
    let reblocked ←
      if q.waiting > highWater && !(← tcp.stopping.get) then
        tcp.events.trySend (.blocked id true)
      else
        pure false
    set { q with blocked := reblocked, sending := false }

private def startUnblock (tcp : Tcp) (id : StreamId) (stream : Stream) (waiting : Nat) :
    Std.AtomicT QueueState BaseIO Unit := do
  if ← tcp.stopping.get then
    set ({ waiting, blocked := false, sending := false } : QueueState)
  else if ← tcp.events.trySend (.blocked id false) then
    set ({ waiting, blocked := false, sending := false } : QueueState)
  else
    set ({ waiting, blocked := true, sending := true } : QueueState)
    let task ← tcp.events.send (.blocked id false)
    BaseIO.chainTask task fun _ => tcp.finishUnblock id stream

private def finishBlock (tcp : Tcp) (id : StreamId) (stream : Stream) : BaseIO Unit :=
  stream.queue.atomically do
    let q ← get
    if q.waiting ≤ lowWater then
      tcp.startUnblock id stream q.waiting
    else
      set { q with blocked := true, sending := false }

private def startBlock (tcp : Tcp) (id : StreamId) (stream : Stream) (waiting : Nat) :
    Std.AtomicT QueueState BaseIO Unit := do
  if ← tcp.stopping.get then
    set ({ waiting, blocked := false, sending := false } : QueueState)
  else if ← tcp.events.trySend (.blocked id true) then
    set ({ waiting, blocked := true, sending := false } : QueueState)
  else
    set ({ waiting, blocked := false, sending := true } : QueueState)
    let task ← tcp.events.send (.blocked id true)
    BaseIO.chainTask task fun _ => tcp.finishBlock id stream

/-- Subtract sent bytes and emit `.blocked false` on the transition down to or
below `lowWater`. Never waits on `events`, and keeps at most one `.blocked`
event in flight per stream so transitions stay in order. -/
private def recordSent (tcp : Tcp) (id : StreamId) (stream : Stream) (sent : Nat) : BaseIO Unit :=
  stream.queue.atomically do
    let q ← get
    let waiting := q.waiting - sent
    if waiting ≤ lowWater && q.blocked && !q.sending then
      tcp.startUnblock id stream waiting
    else
      set { q with waiting }

/-- Send queued outgoing chunks in order until the channel closes. -/
private def writer (tcp : Tcp) (id : StreamId) (stream : Stream)
    (socket : TCP.Socket.Client) : Async Unit := do
  repeat
    let some bytes ← await (← stream.outgoing.recv)
      | do
        try socket.shutdown catch _ => pure ()
        break
    let sent ←
      try
        socket.send bytes
        pure true
      catch _ => pure false
    if !sent then
      if ← tcp.forget id then tcp.tell (.closed id)
      break
    tcp.recordSent id stream bytes.size

/-- Forward incoming bytes as events until the stream closes or is stopped. -/
private def reader (tcp : Tcp) (id : StreamId) (stream : Stream)
    (socket : TCP.Socket.Client) : Async Unit := do
  repeat
    let received ←
      try
        Selectable.one #[
          .case (socket.recvSelector maxRead) fun bytes => pure bytes,
          .case stream.stop.recvSelector fun _ => pure none ]
      catch _ => pure none
    let some bytes := received | break
    if !(← tcp.tellWait stream.stop (.data id bytes)) then break
  -- If the stream was already removed, do not emit another close event.
  if ← tcp.forget id then tcp.tell (.closed id)

private def serve (tcp : Tcp) (id : StreamId) (stream : Stream) (socket : TCP.Socket.Client)
    (trailing : ByteArray := .empty) : Async Unit := do
  background do
    try writer tcp id stream socket
    finally tcp.finishWriter id stream
  if !trailing.isEmpty then
    if !(← tcp.tellWait stream.stop (.data id trailing)) then
      if ← tcp.forget id then tcp.tell (.closed id)
      return
  reader tcp id stream socket

/-- Run `action` until it completes or `stop` closes. `Std.Async` cannot cancel
an in-flight TCP connect or DNS lookup, so `onLate` cleans up a result that
arrives after `stop` wins. -/
private def raceStop (stop : Std.CloseableChannel Unit) (action : Async (Option α))
    (onLate : α → Async Unit) : Async (Option α) := do
  if ← stop.isClosed then return none
  let result : Std.CloseableChannel α ← Std.CloseableChannel.new
  background do
    let value? ← try action catch _ => pure none
    if let some value := value? then
      if !(← result.trySend value) then
        try onLate value catch _ => pure ()
    try result.close catch _ => pure ()
  let got ←
    try
      Selectable.one #[
        .case result.recvSelector fun v => pure v,
        .case stop.recvSelector fun _ => pure none ]
    catch _ => pure none
  match got with
  | some value => return some value
  | none =>
    try result.close catch _ => pure ()
    if let some value ← result.tryRecv then
      try onLate value catch _ => pure ()
    return none

private def dial (addr : SocketAddr) : Async (Option TCP.Socket.Client) := do
  try
    let socket ← TCP.Socket.Client.mk
    socket.connect (toNativeSocketAddress addr)
    pure (some socket)
  catch _ => pure none

private def openSocket (tcp : Tcp) (stream : Stream) (addr : SocketAddr) :
    Async (Option (TCP.Socket.Client × ByteArray)) := do
  match tcp.proxy with
  | none =>
    let some socket ← dial addr | return none
    if ← tcp.isStopped stream then
      try socket.shutdown catch _ => pure ()
      return none
    try socket.noDelay catch _ => pure ()
    return some (socket, .empty)
  | some proxy =>
    let addrs ← resolveHost proxy.host proxy.port tcp.ipv6
    for proxyAddr in addrs do
      if ← tcp.isStopped stream then return none
      let some socket ← dial proxyAddr | continue
      if ← tcp.isStopped stream then
        try socket.shutdown catch _ => pure ()
        return none
      try socket.noDelay catch _ => pure ()
      try
        let trailing ← Proxy.handshake proxy.kind socket addr stream.stop
        return some (socket, trailing)
      catch _ =>
        try socket.shutdown catch _ => pure ()
        return none
    return none

/-- Open an outgoing stream. Writes issued before the connection completes stay
queued. -/
def connect (tcp : Tcp) (id : StreamId) (addr : SocketAddr) : Async Unit := do
  let some stream ← tcp.register? id | return
  background do
    let opened? ← raceStop stream.stop (tcp.openSocket stream addr) fun (socket, _) =>
      socket.shutdown
    match opened? with
    | none =>
      if ← tcp.forget id then tcp.tell (.closed id)
      tcp.finishWriter id stream
    | some (socket, trailing) =>
      if ← tcp.isStopped stream then
        try socket.shutdown catch _ => pure ()
        discard <| tcp.forget id
        tcp.finishWriter id stream
      else
        tcp.serve id stream socket trailing

/-- Queue bytes to send on a stream. Chunks are sent in call order. -/
def write (tcp : Tcp) (id : StreamId) (bytes : ByteArray) : IO Unit := do
  let some stream := (← tcp.streams.get)[id]? | return
  let update : BaseIO Unit := stream.queue.atomically do
    if ← stream.outgoing.trySend bytes then
      let q ← get
      let waiting := q.waiting + bytes.size
      if waiting > highWater && !q.blocked && !q.sending then
        tcp.startBlock id stream waiting
      else
        set { q with waiting }
  update

/-- Close a stream. Any bytes already queued are still sent. -/
def close (tcp : Tcp) (id : StreamId) : IO Unit :=
  discard <| tcp.forget id

/-- Close all listeners and open streams without waiting for writers to finish
draining. -/
def closeAll (tcp : Tcp) : IO Unit := do
  tcp.stopping.set true
  try tcp.listenStop.close catch _ => pure ()
  let openStreams ← tcp.streams.modifyGet fun m => (m.toArray, {})
  for (_, stream) in openStreams do
    try stream.outgoing.close catch _ => pure ()
    try stream.stop.close catch _ => pure ()

/-- Close all listeners and open streams and wait for queued writes (including
streams just closed with `close`) and listeners to exit, up to `timeoutMs`
milliseconds. -/
def flushAndClose (tcp : Tcp) (timeoutMs : Nat := 1000) : Async Unit := do
  tcp.closeAll
  tcp.drainEvents
  let pending :=
    (← tcp.writers.get).toArray.map (·.2) ++ (← tcp.listeners.get).toArray.map (·.2)
  if pending.isEmpty || timeoutMs == 0 then return
  let finished : Std.CloseableChannel Unit ← Std.CloseableChannel.new
  background do
    for done in pending do
      discard <| await done.result?
    try finished.close catch _ => pure ()
  Selectable.one #[
    .case finished.recvSelector fun _ => pure (),
    .case (← Selector.sleep (.ofNat timeoutMs)) fun _ => pure () ]
  tcp.drainEvents

private def listenerStopped (tcp : Tcp) : BaseIO Bool := do
  return (← tcp.stopping.get) || (← tcp.listenStop.isClosed)

private def acceptAll (tcp : Tcp) (server : TCP.Socket.Server) : Async Unit := do
  repeat
    if ← tcp.listenerStopped then break
    let accepted : Option TCP.Socket.Client ←
      try
        Selectable.one #[
          .case server.acceptSelector fun socket => pure (some socket),
          .case tcp.listenStop.recvSelector fun _ => pure none ]
      catch _ => pure none
    match accepted with
    | none =>
      if ← tcp.listenerStopped then break
      try
        Selectable.one #[
          .case (← Selector.sleep (.ofNat acceptRetryMs)) fun _ => pure (),
          .case tcp.listenStop.recvSelector fun _ => pure () ]
      catch _ => pure ()
    | some socket =>
      let id : StreamId := ⟨true, ← tcp.accepted.modifyGet fun n => (n, n + 1)⟩
      let some stream ← tcp.register? id
        | do
          try socket.shutdown catch _ => pure ()
          break
      if !(← tcp.tellWait tcp.listenStop (.accepted id)) then
        discard <| tcp.forget id
        tcp.finishWriter id stream
        try socket.shutdown catch _ => pure ()
        break
      try socket.noDelay catch _ => pure ()
      background (tcp.serve id stream socket)

/-- Listen for incoming TCP streams on `port` and return the bound port. Port 0
picks a free port. Returns `none` if `closeAll` has already started. -/
def listenPort (tcp : Tcp) (port : UInt16) (ipv6 : Bool := true) : Async (Option UInt16) := do
  if ← tcp.stopping.get then return none
  let server ← TCP.Socket.Server.mk
  let bindAddr : SocketAddress :=
    if ipv6 then .v6 ⟨.ofParts 0 0 0 0 0 0 0 0, port⟩
    else .v4 ⟨.ofParts 0 0 0 0, port⟩
  server.bind bindAddr
  server.listen 256
  let bound := (← server.getSockName).port
  let lid ← tcp.nextListener.modifyGet fun n => (n, n + 1)
  let done ← IO.Promise.new
  tcp.listeners.modify (·.insert lid done)
  if ← tcp.stopping.get then
    tcp.listeners.modify (·.erase lid)
    done.resolve ()
    return none
  background do
    try acceptAll tcp server
    finally
      tcp.listeners.modify (·.erase lid)
      done.resolve ()
  return some bound

/-- Listen for incoming TCP streams on `port`. When `ipv6` is true, the socket
binds `::` for dual-stack IPv6 and IPv4; otherwise it binds `0.0.0.0`. -/
def listen (tcp : Tcp) (port : UInt16) (ipv6 : Bool := true) : Async Unit :=
  discard <| tcp.listenPort port ipv6

end Tcp

end Tox.Io
