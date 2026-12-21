import Std.Data.TreeSet
import Tox.Framework.Timed
import Tox.Io.Interface
import Tox.RelayServer.Interface
import Tox.Wire.Relay

/-!
TCP relay server layer. Clients that cannot reach each other directly connect
here so the relay can forward packets between them. Two clients are linked only
after both request each other, so strangers cannot probe who is connected.

The relay also passes onion requests from confirmed clients up to `OnionRouter`
and delivers onion responses back on the matching accepted stream.
-/

namespace Tox.RelayServer

open Crypto Framework Net Wire

/-- Hard cap on pending connections in each pre-confirmation stage. -/
def maxPendingLimit : Nat := 256

/-- Hard cap on confirmed clients. -/
def maxClientsLimit : Nat := 32768

/-- Maximum early slack applied to the keepalive ping interval so clients share
wake-ups. -/
def pingSlack : Duration := .seconds 2

/-- Burst size for per-client OOB and onion request buckets. -/
def requestBurst : Nat := 128

/-- Interval to refill one OOB or onion request token. -/
def requestRefill : Duration := .millis 5

/-- Minimum encoded onion hop length accepted in `onionRequest` (peer-enforced).
Matches c-toxcore `TCP_server.c:771`, which closes when `hop` is at most
`2 * ONION_SEND_BASE` (134 bytes, where `ONION_SEND_BASE` is 32 + 19 + 16).
`OnionRouter` drops hops up to 153 bytes (adding the 19-byte address) without
closing the stream, matching `onion_send_1`. -/
def minOnionHopSize : Nat := 2 * (32 + 19 + macSize) + 1

/-- Configuration for a `RelayServer` instance. `maxPending` and `maxClients`
are clamped to `maxPendingLimit` and `maxClientsLimit`. -/
structure Config where
  maxPending : Nat := 256
  maxClients : Nat := 32768
  pingInterval : Duration := Wire.relayPingInterval
  pingTimeout : Duration := Wire.relayPingTimeout
  handshakeTimeout : Duration := Wire.relayConnectTimeout
  deriving DecidableEq, Repr, Inhabited

/-- Timer kind for pending streams waiting in `handshaking` or `unconfirmed`. -/
inductive PendingTimer where
  | expire
  deriving DecidableEq, Ord, Repr

/-- Timer kinds for a confirmed client. `timeout` is checked before `ping` so a
clock jump never masks an unanswered ping. -/
inductive ClientTimer where
  | timeout
  | ping
  deriving DecidableEq, Ord, Repr

/-- Keepalive state for a confirmed client. -/
inductive PingState where
  /-- No ping in flight. `interval` schedules the next ping; `timeoutAt` is the
  deadline if that ping cannot be queued due to backpressure. -/
  | idle (interval : Interval) (timeoutAt : Time)
  /-- Ping `id` was sent at `sentAt`; close at `deadline` without a pong. -/
  | waiting (id : UInt64) (sentAt : Time) (deadline : Time)
  /-- A due ping was refused by a full blocked stream; close at `deadline`
  unless the stream becomes writable first. -/
  | blocked (deadline : Time)
  deriving DecidableEq, Repr

/-- Accepted stream still buffering its 128-byte handshake. -/
structure Handshaking (β : Type) where
  buffer : β
  blocked : Bool := false
  deadline : Time

/-- A stream that finished the handshake and awaits the first valid packet to
prove the handshake was not replayed. -/
structure Unconfirmed (β σ : Type) [WireBytes β] where
  client : PublicKey β .node
  channel : RelayChannel β σ
  deadline : Time

/-- A confirmed relay client. -/
structure ClientState (β σ : Type) [WireBytes β] where
  stream : StreamId
  channel : RelayChannel β σ
  ping : PingState
  oobRate : TokenBucket := {}
  onionRate : TokenBucket := {}
  /-- Requested peer keys indexed by assigned connection ID (16..255). -/
  connections : BoundedMap maxConnectionIds UInt8 (PublicKey β .node) := .empty
  /-- Assigned connection IDs indexed by requested peer key. -/
  ids : BoundedMap maxConnectionIds (PublicKey β .node) UInt8 := .empty

def pendingDeadlines (deadline : μ → Time) : Deadlines μ PendingTimer where
  kinds := [.expire]
  due _ m := some (Interval.at (deadline m))

def clientDeadlines (β σ : Type) [WireBytes β] :
    Deadlines (ClientState β σ) ClientTimer where
  kinds := [.timeout, .ping]
  due
    | .timeout, g =>
      match g.ping with
      | .idle _ _ => none
      | .waiting _ _ deadline => some (Interval.at deadline)
      | .blocked deadline => some (Interval.at deadline)
    | .ping, g =>
      match g.ping with
      | .idle interval _ => some interval
      | .waiting .. | .blocked _ => none

/-- State of the `RelayServer` layer. -/
structure State (β σ : Type) [WireBytes β] where
  cfg : Config
  nodeHandle : BoxHandle .node
  handshaking : BoundedTimerQueue maxPendingLimit StreamId (Handshaking β)
    (pendingDeadlines (·.deadline)) := .empty
  unconfirmed : BoundedTimerQueue maxPendingLimit StreamId (Unconfirmed β σ)
    (pendingDeadlines (·.deadline)) := .empty
  clients :
    BoundedTimerQueue maxClientsLimit (PublicKey β .node) (ClientState β σ) (clientDeadlines β σ) := .empty
  streams : BoundedMap maxClientsLimit StreamId (PublicKey β .node) := .empty
  /-- Combined transmitted and received packet counts by `countType`. -/
  counts : PacketCounts := {}

/-- Create an empty `RelayServer` state. -/
@[nospecialize] def init {β σ : Type} [WireBytes β] (cfg : Config) (nodeHandle : BoxHandle .node)
    (_nodePub : PublicKey β .node) : State β σ :=
  { cfg, nodeHandle }

/-- Number of currently confirmed clients. -/
def clientCount {β σ : Type} [WireBytes β] (s : State β σ) : Nat :=
  s.clients.size

/-- Check that every timer queue's schedule and the stream index match (for tests). -/
def indexesValid {β σ : Type} [WireBytes β] (s : State β σ) : Bool :=
  s.handshaking.queue.indexValid
    && s.unconfirmed.queue.indexValid
    && s.clients.queue.indexValid
    && s.clients.size == s.streams.size

private abbrev M (β σ : Type) [WireBytes β] (ε : Type) :=
  Handler β σ (Io.interface β) ε (State β σ)

/-- Build the `idle` ping state anchored at `base`, with `earliest > base`. -/
private def idlePing (cfg : Config) (base : Time) : PingState :=
  let period := cfg.pingInterval.positive
  let slack := Duration.min pingSlack (period / 2)
  .idle (Interval.periodic base period slack) (base + period + cfg.pingTimeout.positive)

private def pendingLimit [WireBytes β] (s : State β σ) : Nat :=
  min s.cfg.maxPending maxPendingLimit

private def clientLimit [WireBytes β] (s : State β σ) : Nat :=
  min s.cfg.maxClients maxClientsLimit

/-- Insert `key` into a pending timer queue with runtime cap `limit`, evicting the
oldest existing entry before inserting when full. Never evicts `key` itself. -/
private def insertPending {cap : Nat} {μ κ : Type} {d : Deadlines μ κ}
    (f : BoundedTimerQueue cap StreamId μ d) (limit : Nat) (key : StreamId) (value : μ) :
    Option (BoundedTimerQueue cap StreamId μ d) × Option StreamId :=
  -- The oldest entry expires first. All of them get the same time to finish.
  let oldest? := (f.toArray.find? fun (_, m) => d.latest m == f.latest).map (·.1)
  let evicted? := if !f.contains key && f.size ≥ limit then oldest? else none
  match (evicted?.elim f f.erase).insert key value with
  | (next, none) => if limit == 0 then (none, none) else (some next, evicted?)
  | (_, some _) => (none, none)

/-- Return the lowest unused connection ID in `16..255` for `clientState`, if any. -/
private def freeId [WireBytes β] (clientState : ClientState β σ) : Option UInt8 :=
  (List.range maxConnectionIds).findSome? fun n =>
    let id := firstConnectionId + n.toUInt8
    if clientState.connections.contains id then none else some id

section Handlers

variable {β σ : Type} [WireBytes β] [Primitives β σ] {ε : Type}

@[inline] private def closeStream (stream : StreamId) : M β σ ε Unit :=
  Handler.ask (Io.Op.close (β := β) stream)

private def modifyClient (client : PublicKey β .node)
    (f : ClientState β σ → ClientState β σ) : M β σ ε Unit :=
  modify fun s => { s with clients := s.clients.modify client f }

/-- Erase a stream before the end of the handshake. -/
private def erasePending (stream : StreamId) : M β σ ε Unit :=
  modify fun s => { s with
    handshaking := s.handshaking.erase stream
    unconfirmed := s.unconfirmed.erase stream }

/-- Write a packet to a confirmed client. Returns `false` if the client is
absent or the channel refuses the packet. -/
private def writePacket (client : PublicKey β .node) (packet : RelayPacket β .node)
    (important : Bool := false) : M β σ ε Bool := do
  let s ← get
  let some clientState := s.clients.get? client | return false
  let (channel, bytes?) := clientState.channel.write packet important
  let some bytes := bytes? | return false
  set { s with counts := s.counts.record packet.countType packet.plainSize }
  modifyClient client ({ · with channel })
  Handler.ask (Io.Op.write clientState.stream bytes)
  return true

/-- Disconnect `initial` and notify its joined peers. Any peer that cannot
accept its `.disconnected` notice is also closed and drained in the same
bounded worklist, so route state never drifts. -/
private def dropClient (initial : PublicKey β .node) (closeInitial : Bool := true) :
    M β σ ε Unit := do
  let s ← get
  if !s.clients.contains initial then return
  let queued : Std.TreeSet (PublicKey β .node) := ({} : Std.TreeSet _).insert initial
  go s.clients.size 0 #[(initial, closeInitial)] queued
where
  go : Nat → Nat → Array (PublicKey β .node × Bool) → Std.TreeSet (PublicKey β .node) →
      M β σ ε Unit
    | 0, _, _, _ => pure ()
    | fuel + 1, idx, queue, queued => do
      let some (client, shouldClose) := queue[idx]? | return
      let s ← get
      let some clientState := s.clients.get? client | return ← go fuel (idx + 1) queue queued
      set { s with
        clients := s.clients.erase client
        streams := s.streams.erase clientState.stream }
      let mut queue := queue
      let mut queued := queued
      for (_, peer) in clientState.connections.toArray do
        if !queued.contains peer then
          if let some peerId := ((← get).clients.get? peer).bind (·.ids.get? client) then
            let sent ← writePacket peer (.disconnected peerId) true
            if !sent then
              queued := queued.insert peer
              queue := queue.push (peer, true)
      if shouldClose then
        closeStream clientState.stream
      go fuel (idx + 1) queue queued

/-- Write a control packet, closing the client if its channel refuses it. -/
private def writeImportant (client : PublicKey β .node) (packet : RelayPacket β .node) :
    M β σ ε Bool := do
  let sent ← writePacket client packet true
  if !sent then
    dropClient client
  return sent

/-- Remove a connection from `client` and notify the peer if both sides were linked.
Unknown and reserved connection IDs are ignored (`doc/differences.md`). -/
private def removeConnection (client : PublicKey β .node) (id : UInt8) : M β σ ε Unit := do
  if id < firstConnectionId then return
  let s ← get
  let some clientState := s.clients.get? client | return
  let some peer := clientState.connections.get? id | return
  let peerId? := (s.clients.get? peer).bind (·.ids.get? client)
  modifyClient client fun g =>
    { g with connections := g.connections.erase id, ids := g.ids.erase peer }
  if let some peerId := peerId? then
    let _ ← writeImportant peer (.disconnected peerId)

private def handleConnectionRequest (client peer : PublicKey β .node) : M β σ ε Unit := do
  let some clientState := (← get).clients.get? client | return
  if let some id := clientState.ids.get? peer then
    let _ ← writeImportant client (.connectionResponse id peer)
    return
  let assigned : Option (UInt8 × _ × _) := do
    guard (client != peer)
    let id ← freeId clientState
    let (connections, none) := clientState.connections.insert id peer | none
    let (ids, none) := clientState.ids.insert peer id | none
    some (id, connections, ids)
  let some (id, connections, ids) := assigned
    | do let _ ← writeImportant client (.connectionResponse 0 peer); return
  if !(← writeImportant client (.connectionResponse id peer)) then return
  let peerId? := ((← get).clients.get? peer).bind (·.ids.get? client)
  -- Notify `client` before storing the route so a failed send drops `client`
  -- without sending a spurious `.disconnected` to `peer`.
  if peerId?.isSome then
    if !(← writeImportant client (.connected id)) then return
  modifyClient client ({ · with connections, ids })
  if let some peerId := peerId? then
    let _ ← writeImportant peer (.connected peerId)

private def takeRate (client : PublicKey β .node)
    (getBucket : ClientState β σ → TokenBucket) (setBucket : ClientState β σ → TokenBucket → ClientState β σ) :
    M β σ ε Bool := do
  let now ← Handler.now
  let s ← get
  let some clientState := s.clients.get? client | return false
  let some next := (getBucket clientState).take requestBurst requestRefill now | return false
  modifyClient client (setBucket · next)
  return true

/-- Handle one decrypted packet from a confirmed client. Returns `false` on a
fatal protocol violation. -/
private def handlePacket (client : PublicKey β .node) :
    RelayPacket β .node → M β σ (Event β) Bool
  | .connectionRequest peer => do
    handleConnectionRequest client peer
    return true
  | .connected _ => return true
  | .disconnected id => do
    removeConnection client id
    return true
  | .ping id => do
    if id == 0 then return false
    let _ ← writeImportant client (.pong id)
    return true
  | .pong id => do
    if id == 0 then return false
    let cfg := (← get).cfg
    modifyClient client fun g =>
      match g.ping with
      | .waiting expected sentAt _ =>
        if expected == id then { g with ping := idlePing cfg sentAt } else g
      | _ => g
    return true
  | .oobSend to data => do
    let len := WireBytes.size data
    if len == 0 || len > maxOobData then return false
    if ← takeRate client (·.oobRate) (fun g b => { g with oobRate := b }) then
      let _ ← writePacket to (.oobReceive client data) false
    return true
  | .onionRequest nonce hop => do
    if WireBytes.size hop < minOnionHopSize then return false
    let some clientState := (← get).clients.get? client | return true
    if ← takeRate client (·.onionRate) (fun g b => { g with onionRate := b }) then
      Handler.tell (.onionRequest clientState.stream nonce hop)
    return true
  | .data id data => do
    if WireBytes.isEmpty data then return false
    let s ← get
    let some peer := (s.clients.get? client).bind (·.connections.get? id) | return false
    let some peerId := (s.clients.get? peer).bind (·.ids.get? client) | return true
    let _ ← writePacket peer (.data peerId data) false
    return true
  | .connectionResponse .. | .oobReceive .. | .onionResponse _ => return false

private def handlePackets (client : PublicKey β .node) (packets : Array (RelayPacket β .node))
    (broken : Bool) : M β σ (Event β) Unit := do
  for packet in packets do
    if !(← get).clients.contains client then return
    modify fun s => { s with counts := s.counts.record packet.countType packet.plainSize }
    if !(← handlePacket client packet) then
      dropClient client
      return
  if broken then
    dropClient client

/-- Register a newly accepted incoming stream. -/
private def accept (stream : StreamId) : M β σ ε Unit := do
  let s ← get
  if s.handshaking.contains stream || s.unconfirmed.contains stream || s.streams.contains stream then
    return
  let entry : Handshaking β :=
    { buffer := WireBytes.empty, deadline := (← Handler.now) + s.cfg.handshakeTimeout }
  let (some handshaking, evicted?) := insertPending s.handshaking (pendingLimit s) stream entry
    | do closeStream stream; return
  set { s with handshaking }
  if let some oldest := evicted? then
    closeStream oldest

/-- Verify a client handshake and construct the channel and handshake response bytes.
A node may connect to this relay using the same node ID. -/
private def handshakeResponse (handshake : RelayHandshake β .node) (blocked : Bool) :
    M β σ ε (Option (RelayChannel β σ × β)) := do
  let handle := (← get).nodeHandle
  let some hello ← Handler.keyOpen handle handshake.client handshake.nonce handshake.payload
    | return none
  let ephemeral ← Handler.randSecret .relaySession
  let baseSeed ← Handler.randNonceSeed
  let some ephemeralShared := ephemeral.shared hello.key | return none
  let replyHello : RelayHandshakeContents β := ⟨ephemeral.publicKey, baseSeed.base⟩
  let some (nonce, sealed) ← Handler.keySeal handle handshake.client replyHello
    | return none
  let reply : RelayHandshakeResponse β := ⟨nonce, sealed⟩
  let channel := RelayChannel.start ephemeralShared baseSeed hello.nonce blocked
  return some (channel, Wire.encode reply)

/-- Promote an unconfirmed stream after its first valid packet. Drops any older
confirmed connection using the same node ID. -/
private def confirm (stream : StreamId) (client : PublicKey β .node)
    (channel : RelayChannel β σ) : M β σ ε Bool := do
  dropClient client
  let s ← get
  if s.clients.size ≥ clientLimit s then return false
  let now ← Handler.now
  let clientState : ClientState β σ :=
    { stream, channel, ping := idlePing s.cfg now }
  let (clients', none) := s.clients.insert client clientState | return false
  let (streams', none) := s.streams.insert stream client | return false
  set { s with clients := clients', streams := streams' }
  return true

/-- Feed incoming bytes to an unconfirmed stream. The first valid packet
confirms the client. -/
private def receiveUnconfirmed (stream : StreamId) (u : Unconfirmed β σ) (bytes : β) :
    M β σ (Event β) Unit := do
  let received : RelayReceived β σ .node := u.channel.read bytes
  if received.packets.isEmpty && !received.broken then
    modify fun s => { s with
      unconfirmed := s.unconfirmed.modify stream ({ · with channel := received.channel }) }
    return
  erasePending stream
  if received.packets.isEmpty || !(← confirm stream u.client received.channel) then
    closeStream stream
    return
  handlePackets u.client received.packets received.broken

/-- Feed incoming bytes from an accepted stream. -/
private def receive (stream : StreamId) (bytes : β) : M β σ (Event β) Unit := do
  if WireBytes.isEmpty bytes then return
  let s ← get
  if let some client := s.streams.get? stream then
    let some clientState := s.clients.get? client | return
    let received : RelayReceived β σ .node := clientState.channel.read bytes
    modifyClient client ({ · with channel := received.channel })
    handlePackets client received.packets received.broken
    return
  if let some u := s.unconfirmed.get? stream then
    receiveUnconfirmed stream u bytes
    return
  let some g := s.handshaking.get? stream | return
  let buffer := g.buffer ++ bytes
  if WireBytes.size buffer < relayHandshakeSize then
    set { s with handshaking := s.handshaking.modify stream fun cur => { cur with buffer } }
    return
  erasePending stream
  let head := WireBytes.slice buffer 0 relayHandshakeSize
  let some (handshake : RelayHandshake β .node) := Wire.decode head
    | do closeStream stream; return
  let some (channel, answer) ← handshakeResponse handshake g.blocked
    | do closeStream stream; return
  -- Count the handshake response frame against the blocked stream's important-write cap.
  if !channel.canWriteImportant then
    closeStream stream
    return
  let channel := if g.blocked then { channel with waiting := channel.waiting + 1 } else channel
  let s ← get
  let entry : Unconfirmed β σ :=
    { client := handshake.client, channel, deadline := (← Handler.now) + s.cfg.handshakeTimeout }
  let (some unconfirmed, evicted?) := insertPending s.unconfirmed (pendingLimit s) stream entry
    | do closeStream stream; return
  set { s with unconfirmed }
  if let some oldest := evicted? then
    closeStream oldest
  Handler.ask (Io.Op.write stream answer)
  let rest := WireBytes.slice buffer relayHandshakeSize (WireBytes.size buffer)
  if !WireBytes.isEmpty rest then
    receiveUnconfirmed stream entry rest

/-- Remove a stream that I/O reported closed. -/
private def closed (stream : StreamId) : M β σ ε Unit := do
  erasePending stream
  if let some client := (← get).streams.get? stream then
    dropClient client (closeInitial := false)

/-- Send a keepalive ping to `client`. If the stream is blocked and full, hold
the ping until room returns or `timeoutAt` expires, with no immediate retry. -/
private def sendPing (client : PublicKey β .node) (timeoutAt : Time) : M β σ ε Unit := do
  let now ← Handler.now
  let raw ← Handler.randU64
  let id := if raw == 0 then 1 else raw
  if ← writePacket client (.ping id) true then
    let deadline := now + (← get).cfg.pingTimeout.positive
    modifyClient client ({ · with ping := .waiting id now deadline })
  else if timeoutAt ≤ now then
    dropClient client
  else
    modifyClient client ({ · with ping := .blocked timeoutAt })

/-- Update write backpressure for an accepted stream in any stage. -/
private def setBlocked (stream : StreamId) (blocked : Bool) : M β σ ε Unit := do
  let s ← get
  if let some client := s.streams.get? stream then
    let some clientState := s.clients.get? client | return
    modifyClient client fun g => { g with channel := g.channel.setBlocked blocked }
    if !blocked then
      if let .blocked timeoutAt := clientState.ping then
        let now ← Handler.now
        if timeoutAt ≤ now then
          dropClient client
        else
          sendPing client timeoutAt
  else
    set { s with
      unconfirmed := s.unconfirmed.modify stream fun u =>
        { u with channel := u.channel.setBlocked blocked }
      handshaking := s.handshaking.modify stream ({ · with blocked }) }

/-- Forward an onion response to the confirmed client on `stream`. -/
private def deliverOnion (stream : StreamId) (data : β) : M β σ Empty Bool := do
  if !stream.accepted then return false
  let some client := (← get).streams.get? stream | return false
  writePacket client (.onionResponse data) false

/-- Close every open accepted stream and clear all connection tables. -/
@[nospecialize] private def stopAll : M β σ Empty Unit := do
  let s ← get
  for stream in s.handshaking.keys ++ s.unconfirmed.keys ++ s.streams.toArray.map (·.1) do
    closeStream stream
  modify ({ · with
    handshaking := .empty, unconfirmed := .empty, clients := .empty, streams := .empty })

@[nospecialize] private def handleCall : {α : Type} → Op β α → M β σ Empty α
  | _, .deliverOnion stream data => deliverOnion stream data

@[nospecialize] private def handleEvent : Io.Event β → M β σ (Event β) Unit
  | .accepted stream => if stream.accepted then accept stream else pure ()
  | .streamData stream data => if stream.accepted then receive stream data else pure ()
  | .streamClosed stream => if stream.accepted then closed stream else pure ()
  | .streamWritable stream writable => if stream.accepted then setBlocked stream (!writable) else pure ()
  | .datagram .. | .bootstrap _ | .addRelay _ => pure ()

/-- Close a stream after the handshake timeout. -/
private def expirePending (stream : StreamId) (_ : PendingTimer) : M β σ ε Unit := do
  erasePending stream
  closeStream stream

private def handshakingTimed :
    Timed β σ (Io.interface β) (Event β) (State β σ) StreamId (Handshaking β) PendingTimer where
  deadlines := pendingDeadlines (·.deadline)
  fire := expirePending

private def unconfirmedTimed :
    Timed β σ (Io.interface β) (Event β) (State β σ) StreamId (Unconfirmed β σ) PendingTimer where
  deadlines := pendingDeadlines (·.deadline)
  fire := expirePending

/-- Timed handler for confirmed client ping timeouts and keepalive pings. -/
private def clientTimed :
    Timed β σ (Io.interface β) (Event β) (State β σ) (PublicKey β .node) (ClientState β σ) ClientTimer where
  deadlines := clientDeadlines β σ
  fire client
    | .timeout => dropClient client
    | .ping => do
      let some clientState := (← get).clients.get? client | return
      if let .idle _ timeoutAt := clientState.ping then
        sendPing client timeoutAt

@[nospecialize] private def handleTimer : M β σ (Event β) Unit := do
  handshakingTimed.handleTimer (·.handshaking.queue)
  unconfirmedTimed.handleTimer (·.unconfirmed.queue)
  clientTimed.handleTimer (·.clients.queue)

end Handlers

private def latestOf [WireBytes β] (s : State β σ) : Option Time :=
  Time.earliest s.handshaking.latest (Time.earliest s.unconfirmed.latest s.clients.latest)

private def earliestOf [WireBytes β] (s : State β σ) : Option Time :=
  Time.earliest s.handshaking.earliest (Time.earliest s.unconfirmed.earliest s.clients.earliest)

@[nospecialize] private def sizesOf [WireBytes β] (s : State β σ) : List Size :=
  let pending := pendingLimit s
  let clients := clientLimit s
  let handshakeBytes := s.handshaking.foldl (init := 0) fun n _ g => n + WireBytes.size g.buffer
  let unconfirmedBytes :=
    s.unconfirmed.foldl (init := 0) fun n _ u => n + WireBytes.size u.channel.buffer
  let (clientBytes, connectionCount) := s.clients.foldl (init := (0, 0)) fun (b, r) _ g =>
    (b + WireBytes.size g.channel.buffer, r + g.connections.size)
  let totalBytes := handshakeBytes + unconfirmedBytes + clientBytes
  let maxHandshakeBuf := relayHandshakeSize - 1
  let maxChannelBuf := 2 + maxRelayPacket - 1
  let maxTotalBytes := pending * maxHandshakeBuf + (pending + clients) * maxChannelBuf
  [ { name := "handshaking", count := s.handshaking.size, limit := some pending
      bytes := some handshakeBytes }
  , { name := "unconfirmed", count := s.unconfirmed.size, limit := some pending
      bytes := some unconfirmedBytes }
  , { name := "clients", count := s.clients.size, limit := some clients
      bytes := some clientBytes }
  , { name := "connections", count := connectionCount, limit := some (clients * maxConnectionIds) }
  , { name := "bufferBytes", count := totalBytes, limit := some maxTotalBytes
      bytes := some totalBytes } ]

def wantsEvent [WireBytes β] : Io.Event β → Bool
  | .accepted _ => true
  | .streamData s _ | .streamClosed s | .streamWritable s _ => s.accepted
  | .datagram .. | .bootstrap .. | .addRelay .. => false

/-- The `RelayServer` layer sitting on `Io`. -/
@[inline] def layer (β σ : Type) [WireBytes β] [Primitives β σ] :
    Layer β σ (interface β) (Io.interface β) (State β σ) Unit where
  call := handleCall
  filter := wantsEvent
  handleEvent := handleEvent
  handleTimer := handleTimer
  stop := stopAll
  latest := latestOf
  earliest := earliestOf
  save := fun _ _ => ()
  sizes := sizesOf
  counts := fun s => s.counts
  status := fun s _ =>
    s!"relay-server: {s.clients.size} clients, {s.handshaking.size} handshaking, {s.unconfirmed.size} unconfirmed"

end Tox.RelayServer
