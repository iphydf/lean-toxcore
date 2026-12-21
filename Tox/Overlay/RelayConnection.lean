import Tox.Crypto.KeyRing
import Tox.Framework.Program
import Tox.Wire.Common
import Tox.Wire.Relay

/-!
Client connection to a single TCP relay, generic over the local `BoxRole`.

Node endpoints use `.node` (`.dht` keys) and group endpoints use `.member` (`.member`
keys) with no role casts. Self-relaying (`relay.key == pub`) is allowed so a
node can connect to a relay it hosts itself.
-/

namespace Tox.Overlay

open Crypto Framework Wire

namespace RelayConnection

/-- State of one peer route requested on a relay. -/
structure PeerConnection where
  /-- Connection ID assigned by the relay (or none while waiting for a response). -/
  id : Option UInt8 := none
  /-- True once both sides have requested a route to each other. -/
  online : Bool := false
  deriving DecidableEq, Repr

/-- Maximum early-firing slack for periodic relay keepalive pings. -/
def relayPingSlack : Duration := .seconds 3

/-- A relay that may be dead has at least this much time to answer. TCP sends a lost packet again
within this time. -/
def leastVerifyTime : Duration := .seconds 1

/-- Keepalive ping state for a ready relay connection. -/
inductive PingState where
  | idle (nextPing : Interval)
  | awaiting (id : UInt64) (deadline : Time) (nextPing : Time)
  deriving DecidableEq, Repr

/-- Lifecycle stage of a relay connection. -/
inductive Stage (β σ : Type) [WireBytes β] where
  | handshaking (secret : SecretKey σ .relaySession) (seed : NonceSeed β) (sentNonce : Nonce β)
      (buffer : β) (blocked : Bool) (deadline : Time)
  | ready (channel : RelayChannel β σ) (ping : PingState)
  | closed

/-- Output effect emitted by a single relay connection step. -/
inductive Effect (β : Type) [WireBytes β] (r : BoxRole) where
  | write (bytes : β)
  | registered (peer : PublicKey β r.toKeyRole)
  | refused (peer : PublicKey β r.toKeyRole)
  | online (peer : PublicKey β r.toKeyRole) (up : Bool)
  | data (peer : PublicKey β r.toKeyRole) (data : β)
  | oob (sender : PublicKey β r.toKeyRole) (data : β)
  | onion (data : β)
  | counted (type : UInt8) (bytes : Nat)

/-- Result of sending a routed or out-of-band packet over a relay connection. -/
inductive Sent where
  | sent
  | full
  | notConnected
  | tooLarge
  deriving DecidableEq, Repr

end RelayConnection

/-- Client-side state for one TCP relay connection. -/
structure RelayConnection (β σ : Type) [WireBytes β] (r : BoxRole) where
  relay : NodeInfo β
  handle : BoxHandle r
  stage : RelayConnection.Stage β σ
  peerConnections : BoundedMap maxConnectionIds (PublicKey β r.toKeyRole) RelayConnection.PeerConnection := .empty
  byId : BoundedMap maxConnectionIds UInt8 (PublicKey β r.toKeyRole) := .empty
  /-- Time of the last packet from the relay. -/
  heardAt : Option Time := none

namespace RelayConnection

/-- Transient state for one `RelayConnection` operation. -/
structure RunState (β σ : Type) [WireBytes β] (r : BoxRole) where
  connection : RelayConnection β σ r
  effects : Array (Effect β r) := #[]

abbrev M (β σ : Type) [WireBytes β] (r : BoxRole) :=
  Handler β σ Interface.empty Empty (RunState β σ r)

section Pure

variable {β σ : Type} [WireBytes β] {r : BoxRole}

def isReady (l : RelayConnection β σ r) : Bool :=
  l.stage matches .ready ..

def isClosed (l : RelayConnection β σ r) : Bool :=
  l.stage matches .closed

/-- Buffered incoming stream bytes waiting for a complete handshake or frame. -/
def bufferBytes (l : RelayConnection β σ r) : Nat :=
  match l.stage with
  | .handshaking _ _ _ buf _ _ => WireBytes.size buf
  | .ready ch _ => WireBytes.size ch.buffer
  | .closed => 0

/-- True when `peer` has an assigned connection ID and is not yet online. -/
def isRegistered (l : RelayConnection β σ r) (peer : PublicKey β r.toKeyRole) : Bool :=
  (l.peerConnections.get? peer).any fun rt => rt.id.isSome && !rt.online

/-- True when `peer` has an online peer connection on this relay. -/
def isOnline (l : RelayConnection β σ r) (peer : PublicKey β r.toKeyRole) : Bool :=
  (l.peerConnections.get? peer).any (·.online)

/-- True when `peer` has an assigned connection ID (online or registered). -/
def hasConnectionId (l : RelayConnection β σ r) (peer : PublicKey β r.toKeyRole) : Bool :=
  (l.peerConnections.get? peer).any (·.id.isSome)

/-- All peers currently online on a route through this relay. -/
def onlinePeers (l : RelayConnection β σ r) : Array (PublicKey β r.toKeyRole) :=
  l.peerConnections.foldl (fun acc peer rt => if rt.online then acc.push peer else acc) #[]

/-- Update stream backpressure, returning true on a blocked-to-writable transition. -/
def setBlocked (l : RelayConnection β σ r) (blocked : Bool) : RelayConnection β σ r × Bool :=
  match l.stage with
  | .handshaking secret seed sentNonce buf wasBlocked deadline =>
    ({ l with stage := .handshaking secret seed sentNonce buf blocked deadline }, wasBlocked && !blocked)
  | .ready ch ping =>
    let wasBlocked := ch.blocked
    ({ l with stage := .ready (ch.setBlocked blocked) ping }, wasBlocked && !blocked)
  | .closed => (l, false)

/-- Next handshake, ping, or pong firing window (or none when closed). -/
def interval (l : RelayConnection β σ r) : Option Interval :=
  match l.stage with
  | .closed => none
  | .handshaking _ _ _ _ _ deadline => some (Interval.at deadline)
  | .ready _ (.idle nextPing) => some nextPing
  | .ready _ (.awaiting _ deadline _) => some (Interval.at deadline)

/-- Queue a pending connection while handshaking, returning false when the connection table is
full. -/
def queuePendingConnection (l : RelayConnection β σ r) (peer : PublicKey β r.toKeyRole) :
    RelayConnection β σ r × Bool :=
  if l.peerConnections.contains peer then (l, true)
  else
    match l.peerConnections.insert peer {} with
    | (peerConnections, none) => ({ l with peerConnections }, true)
    | (_, some _) => (l, false)

end Pure

section Ops

variable {β σ : Type} [WireBytes β] [Primitives β σ] {r : BoxRole}

private def emit (e : Effect β r) : M β σ r Unit :=
  modify fun rs => { rs with effects := rs.effects.push e }

private def closeConnection : M β σ r Unit :=
  modify fun rs => { rs with connection := { rs.connection with stage := .closed } }

/-- Build and seal the initial handshake before the caller opens a TCP stream.
Returns `none` if key agreement with `relay.key` fails. -/
def start (handle : BoxHandle r) (pub : PublicKey β r.toKeyRole) (relay : NodeInfo β) :
    Handler β σ Interface.empty Empty Unit (Option (RelayConnection β σ r × β)) := do
  let secret ← Handler.randSecret .relaySession
  let seed ← Handler.randNonceSeed
  let hello : RelayHandshakeContents β := ⟨secret.publicKey, seed.base⟩
  let some (nonce, payload) ← Handler.keySeal handle relay.key hello | return none
  let now ← Handler.now
  let handshake : RelayHandshake β r.toKeyRole := ⟨pub, nonce, payload⟩
  let connection : RelayConnection β σ r :=
    { relay, handle
      stage := .handshaking secret seed nonce WireBytes.empty false (now + relayConnectTimeout) }
  return some (connection, Wire.encode handshake)

private def writeData (packet : RelayPacket β r.toKeyRole) : M β σ r Sent := do
  let rs ← get
  let .ready ch ping := rs.connection.stage | return .notConnected
  if !ch.canWriteData then return .full
  let (ch', frame?) := ch.write packet false
  set { rs with connection := { rs.connection with stage := .ready ch' ping } }
  match frame? with
  | none => return .tooLarge
  | some frame =>
    emit (.write frame)
    emit (.counted packet.countType (WireBytes.size frame))
    return .sent

/-- Write a control packet, closing the connection if the blocked queue is exhausted. -/
private def writeImportant (packet : RelayPacket β r.toKeyRole) : M β σ r Bool := do
  let rs ← get
  let .ready ch ping := rs.connection.stage | return false
  let (ch', frame?) := ch.write packet true
  match frame? with
  | none =>
    closeConnection
    return false
  | some frame =>
    set { rs with connection := { rs.connection with stage := .ready ch' ping } }
    emit (.write frame)
    emit (.counted packet.countType (WireBytes.size frame))
    return true

private def sendPing (now : Time) (timeout : Duration := relayPingTimeout) : M β σ r Unit := do
  let rs ← get
  let .ready ch _ := rs.connection.stage | return
  let raw ← Handler.randU64
  let id := if raw == 0 then 1 else raw
  let ping := PingState.awaiting id (now + timeout) (now + relayPingInterval)
  set { rs with connection := { rs.connection with stage := .ready ch ping } }
  discard <| writeImportant (.ping id)

/-- Check if the relay still works after a peer hasn't answered for the given time. We close the
connection if the relay doesn't answer either. Does nothing if we heard from it in this time. -/
def verify (patience : Duration) : M β σ r Unit := do
  let now ← Handler.now
  let rs ← get
  let .ready ch ping := rs.connection.stage | return
  if rs.connection.heardAt.any (now < · + patience) then return
  let wait := max leastVerifyTime patience
  match ping with
  | .idle _ => sendPing now wait
  | .awaiting id deadline nextPing =>
    let ping := .awaiting id (Time.min deadline (now + wait)) nextPing
    set { rs with connection := { rs.connection with stage := .ready ch ping } }

/-- Request a peer connection to `peer`. Returns false when the peer connection
table is full or the relay connection is closed. -/
def connectPeer (peer : PublicKey β r.toKeyRole) : M β σ r Bool := do
  let rs ← get
  if rs.connection.isClosed then return false
  if rs.connection.peerConnections.contains peer then return true
  let (peerConnections, none) := rs.connection.peerConnections.insert peer {} | return false
  set { rs with connection := { rs.connection with peerConnections } }
  if rs.connection.isReady then
    writeImportant (.connectionRequest peer)
  else
    return true

/-- Drop the route to `peer`, notifying the relay if a connection ID was assigned. -/
def disconnectPeer (peer : PublicKey β r.toKeyRole) : M β σ r Unit := do
  let rs ← get
  let some rt := rs.connection.peerConnections.get? peer | return
  let peerConnections := rs.connection.peerConnections.erase peer
  match rt.id with
  | some id =>
    set { rs with connection := { rs.connection with peerConnections, byId := rs.connection.byId.erase id } }
    discard <| writeImportant (.disconnected id)
  | none =>
    set { rs with connection := { rs.connection with peerConnections } }

/-- Send data to `peer` over an active online route. -/
def send (peer : PublicKey β r.toKeyRole) (data : β) : M β σ r Sent := do
  if WireBytes.isEmpty data then return .notConnected
  let some ⟨some id, true⟩ := (← get).connection.peerConnections.get? peer | return .notConnected
  writeData (.data id data)

/-- Send out-of-band data to a relay client without an online route. -/
def sendOob (peer : PublicKey β r.toKeyRole) (data : β) : M β σ r Sent := do
  if WireBytes.isEmpty data then return .notConnected
  if WireBytes.size data > maxOobData then return .tooLarge
  writeData (.oobSend peer data)

/-- Send an onion request using this relay as the first hop. -/
def sendOnion (nonce : Nonce β) (hop : β) : M β σ r Bool := do
  if WireBytes.isEmpty hop then return false
  return (← writeData (.onionRequest nonce hop)) == .sent

private def setOnline (id : UInt8) (up : Bool) : M β σ r Unit := do
  if id < firstConnectionId then
    closeConnection
    return
  let rs ← get
  let some peer := rs.connection.byId.get? id | return
  let some rt := rs.connection.peerConnections.get? peer | return
  if rt.online == up then return
  let (peerConnections, _) := rs.connection.peerConnections.insert peer { rt with online := up }
  set { rs with connection := { rs.connection with peerConnections } }
  emit (.online peer up)

private def handlePacket (now : Time) : RelayPacket β r.toKeyRole → M β σ r Unit
  | .connectionResponse id peer => do
    let rs ← get
    if id == 0 then
      let some rt := rs.connection.peerConnections.get? peer | return
      let peerConnections := rs.connection.peerConnections.erase peer
      let byId := match rt.id with
        | some oldId => rs.connection.byId.erase oldId
        | none => rs.connection.byId
      set { rs with connection := { rs.connection with peerConnections, byId } }
      emit (.refused peer)
      return
    if id < firstConnectionId || rs.connection.byId.contains id then return
    let some rt := rs.connection.peerConnections.get? peer | do
      -- Tell the relay to drop an orphan route from a late response.
      discard <| writeImportant (.disconnected id)
      return
    if rt.id.isSome then return
    let (byId, none) := rs.connection.byId.insert id peer | return
    let (peerConnections, _) := rs.connection.peerConnections.insert peer { rt with id := some id }
    set { rs with connection := { rs.connection with peerConnections, byId } }
    emit (.registered peer)
  | .connected id => setOnline id true
  | .disconnected id => setOnline id false
  | .ping id => do
    if id != 0 then
      discard <| writeImportant (.pong id)
  | .pong id => do
    if id == 0 then
      closeConnection
      return
    let rs ← get
    if let .ready ch (.awaiting expected _ nextPing) := rs.connection.stage then
      if id == expected then
        let next := Interval.periodic now (nextPing.since now) relayPingSlack
        set { rs with connection := { rs.connection with stage := .ready ch (.idle next) } }
  | .oobReceive sender data => do
    if WireBytes.isEmpty data || WireBytes.size data > maxOobData then closeConnection
    else emit (.oob sender data)
  | .onionResponse data => do
    if WireBytes.isEmpty data then closeConnection else emit (.onion data)
  | .data id data => do
    if WireBytes.isEmpty data then
      closeConnection
      return
    -- Ignore data on unassigned or offline connection IDs, matching `doc/differences.md`.
    let rs ← get
    if let some peer := rs.connection.byId.get? id then
      if (rs.connection.peerConnections.get? peer).any (·.online) then
        emit (.data peer data)
  | .connectionRequest _ | .oobSend .. | .onionRequest .. => closeConnection

/-- Enter the ready stage, send queued routing requests, and immediately send a
confirming ping with no zero-time sentinel. -/
private def becomeReady (now : Time) (channel : RelayChannel β σ) : M β σ r Unit := do
  let peers := (← get).connection.peerConnections.toArray.map (·.1)
  modify fun rs =>
    { rs with connection := { rs.connection with
        stage := .ready channel (.idle (Interval.periodic now relayPingInterval relayPingSlack)) } }
  for peer in peers do
    unless ← writeImportant (.connectionRequest peer) do return
  sendPing now

private def readFrames (now : Time) (bytes : β) : M β σ r Unit := do
  if WireBytes.isEmpty bytes then return
  let rs ← get
  let .ready ch ping := rs.connection.stage | return
  let received := ch.read (role := r.toKeyRole) bytes
  let heardAt := if received.packets.isEmpty then rs.connection.heardAt else some now
  set { rs with connection := { rs.connection with stage := .ready received.channel ping, heardAt } }
  for packet in received.packets do
    emit (.counted packet.countType (2 + macSize + packet.plainSize))
    handlePacket now packet
    if (← get).connection.isClosed then return
  if received.broken then closeConnection

/-- Feed incoming TCP stream bytes into the connection. -/
def receive (bytes : β) : M β σ r Unit := do
  let now ← Handler.now
  let rs ← get
  match rs.connection.stage with
  | .closed => return
  | .ready .. => readFrames now bytes
  | .handshaking secret seed sentNonce buf blocked deadline =>
    let buf := buf ++ bytes
    if WireBytes.size buf < relayHandshakeResponseSize then
      set { rs with connection := { rs.connection with stage := .handshaking secret seed sentNonce buf blocked deadline } }
      return
    let head := WireBytes.slice buf 0 relayHandshakeResponseSize
    let tail := WireBytes.slice buf relayHandshakeResponseSize (WireBytes.size buf)
    let some (handshakeResponse : RelayHandshakeResponse β) := Wire.decode head | closeConnection
    if handshakeResponse.nonce == sentNonce then
      closeConnection
      return
    let some hello ← Handler.keyOpen rs.connection.handle rs.connection.relay.key
        handshakeResponse.nonce handshakeResponse.payload
      | closeConnection
    if hello.key == secret.publicKey || hello.nonce == seed.base then
      closeConnection
      return
    let some shared := secret.shared hello.key | closeConnection
    becomeReady now (RelayChannel.start shared seed hello.nonce blocked)
    if !(← get).connection.isClosed then
      readFrames now tail

/-- Advance handshake and keepalive timers. Pending ping timeouts are always
checked before sending a new ping so large clock jumps close stale connections. -/
def tick : M β σ r Unit := do
  let now ← Handler.now
  let l := (← get).connection
  if !l.interval.any (·.eligible now) then return
  match l.stage with
  | .closed => return
  | .handshaking .. => closeConnection
  | .ready ch (.awaiting id _ nextPing) =>
    -- The answer can be stuck behind a lot of data. Any other packet also shows that the relay works.
    match l.heardAt.filter fun t => nextPing < t + relayPingInterval && now < t + relayPingTimeout with
    | some t =>
      let ping := .awaiting id (t + relayPingTimeout) nextPing
      modify fun rs => { rs with connection := { rs.connection with stage := .ready ch ping } }
    | none => closeConnection
  | .ready _ (.idle _) => sendPing now

end Ops

end RelayConnection

end Tox.Overlay
