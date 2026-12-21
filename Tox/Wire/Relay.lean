import Tox.Crypto.Box

/-!
TCP relay wire formats and length-prefixed encrypted stream channel, shared by
`Overlay` (relay client) and `RelayServer`. The client/peer key role is a
parameter so group endpoints use `.member` keys without casting to `.dht`.
-/

namespace Tox.Wire

open Crypto

/-- Handshake payload sent by each side: ephemeral relay key and base nonce. -/
structure RelayHandshakeContents (β : Type) [WireBytes β] where
  key : PublicKey β .relaySession
  nonce : Nonce β
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (RelayHandshakeContents β) .bounded :=
  ⟨(Wire.codec ×ᶜ Wire.codec).map (fun (k, n) => ⟨k, n⟩) (fun h => (h.key, h.nonce))⟩

/-- Client handshake packet (128 bytes on the wire). -/
structure RelayHandshake (β : Type) [WireBytes β] (role : KeyRole) where
  client : PublicKey β role
  nonce : Nonce β
  payload : Sealed β (RelayHandshakeContents β)
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (RelayHandshake β role) .toEnd :=
  ⟨(Wire.codec ×ᶜ Wire.codec ×ᶜ Wire.codec).map
    (fun (c, n, p) => ⟨c, n, p⟩) (fun h => (h.client, h.nonce, h.payload))⟩

/-- Relay handshake response (96 bytes on the wire). -/
structure RelayHandshakeResponse (β : Type) [WireBytes β] where
  nonce : Nonce β
  payload : Sealed β (RelayHandshakeContents β)
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (RelayHandshakeResponse β) .toEnd :=
  ⟨(Wire.codec ×ᶜ Wire.codec).map (fun (n, p) => ⟨n, p⟩) (fun h => (h.nonce, h.payload))⟩

def relayHandshakeSize : Nat := 32 + 24 + 32 + 24 + macSize
def relayHandshakeResponseSize : Nat := 24 + 32 + 24 + macSize

/-- Maximum size of one encrypted relay frame in bytes (peer-enforced). -/
def maxRelayPacket : Nat := 2048

/-- Maximum plaintext size of one relay frame before adding the MAC. -/
def maxRelayPlain : Nat := maxRelayPacket - macSize

/-- Maximum payload size for an out-of-band relay packet (peer-enforced). -/
def maxOobData : Nat := 1024

/-- First connection ID assigned by a relay. Lower bytes are control packet types. -/
def firstConnectionId : UInt8 := 16

/-- Maximum number of concurrent routes per relay connection (16..255). -/
def maxConnectionIds : Nat := 240

/-- Maximum number of important packets queued while a stream is blocked. -/
def maxRelayWaiting : Nat := 1024

/-- Interval between keepalive pings on a relay connection (peer-enforced). -/
def relayPingInterval : Duration := .seconds 30

/-- Time allowed for a pong reply before closing a relay connection. -/
def relayPingTimeout : Duration := .seconds 10

/-- Time allowed for a relay handshake to finish. -/
def relayConnectTimeout : Duration := .seconds 10

/-- Decrypted packet carried inside a TCP relay stream. -/
inductive RelayPacket (β : Type) [WireBytes β] (role : KeyRole) where
  | connectionRequest (peer : PublicKey β role)
  | connectionResponse (id : UInt8) (peer : PublicKey β role)
  | connected (id : UInt8)
  | disconnected (id : UInt8)
  | ping (id : UInt64)
  | pong (id : UInt64)
  | oobSend (to : PublicKey β role) (data : β)
  | oobReceive (sender : PublicKey β role) (data : β)
  /-- Onion request starting at the relay (`hop` is the encoded `Hop`). -/
  | onionRequest (nonce : Nonce β) (hop : β)
  | onionResponse (data : β)
  | data (id : UInt8) (data : β)
  deriving DecidableEq

namespace RelayPacket

variable {β : Type} [WireBytes β] {role : KeyRole}

def type : RelayPacket β role → UInt8
  | connectionRequest _ => 0
  | connectionResponse .. => 1
  | connected _ => 2
  | disconnected _ => 3
  | ping _ => 4
  | pong _ => 5
  | oobSend .. => 6
  | oobReceive .. => 7
  | onionRequest .. => 8
  | onionResponse _ => 9
  | data id _ => id

/-- Bucket key for packet counters (collapses all connection IDs to `firstConnectionId`). -/
def countType (p : RelayPacket β role) : UInt8 :=
  match p with
  | data .. => firstConnectionId
  | other => other.type

/-- Plaintext wire size in bytes, excluding the frame length and MAC. -/
def plainSize : RelayPacket β role → Nat
  | .connectionRequest _ => 1 + 32
  | .connectionResponse .. => 1 + 1 + 32
  | .connected _ | .disconnected _ => 1 + 1
  | .ping _ | .pong _ => 1 + 8
  | .oobSend _ d | .oobReceive _ d => 1 + 32 + WireBytes.size d
  | .onionRequest _ h => 1 + 24 + WireBytes.size h
  | .onionResponse d | .data _ d => 1 + WireBytes.size d

end RelayPacket

instance [WireBytes β] : Wire β (RelayPacket β role) .toEnd :=
  ⟨.tagged .u8 RelayPacket.type fun
    | 0 => (Wire.codec (α := PublicKey β role)).toEnd.case .connectionRequest fun
      | .connectionRequest p => some p | _ => none
    | 1 => (Codec.u8 ×ᶜ Wire.codec (α := PublicKey β role)).toEnd.case
      (fun (i, p) => .connectionResponse i p) fun
      | .connectionResponse i p => some (i, p) | _ => none
    | 2 => Codec.u8.toEnd.case .connected fun | .connected i => some i | _ => none
    | 3 => Codec.u8.toEnd.case .disconnected fun | .disconnected i => some i | _ => none
    | 4 => Codec.u64.toEnd.case .ping fun | .ping i => some i | _ => none
    | 5 => Codec.u64.toEnd.case .pong fun | .pong i => some i | _ => none
    | 6 => (Wire.codec ×ᶜ Codec.rest).case (fun (k, d) => .oobSend k d) fun
      | .oobSend k d => some (k, d) | _ => none
    | 7 => (Wire.codec ×ᶜ Codec.rest).case (fun (k, d) => .oobReceive k d) fun
      | .oobReceive k d => some (k, d) | _ => none
    | 8 => (Wire.codec ×ᶜ Codec.rest).case (fun (n, h) => .onionRequest n h) fun
      | .onionRequest n h => some (n, h) | _ => none
    | 9 => Codec.rest.case .onionResponse fun | .onionResponse d => some d | _ => none
    | id =>
      if id < firstConnectionId then .fail
      else Codec.rest.case (.data id) fun | .data _ d => some d | _ => none⟩

/-- Maximum consecutive zero-length frames skipped before treating the stream as
malicious (L5). Allows c-toxcore keepalive compatibility while bounding empty
frame floods. -/
def maxZeroFrames : Nat := 64

/-- Encrypted, length-prefixed TCP relay stream after the handshake. -/
structure RelayChannel (β σ : Type) [WireBytes β] where
  sender : CounterSender β σ
  receiver : CounterReceiver β σ
  buffer : β := WireBytes.empty
  blocked : Bool := false
  waiting : Nat := 0
  zeroFrames : Nat := 0

/-- Outcome of feeding stream bytes into a `RelayChannel`. -/
structure RelayReceived (β σ : Type) [WireBytes β] (role : KeyRole) where
  channel : RelayChannel β σ
  packets : Array (RelayPacket β role) := #[]
  broken : Bool := false

namespace RelayChannel

variable {β σ : Type} [WireBytes β]

def start [Primitives β σ] (shared : SharedKey σ) (sendSeed : NonceSeed β)
    (recvBase : Nonce β) (blocked : Bool := false) : RelayChannel β σ where
  sender := CounterSender.start shared sendSeed
  receiver := CounterReceiver.start shared recvBase
  blocked := blocked

def canWriteData (c : RelayChannel β σ) : Bool := !c.blocked

def canWriteImportant (c : RelayChannel β σ) : Bool :=
  !c.blocked || c.waiting < maxRelayWaiting

/-- Update stream backpressure. Repeated `setBlocked true` preserves `waiting`. -/
def setBlocked (c : RelayChannel β σ) (blocked : Bool) : RelayChannel β σ :=
  if c.blocked == blocked then c
  else { c with blocked, waiting := 0 }

/-- Encrypt and length-prefix a packet. Checks plaintext size before sealing so
a rejected packet never advances the counter nonce. -/
def write [Primitives β σ] (c : RelayChannel β σ) (packet : RelayPacket β role)
    (important : Bool := false) : RelayChannel β σ × Option β :=
  if c.blocked && (!important || c.waiting ≥ maxRelayWaiting) then (c, none)
  else
    let plain := Wire.encode packet
    if WireBytes.size plain > maxRelayPlain then (c, none)
    else
      let (_, cipher, sender') := c.sender.sealRaw plain
      let len := WireBytes.size cipher
      if len > maxRelayPacket then (c, none)
      else
        let out := (Codec.u16 (β := β)).put len.toUInt16 (WireBytes.emptyWithCapacity (2 + len))
        let waiting := if c.blocked then c.waiting + 1 else 0
        ({ c with sender := sender', waiting }, some (out ++ cipher))

/-- Read and decode complete frames from `bytes`. Zero-length frames are skipped
up to `maxZeroFrames` consecutively for c-toxcore compatibility. -/
def read [Primitives β σ] (c : RelayChannel β σ) (bytes : β) : RelayReceived β σ role :=
  let buf := c.buffer ++ bytes
  let total := WireBytes.size buf
  go total buf total c.receiver 0 c.zeroFrames #[]
where
  finish (buf : β) (total : Nat) (recv : CounterReceiver β σ) (pos : Nat) (zeros : Nat)
      (packets : Array (RelayPacket β role)) (broken : Bool) : RelayReceived β σ role :=
    let rem := if broken then WireBytes.empty else WireBytes.slice buf pos total
    { channel := { c with receiver := recv, buffer := rem, zeroFrames := zeros }, packets, broken }
  go : Nat → β → Nat → CounterReceiver β σ → Nat → Nat → Array (RelayPacket β role) →
      RelayReceived β σ role
    | 0, buf, total, recv, pos, zeros, packets => finish buf total recv pos zeros packets false
    | fuel + 1, buf, total, recv, pos, zeros, packets =>
      match (Codec.u16 (β := β)).get buf pos total with
      | none =>
        -- If at least 2 bytes remain and `u16` still failed (symbolic), mark broken.
        finish buf total recv pos zeros packets (pos + 2 ≤ total)
      | some (length, start) =>
        let len := length.toNat
        if len > maxRelayPacket then finish buf total recv pos zeros packets true
        else if len == 0 then
          if zeros ≥ maxZeroFrames then finish buf total recv pos zeros packets true
          else go fuel buf total recv start (zeros + 1) packets
        else if total < start + len then finish buf total recv pos zeros packets false
        else
          let cipher := WireBytes.slice buf start (start + len)
          match recv.openWire (α := RelayPacket β role) cipher with
          | none => finish buf total recv pos zeros packets true
          | some (packet, recv') =>
            go fuel buf total recv' (start + len) 0 (packets.push packet)

end RelayChannel

end Tox.Wire
