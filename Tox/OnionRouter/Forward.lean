import Tox.Framework.Program
import Tox.Overlay.Interface
import Tox.RelayServer.Interface
import Tox.Wire.Onion

/-!
Stateless three-hop onion forwarding for other nodes.

No per-packet state is kept. Each hop wraps the previous sender in an encrypted
return blob under a local symmetric key. That key rotates lazily on packet
arrival, so older return paths expire without scheduling idle wake-ups.
-/

namespace Tox.OnionRouter

open Crypto Framework Net Wire

/-- Fixed width of an `onionAddr` on the wire (peer-enforced). -/
def onionAddrSize : Nat := 19

/-- Number of hops in a circuit (peer-enforced). -/
def pathLength : Nat := 3

/-- Overhead of a forward onion request after `hops` nodes, excluding the kind
byte (peer-enforced). Matches `ONION_SEND_1`, `ONION_SEND_2`, and `ONION_SEND_3`
for 0, 1, and 2 hops. -/
def sendOverhead (hops : Nat) : Nat :=
  24 + onionSendBase * (pathLength - hops) + returnSize * hops

/-- Plaintext `Hop` overhead for a first-hop request from a TCP relay client
(peer-enforced). Matches `SIZE_IPPORT + ONION_SEND_BASE * 2`. -/
def clientHopOverhead : Nat :=
  onionAddrSize + onionSendBase * 2

/-- Maximum plaintext `Hop` length for a first-hop request from a TCP relay
client (peer-enforced). -/
def maxClientHopSize : Nat :=
  maxOnionPacket + onionAddrSize - (1 + 24 + returnSize)

/-- Rotating symmetric key state for encrypting onion return paths. -/
structure Forward (σ : Type) where
  /-- Symmetric key used to seal and open return blobs. -/
  key : SharedKey σ
  /-- Monotonic time when `key` was drawn. -/
  created : Time
  /-- Lifetime of `key` before lazy rotation on the next packet. -/
  keyLifetime : Duration := .seconds 7200
  /-- Allow TCP relay clients to forward onion hops to local/private unicast addresses. -/
  lan : Bool := false

namespace Forward

/-- True when `len` is a valid wire length for a forward request after `hops`
nodes. -/
def validRequestLen (hops len : Nat) : Bool :=
  1 + sendOverhead hops < len && len ≤ maxOnionPacket

/-- True when `len` is a valid wire length for a reverse response with `hops`
nodes remaining. -/
def validResponseLen (hops len : Nat) : Bool :=
  1 + returnSize * hops < len && len ≤ maxOnionPacket

/-- True when `kind` is a forwarding packet type and `len` passes its
pre-decode size bounds. -/
def validRawSize (type : UInt8) (len : Nat) : Bool :=
  if type == PacketType.onionSend0 then validRequestLen 0 len
  else if type == PacketType.onionSend1 then validRequestLen 1 len
  else if type == PacketType.onionSend2 then validRequestLen 2 len
  else if type == PacketType.onionRecv3 then validResponseLen 3 len
  else if type == PacketType.onionRecv2 then validResponseLen 2 len
  else if type == PacketType.onionRecv1 then validResponseLen 1 len
  else false

private def requestSize (hops cipherSize : Nat) : Nat :=
  1 + 24 + 32 + cipherSize + returnSize * hops

section Ops

variable {β σ : Type} [WireBytes β] {below : Interface} {ε st : Type}

/-- Create a forwarding state with a fresh symmetric key. -/
def init (keyLifetime : Duration := .seconds 7200) (lan : Bool := false) :
    Handler β σ below ε st (Forward σ) := do
  return { key := ← Handler.randShared, created := ← Handler.now, keyLifetime, lan }

private def refresh (f : Forward σ) : Handler β σ below ε st (Forward σ) := do
  let now ← Handler.now
  if f.keyLifetime ≤ now.since f.created then
    return { f with key := ← Handler.randShared, created := now }
  else
    return f

/-- Seal `source` and `returnPath` into the next outer return-path blob. -/
private def extend (f : Forward σ) (source : ReturnTo) (returnPath : Return β hops) :
    Handler β σ below ε st (Option (Return β (hops + 1))) := do
  let (nonce, sealed) ← Handler.sealShared f.key (ReturnHop.mk source returnPath)
  return Fixed.of? (nonce.bytes.data ++ sealed.cipher)

/-- Open the outer hop of a return-path blob. -/
private def follow [Primitives β σ] (f : Forward σ) (returnPath : Return β (hops + 1)) :
    Option (ReturnHop β hops) := do
  let nonce ← Fixed.slice? returnPath.data 0 24
  let cipher := WireBytes.slice returnPath.data 24 (returnSize * (hops + 1))
  f.key.openWire ⟨nonce⟩ cipher

private def sendRaw [HasOp below (Overlay.NetOp β)] (to : SocketAddr) (data : β) :
    Handler β σ below ε st Bool :=
  Handler.ask (Overlay.NetOp.sendDatagram to data)

private def sendPacket [HasOp below (Overlay.NetOp β)] (to : SocketAddr) (packet : OnionPacket β) :
    Handler β σ below ε st Bool :=
  sendRaw to (Wire.encode packet)

private def sendNextHop [HasOp below (Overlay.NetOp β)] (f : Forward σ) (source : ReturnTo)
    (nonce : Nonce β) (hop : Hop β) (returnPath : Return β hops)
    (wrap : OnionRequest β (hops + 1) → OnionPacket β) :
    Handler β σ below ε st Bool := do
  let some inner := (Wire.decode hop.next : Option (Inner β)) | return false
  let nextLen := requestSize (hops + 1) (WireBytes.size inner.payload.cipher)
  if !validRequestLen (hops + 1) nextLen then return false
  let some nextRet ← f.extend source returnPath | return false
  sendPacket hop.to (wrap ⟨nonce, inner.key, inner.payload, nextRet⟩)

private def forwardRequest [HasOp below (Overlay.NetOp β)] (f : Forward σ)
    (nodeHandle : BoxHandle .node) (source : SocketAddr) (p : OnionRequest β hops)
    (wrap : OnionRequest β (hops + 1) → OnionPacket β) :
    Handler β σ below ε st (Forward σ × Bool) := do
  if !validRequestLen hops (requestSize hops (WireBytes.size p.payload.cipher)) then
    return (f, false)
  let f ← f.refresh
  let some hop ← Handler.keyOpen nodeHandle p.key p.nonce p.payload | return (f, false)
  if !hop.to.isRoutable source.ip.isLan then return (f, false)
  let sent ← f.sendNextHop (.addr source) p.nonce hop p.returnPath wrap
  return (f, sent)

/-- Forward an onion request from an accepted TCP relay client as the first hop.
No outer onion box is present because the relay stream is already encrypted.
Returns the updated state and whether the packet was forwarded. -/
def fromClient [HasOp below (Overlay.NetOp β)] (f : Forward σ) (stream : StreamId)
    (nonce : Nonce β) (hopBytes : β) : Handler β σ below ε st (Forward σ × Bool) := do
  if !stream.accepted then return (f, false)
  let len := WireBytes.size hopBytes
  if len ≤ clientHopOverhead || len > maxClientHopSize then return (f, false)
  let some hop := (Wire.decode hopBytes : Option (Hop β)) | return (f, false)
  if !hop.to.isRoutable f.lan then return (f, false)
  let f ← f.refresh
  let sent ← f.sendNextHop (.client stream.number) nonce hop (Fixed.zero (returnSize * 0)) .request1
  return (f, sent)

private def forwardResponse [Primitives β σ] (f : Forward σ) (p : OnionResponse β (hops + 1))
    (deliver : ReturnTo → OnionResponse β hops → Handler β σ below ε st Bool) :
    Handler β σ below ε st (Forward σ × Bool) := do
  let len := 1 + returnSize * (hops + 1) + WireBytes.size p.data
  if !validResponseLen (hops + 1) len then return (f, false)
  if !(WireBytes.byteAt? p.data 0).any PacketType.isOnionResponse then return (f, false)
  let f ← f.refresh
  let some hop := f.follow p.returnPath | return (f, false)
  let sent ← deliver hop.to ⟨hop.rest, p.data⟩
  return (f, sent)

/-- Handle a decoded onion forwarding packet from `source`. Returns the updated
state and whether the packet was forwarded. -/
def handlePacket [Primitives β σ] [HasOp below (Overlay.NetOp β)]
    [HasOp below (RelayServer.Op β)] (f : Forward σ) (nodeHandle : BoxHandle .node)
    (source : SocketAddr) : OnionPacket β → Handler β σ below ε st (Forward σ × Bool)
  | .request0 p => f.forwardRequest nodeHandle source p .request1
  | .request1 p => f.forwardRequest nodeHandle source p .request2
  | .request2 p => do
    if !validRequestLen 2 (requestSize 2 (WireBytes.size p.payload.cipher)) then
      return (f, false)
    let f ← f.refresh
    let some hop ← Handler.keyOpen nodeHandle p.key p.nonce p.payload | return (f, false)
    if !hop.to.isRoutable source.ip.isLan then return (f, false)
    if !(WireBytes.byteAt? hop.next 0).any PacketType.isOnionRequest then return (f, false)
    if WireBytes.size hop.next + returnSize * 3 > maxOnionPacket then return (f, false)
    let some returnPath ← f.extend (.addr source) p.returnPath | return (f, false)
    let sent ← sendRaw hop.to (hop.next ++ returnPath.data)
    return (f, sent)
  | .response3 p => f.forwardResponse p fun
    | .addr to, r => sendPacket to (.response2 r)
    | .client _, _ => pure false
  | .response2 p => f.forwardResponse p fun
    | .addr to, r => sendPacket to (.response1 r)
    | .client _, _ => pure false
  | .response1 p => f.forwardResponse p fun
    | .addr to, r => sendRaw to r.data
    | .client n, r =>
      Handler.ask (RelayServer.Op.deliverOnion (ReturnTo.streamId n) r.data)

end Ops

end Forward

end Tox.OnionRouter
