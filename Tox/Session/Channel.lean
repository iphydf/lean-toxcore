import Tox.Crypto.Box
import Tox.Crypto.Noise
import Tox.Session.Wire

/-!
Encrypted packet channel at the bottom of the session stack.

`Channel` seals and opens `0x1b` data packets with an outgoing counter nonce and
a windowed incoming nonce. Every frame carries the `(received, number)` header
supplied and consumed by `Delivery`, plus leading zero padding to an 8-byte
boundary. Sealing always advances the outgoing nonce before the caller sends.
-/

namespace Tox.Session

open Crypto

/-- Decrypted and unpadded `0x1b` frame. -/
structure Frame (β : Type) where
  received : UInt32
  number : UInt32
  type : UInt8
  payload : β
  deriving DecidableEq

/-- Encrypted `0x1b` channel for one session, tagged by handshake protocol. -/
inductive Channel (β σ : Type) [WireBytes β] where
  | classic (sender : CounterSender β σ) (receiver : WindowedReceiver β σ)
  | noise (sender : NoiseSender β σ) (receiver : NoiseReceiver β σ)

/-- Outcome of attempting to open an incoming `0x1b` packet. -/
inductive OpenResult (β σ : Type) [WireBytes β] where
  /-- Wrong size, bad MAC, or undecodable header (not authenticated). -/
  | bad
  /-- Authenticated ciphertext with an all-zero or non-literal leading body. -/
  | malformed (channel : Channel β σ)
  /-- Authenticated and unpadded frame. -/
  | ok (frame : Frame β) (channel : Channel β σ)

namespace Channel

section Basic

variable {β σ : Type} [WireBytes β]

@[inline] def handshake : Channel β σ → HandshakeKind
  | .classic _ _ => .classic
  | .noise _ _ => .noise

@[inline] def nextNonce : Channel β σ → Nonce β
  | .classic s _ => s.next
  | .noise s _ => s.next

@[inline] def recvBase : Channel β σ → Nonce β
  | .classic _ r => r.base
  | .noise _ r => r.base

end Basic

section Ops

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Start a classic channel from a derived session key, local nonce seed, and
peer base nonce. -/
def startClassic (shared : SharedKey σ) (seed : NonceSeed β)
    (peerBase : Nonce β) : Channel β σ :=
  .classic (CounterSender.start shared seed) (WindowedReceiver.start shared peerBase)

/-- Start a Noise channel from split transport keys, with both nonces at 0. -/
def startNoise (sendKey recvKey : Crypto.Noise.CipherKey σ) : Channel β σ :=
  .noise (NoiseSender.start sendKey) (NoiseReceiver.start recvKey)

/-- Switch a classic channel to a new shared key and peer base nonce while
keeping the outgoing nonce counter. Returning to an earlier peer key therefore
never reuses a nonce. Noise channels are never rekeyed and stay unchanged. -/
def rekey : Channel β σ → SharedKey σ → Nonce β → Channel β σ
  | .classic s _, shared, peerBase =>
    .classic (s.rekey shared) (WindowedReceiver.start shared peerBase)
  | ch@(.noise _ _), _, _ => ch

/-- Seal one `0x1b` frame and return the updated channel with its outgoing nonce
already incremented. Returns `none` if `kind` is 0 or the payload exceeds
`maxCryptoData`. -/
def «seal» (ch : Channel β σ) (received number : UInt32) (type : UInt8) (payload : β) :
    Option (CryptoData β × Channel β σ) :=
  if type == 0 then none
  else
    let dataLen := 1 + WireBytes.size payload
    if dataLen > maxCryptoData then none
    else
      let padLen := (maxCryptoData - dataLen) % cryptoPadding
      let head := WireBytes.push (WireBytes.zeros (β := β) padLen).1 type
      let contents : DataContents β := ⟨received, number, head ++ payload⟩
      match ch with
      | .classic sender receiver =>
        let (nonce, sealed, sender') := sender.sealWire contents
        some (⟨nonce.tail, sealed.cipher⟩, .classic sender' receiver)
      | .noise sender receiver =>
        let (nonce, sealed, sender') := sender.sealWire contents
        some (⟨nonce.tail, sealed.cipher⟩, .noise sender' receiver)

/-- Open and unpad an incoming `0x1b` packet, advancing the receive nonce
window when authentication succeeds. -/
def «open» (ch : Channel β σ) (packet : CryptoData β) : OpenResult β σ :=
  let sz := WireBytes.size packet.cipher
  if sz ≤ 8 + macSize || 1 + 2 + sz > maxCryptoPacket then .bad
  else
    let opened : Option (DataContents β × Channel β σ) :=
      match ch with
      | .classic sender receiver =>
        (receiver.openWire packet.nonceTail packet.cipher).map fun (contents, receiver') =>
          (contents, .classic sender receiver')
      | .noise sender receiver =>
        (receiver.openWire packet.nonceTail packet.cipher).map fun (contents, receiver') =>
          (contents, .noise sender receiver')
    match opened with
    | none => .bad
    | some (contents, ch') =>
      let bodyLen := WireBytes.size contents.body
      match WireBytes.firstNonZero? contents.body 0 bodyLen with
      | none => .malformed ch'
      | some (idx, kind) =>
        let payload := WireBytes.slice contents.body (idx + 1) bodyLen
        .ok ⟨contents.received, contents.number, kind, payload⟩ ch'

end Ops

end Channel

end Tox.Session
