import Tox.Crypto.Key
import Tox.Framework.Interface
import Tox.Net.Address

/-!
Interface of the `Session` layer: authenticated, encrypted connections to identity keys,
shared by `Messaging` and `Conference`.
-/

namespace Tox.Session

open Crypto Framework Net

/-- Monotonic identifier assigned each time a session opens. Never reused. -/
structure Epoch where
  value : Nat
  deriving DecidableEq, Ord, Hashable, Repr

/-- Handshake protocol that established a session. -/
inductive HandshakeKind where
  | classic
  | noise
  deriving DecidableEq, Ord, Repr

/-- Configured handshake policy at startup. -/
inductive HandshakeMode where
  | classic
  | preferNoise
  | noiseOnly
  deriving DecidableEq, Ord, Repr

/-- Priority class for reliable packets. -/
inductive Priority where
  | unpaced
  | paced
  deriving DecidableEq, Repr

/-- Caller category holding a reference to a peer connection. -/
inductive UserTag where
  | messaging
  | conference
  deriving DecidableEq, Repr

/-- Reason a send was refused by `Session`. -/
inductive Refused where
  | unknown
  | notEstablished
  | noRoute
  | badType
  | tooLarge
  | windowFull
  | paced
  | notReady
  deriving DecidableEq, Repr

/-- True when a send was refused because the window is full or paced. -/
def Refused.waitsForWindow : Refused → Bool
  | .windowFull | .paced => true
  | _ => false

/-- Metadata for an established session. -/
structure SessionInfo (β : Type) [WireBytes β] where
  epoch : Epoch
  handshake : HandshakeKind
  node : PublicKey β .node
  /-- Most recent transport observed for this session. -/
  lastRoute : Transport
  deriving DecidableEq, Repr

/-- Current state returned when a caller starts using a peer. -/
structure Connection (β : Type) [WireBytes β] where
  session : Option (SessionInfo β)
  dataReady : Bool
  deriving DecidableEq, Repr

/-- Maximum payload size of one `0x1b` packet including the type byte
(peer-enforced). -/
def maxDataSize : Nat := 1373

inductive Op (β : Type) [WireBytes β] : Type → Type where
  | use (tag : UserTag) (key : PublicKey β .identity) (node : Option (PublicKey β .node)) :
      Op β (Connection β)
  /-- Release one reference. Returns `true` if the connection was closed. -/
  | release (tag : UserTag) (key : PublicKey β .identity) : Op β Bool
  /-- Send a reliable packet with `type` in `18..191` (`payload` excludes `type`). -/
  | send (key : PublicKey β .identity) (priority : Priority) (type : UInt8) (payload : β) :
      Op β (Except Refused UInt32)
  /-- Send an unreliable packet with `type` in `192..254` (`payload` excludes `type`). -/
  | sendUnreliable (key : PublicKey β .identity) (type : UInt8) (payload : β) :
      Op β (Except Refused Unit)
  /-- Number of paced reliable slots currently available. -/
  | window (key : PublicKey β .identity) : Op β Nat
  | nodeId (key : PublicKey β .identity) : Op β (Option (PublicKey β .node))
  | addr (key : PublicKey β .identity) : Op β (Option SocketAddr)
  | selfKeys : Op β (PublicKey β .identity × PublicKey β .node)
  | selfConnection : Op β (Option Transport)
  /-- Send small data over circuits to a watched key. -/
  | sendData (key : PublicKey β .identity) (id : UInt8) (payload : β) :
      Op β (Except Refused Nat)

inductive Event (β : Type) [WireBytes β] where
  | up (key : PublicKey β .identity) (info : SessionInfo β)
  | down (key : PublicKey β .identity) (epoch : Epoch)
  | reliable (key : PublicKey β .identity) (epoch : Epoch) (type : UInt8) (payload : β)
  | unreliable (key : PublicKey β .identity) (epoch : Epoch) (type : UInt8) (payload : β)
  | delivered (key : PublicKey β .identity) (epoch : Epoch) (below : UInt32)
  | window (key : PublicKey β .identity) (epoch : Epoch)
  | route (key : PublicKey β .identity) (route : Option Transport)
  | addr (key : PublicKey β .identity) (addr : Option SocketAddr)
  | data (sender : PublicKey β .identity) (id : UInt8) (payload : β)
  | dataReady (key : PublicKey β .identity)
  | selfConnection (route : Option Transport)
  deriving DecidableEq

abbrev interface (β : Type) [WireBytes β] : Interface := ⟨Op β, Event β⟩

end Tox.Session
