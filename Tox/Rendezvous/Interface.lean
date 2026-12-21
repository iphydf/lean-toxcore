import Tox.Framework.Interface
import Tox.Wire.Announce

/-!
Interface of the `Rendezvous` layer (the onion client). It announces our identity,
finds peers and public group members, and sends small data over circuits.
-/

namespace Tox.Rendezvous

open Crypto Framework Wire

/-- Maximum circuit nodes persisted in save section 11 (peer-enforced). -/
def maxSavedCircuitNodes : Nat := 8

structure Saved (β : Type) [WireBytes β] where
  circuitNodes : BoundedArray maxSavedCircuitNodes (NodeInfo β) := .empty
  deriving DecidableEq, Repr

inductive Op (β : Type) [WireBytes β] : Type → Type where
  /-- Start looking up `key`. Returns whether `sendData` is currently ready. -/
  | watch (key : PublicKey β .identity) : Op β Bool
  | unwatch (key : PublicKey β .identity) : Op β Unit
  | setNodeId (key : PublicKey β .identity) (node : PublicKey β .node) : Op β Unit
  /-- Clear a displaced or expired node ID for a watched peer. -/
  | clearNodeId (key : PublicKey β .identity) : Op β Unit
  | setOnline (key : PublicKey β .identity) (online : Bool) : Op β Unit
  /-- Send small data to `key` over circuits. Returns packets actually sent. -/
  | sendData (key : PublicKey β .identity) (body : RequestBody β) : Op β Nat
  | isAnnounced : Op β Bool
  /-- Start or update a public group search. Passing `none` clears any attached
  announce payload. -/
  | searchGroup (chatId : SignPublicKey β .group) (announce : Option (PublicAnnounce β)) :
      Op β Unit
  | stopGroup (chatId : SignPublicKey β .group) : Op β Unit

inductive Event (β : Type) [WireBytes β] where
  | announced (up : Bool)
  | nodeId (peer : PublicKey β .identity) (node : PublicKey β .node)
  | relay (peer : PublicKey β .identity) (relay : NodeInfo β)
  | dataReady (peer : PublicKey β .identity) (ready : Bool)
  | data (sender : PublicKey β .identity) (body : RequestBody β)
  | groupAnnounces (chatId : SignPublicKey β .group)
      (announces : BoundedArray maxSentAnnounces (GroupAnnounce β))
  deriving DecidableEq

abbrev interface (β : Type) [WireBytes β] : Interface := ⟨Op β, Event β⟩

end Tox.Rendezvous
