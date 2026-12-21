import Tox.Crypto.Key
import Tox.Framework.Interface
import Tox.Net.Address

/-!
Interface of the optional `RelayServer` layer. Only `OnionRouter` sits on it, to
exchange onion packets for accepted TCP relay clients.
-/

namespace Tox.RelayServer

open Crypto Framework Net

inductive Op (β : Type) : Type → Type where
  | deliverOnion (stream : StreamId) (data : β) : Op β Bool

/-- Result returned when the optional `RelayServer` layer is disabled. -/
def Op.disabled {β : Type} : {α : Type} → Op β α → α
  | _, .deliverOnion _ _ => false

inductive Event (β : Type) [WireBytes β] where
  | onionRequest (stream : StreamId) (nonce : Nonce β) (hop : β)
  deriving DecidableEq

abbrev interface (β : Type) [WireBytes β] : Interface := ⟨Op β, Event β⟩

end Tox.RelayServer
