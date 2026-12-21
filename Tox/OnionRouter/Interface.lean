import Tox.Framework.Interface
import Tox.Wire.Announce

/-!
Interface of the `OnionRouter` layer. It serves other nodes and accepts local
public group announcements so peers querying our announce store can find groups
we participate in directly.
-/

namespace Tox.OnionRouter

open Crypto Framework Wire

/-- Operations accepted by the `OnionRouter` layer. -/
inductive Op (β : Type) [WireBytes β] : Type → Type where
  /-- Store or clear this node's own public group announce for `chatId`. -/
  | setOwnGroup (chatId : SignPublicKey β .group) (announce : Option (GroupAnnounce β)) : Op β Unit

/-- Stub response when `OnionRouter` is disabled. -/
def Op.disabled {β : Type} [WireBytes β] : {α : Type} → Op β α → α
  | _, .setOwnGroup _ _ => ()

abbrev Event : Type := Empty

abbrev interface (β : Type) [WireBytes β] : Interface :=
  ⟨Op β, Event⟩

end Tox.OnionRouter
