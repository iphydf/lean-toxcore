import Tox.Api.Interface
import Tox.Framework.Program

/-!
Implementation of the `Api` layer on top of `Messaging`, `Conference`, and
`Group`. Every client operation and event passes straight through, except
`Messaging.ClientOp.setName`, which also updates `Conference` on success.
-/

namespace Tox.Api

open Framework

abbrev Below (β : Type) [WireBytes β] : Interface :=
  Messaging.interface β ⊞ Conference.interface β ⊞ Group.interface β

structure State where
  deriving DecidableEq, Repr, Inhabited

private def handleMessagingCall {β σ : Type} [WireBytes β] :
    {α : Type} → Messaging.ClientOp β α → Handler β σ (Below β) Empty State α
  | _, .setName name => do
    let res ← Handler.ask (Messaging.ClientOp.setName (β := β) name)
    if res.isOk then
      Handler.ask (Conference.InternalOp.setName (β := β) name)
    return res
  | _, op => Handler.ask op

@[nospecialize] private def handleCall {β σ : Type} [WireBytes β] :
    {α : Type} → Op β α → Handler β σ (Below β) Empty State α
  | _, .inl op => handleMessagingCall op
  | _, .inr (.inl op) => Handler.ask op
  | _, .inr (.inr op) => Handler.ask op

private def wantsEvent {β : Type} [WireBytes β] : (Below β).Event → Bool
  | .inl (.internal _) => false
  | _ => true

@[inline] def layer (β σ : Type) [WireBytes β] : Layer β σ (interface β) (Below β) State Unit where
  call := handleCall
  filter := wantsEvent
  handleEvent
    | .inl (.client ev) => Handler.tell (.messaging ev)
    | .inl (.internal _) => pure ()
    | .inr (.inl ev) => Handler.tell (.conference ev)
    | .inr (.inr ev) => Handler.tell (.group ev)
  handleTimer := pure ()
  latest _ := none
  save _ _ := ()
  sizes _ := []

end Tox.Api
