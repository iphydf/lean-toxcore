import Tox.Conference.Interface
import Tox.Group.Interface
import Tox.Messaging.Interface

/-!
Interface of the `Api` layer, exposed to clients. It composes the client-facing
operations and events of `Messaging`, `Conference`, and `Group` directly, and
hides internal cross-layer operations and events. The profile itself stays in
`Messaging`; `Api` only forwards `setName` to `Conference` as well.
-/

namespace Tox.Api

open Framework

/-- Protocol version of the client-facing `Api` and engine interface. -/
def interfaceVersion : UInt32 := 1

/-- Client-facing operations of the `Api` layer. -/
abbrev Op (β : Type) [WireBytes β] (α : Type) : Type :=
  Messaging.ClientOp β α ⊕ Conference.ClientOp β α ⊕ Group.Op β α

/-- Client-facing events emitted by the `Api` layer. -/
inductive Event (β : Type) [WireBytes β] where
  | messaging (event : Messaging.ClientEvent β)
  | conference (event : Conference.Event β)
  | group (event : Group.Event β)
  deriving DecidableEq

/-- Client-facing `Api` interface. -/
def interface (β : Type) [WireBytes β] : Interface := ⟨Op β, Event β⟩

section InterfaceInstances

variable {β : Type} [WireBytes β]

instance : HasOp (interface β) (Op β) := ⟨id⟩
instance : HasOp (interface β) (Messaging.ClientOp β) := ⟨Sum.inl⟩
instance : HasOp (interface β) (Conference.ClientOp β) := ⟨fun op => .inr (.inl op)⟩
instance : HasOp (interface β) (Group.Op β) := ⟨fun op => .inr (.inr op)⟩

/-- Convert exited peers returned by a group call into `peerExited` events. -/
def groupExitedEvents (grp : Group.GroupId β)
    (exited : Array (Group.ExitedPeer β)) : Array (Event β) :=
  exited.map fun p => .group (.peerExited grp p.key p.exit p.nick p.message)

/-- Convert a `Group.Op.leave` result into `peerExited` and optional `removed`
events. -/
def groupLeaveEvents (grp : Group.GroupId β)
    (res : Group.LeaveResult β) : Array (Event β) :=
  let evs := groupExitedEvents grp res.exited
  if res.removed then evs.push (.group (.removed grp)) else evs

/-- Convert a `Group.Op.setPrivacy` change flag into an optional `privacy`
event. -/
def groupPrivacyEvents (grp : Group.GroupId β) (privacy : Group.Privacy)
    (changed : Bool) : Array (Event β) :=
  if changed then #[.group (.privacy grp privacy)] else #[]

end InterfaceInstances

end Tox.Api
