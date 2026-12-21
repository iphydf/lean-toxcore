/-!
Layer interfaces. An interface declares the operations a layer answers and the events it
reports upwards.
-/

namespace Tox.Framework

/-- Operations and events exposed by one layer. -/
structure Interface where
  Op : Type → Type
  Event : Type

namespace Interface

/-- An interface with no operations and no events. -/
abbrev empty : Interface := ⟨fun _ => Empty, Empty⟩

/-- Two interfaces combined side by side for a layer that sits on both. Kept as a
`def` so typeclass search matches `l ⊞ r` without unfolding into a lambda. -/
def and (a b : Interface) : Interface := ⟨fun α => a.Op α ⊕ b.Op α, a.Event ⊕ b.Event⟩

end Interface

@[inherit_doc Interface.and]
infixr:30 " ⊞ " => Interface.and

/-- Evidence that an operation family `op` is part of the `below` interface. -/
class HasOp (below : Interface) (op : Type → Type) where
  lift : {α : Type} → op α → below.Op α

instance : HasOp ⟨op, ev⟩ op where
  lift := id

instance (priority := low) [h : HasOp l op] : HasOp (l ⊞ r) op where
  lift x := .inl (h.lift x)

instance (priority := low - 10) [h : HasOp r op] : HasOp (l ⊞ r) op where
  lift x := .inr (h.lift x)

end Tox.Framework
