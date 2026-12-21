/-!
Shared specification for ordered, duplicate-free packet delivery.
-/

namespace Tox.Framework

/-- The packets handed up by the receiver form a prefix of the packets given to
the sender. -/
def Delivers (sent handed : List α) : Prop :=
  handed <+: sent

/-- Executable prefix check used by delivery tests. -/
def deliversBool [BEq α] (sent handed : List α) : Bool :=
  handed.isPrefixOf sent

end Tox.Framework
