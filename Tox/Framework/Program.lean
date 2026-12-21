import Tox.Crypto.KeyRing
import Tox.Framework.Interface
import Tox.Framework.Metrics

/-!
Handler programs, shared step operations, and the `Layer` interface.

Shared step state (entropy, client's window, key ring, and logs) is accessed
through the functions in `Handler` instead of `StateT` around `Program`. That
threads updates through calls to lower layers without duplicating entropy, and
keeps layers from rewinding entropy or exporting keys from the key ring.
-/

namespace Tox.Framework

open Crypto

inductive LogLevel where
  | debug
  | info
  | warn
  | error
  deriving DecidableEq, Ord, Repr

structure Log where
  level : LogLevel
  layer : Option LayerId
  message : String
  deriving DecidableEq, Repr

/-- Shared state threaded through one step by the node. -/
structure StepCtx (β σ : Type) [WireBytes β] where
  clock : Clock
  entropy : Entropy β σ
  keys : KeyRing β σ
  /-- In-step reservation budget for client-bound events. `Node.step` reconciles
  the persistent balance against the events actually returned to the client. -/
  clientWindow : Nat := 1_000_000
  logs : Array Log := #[]
  currentLayer : Option LayerId := none

/-- Function that runs an operation of the layers below. Their state is `ω`. -/
abbrev Lower (β σ : Type) [WireBytes β] (below : Interface) (ω : Type) : Type 1 :=
  {γ : Type} → below.Op γ → ω → StepCtx β σ → γ × ω × StepCtx β σ

/-- A program that calls `below`, uses the shared step state, and reports events of
type `ε`. It works with any state `ω` of the layers below. -/
def Program (β σ : Type) [WireBytes β] (below : Interface) (ε α : Type) : Type 1 :=
  (ω : Type) → Lower β σ below ω → ω → StepCtx β σ → Array ε → α × ω × StepCtx β σ × Array ε

namespace Program

variable {β σ : Type} [WireBytes β]

/-- Run a program with the disjoint state `ω` of the layers below and the shared
`StepCtx`. Events are appended to `events` in emission order. -/
@[inline] def run {ω : Type} (lower : Lower β σ below ω) (p : Program β σ below ε α) (w : ω)
    (ctx : StepCtx β σ) (events : Array ε) : α × ω × StepCtx β σ × Array ε :=
  p ω lower w ctx events

@[inline] def done (a : α) : Program β σ below ε α :=
  fun _ _ w ctx events => (a, w, ctx, events)

@[inline] def andThen (p : Program β σ below ε α) (k : α → Program β σ below ε γ) :
    Program β σ below ε γ :=
  fun ω lower w ctx events =>
    let (a, w, ctx, events) := p ω lower w ctx events
    k a ω lower w ctx events

@[always_inline] instance : Monad (Program β σ below ε) where
  pure := done
  bind := andThen

/-- Transform every reported event. -/
@[inline] def mapEvent (f : ε → ε') (p : Program β σ below ε α) : Program β σ below ε' α :=
  fun ω lower w ctx events =>
    let (a, w, ctx, inner) := p ω lower w ctx #[]
    (a, w, ctx, inner.foldl (fun events e => events.push (f e)) events)

/-- Embed a program that emits no events into any event type. -/
@[inline] def liftNoEvent (p : Program β σ below Empty α) : Program β σ below ε α :=
  fun ω lower w ctx events =>
    let (a, w, ctx, _) := p ω lower w ctx #[]
    (a, w, ctx, events)

/-- Embed a program with no lower-layer calls into any `below` interface. -/
@[inline] def liftPure (p : Program β σ Interface.empty ε α) : Program β σ below ε α :=
  fun _ _ w ctx events =>
    let (a, _, ctx, events) := p Unit (fun op _ _ => Empty.elim op) () ctx events
    (a, w, ctx, events)

end Program

/-- Interpret a `Program` that emits no events. -/
@[inline] def Program.runQuiet {β σ ω : Type} [WireBytes β] {below : Interface}
    (lower : Lower β σ below ω)
    (p : Program β σ below Empty α) (w : ω) (ctx : StepCtx β σ) : α × ω × StepCtx β σ :=
  let (a, w, ctx, _) := Program.run lower p w ctx #[]
  (a, w, ctx)

/-- Interpret a `Program` that makes no lower-layer calls. -/
@[inline] def Program.runPure {β σ : Type} [WireBytes β] {ε : Type}
    (p : Program β σ Interface.empty ε α) (ctx : StepCtx β σ) : α × StepCtx β σ × Array ε :=
  let (a, _, ctx, events) := Program.run (fun op _ _ => Empty.elim op) p () ctx #[]
  (a, ctx, events)

/-- A layer handler modifying state `st`, calling `below`, and emitting `ε`. -/
abbrev Handler (β σ : Type) [WireBytes β] (below : Interface) (ε st : Type) :=
  StateT st (Program β σ below ε)

namespace Handler

variable {β σ : Type} [WireBytes β] {below : Interface} {ε st : Type}

/-- Use the shared step state. -/
@[inline] private def sys (f : StepCtx β σ → α × StepCtx β σ) : Handler β σ below ε st α :=
  fun s _ _ w ctx events =>
    let (a, ctx) := f ctx
    ((a, s), w, ctx, events)

/-- Use the entropy. -/
@[inline] private def draw (f : Entropy β σ → α × Entropy β σ) : Handler β σ below ε st α :=
  sys fun ctx =>
    let (a, entropy) := f ctx.entropy
    (a, { ctx with entropy })

/-- Use the keys and the entropy. -/
@[inline] private def withKeys (f : KeyRing β σ → Entropy β σ → α × KeyRing β σ × Entropy β σ) :
    Handler β σ below ε st α :=
  sys fun ctx =>
    let (a, keys, entropy) := f ctx.keys ctx.entropy
    (a, { ctx with keys, entropy })

/-- Call an operation of `below` directly. -/
@[inline] def askDirect (op : below.Op α) : Handler β σ below ε st α :=
  fun s _ lower w ctx events =>
    let (a, w, ctx) := lower op w ctx
    ((a, s), w, ctx, events)

/-- Call an operation belonging to one of the interfaces in `below`. -/
@[inline] def ask {op : Type → Type} [HasOp below op] (x : op α) : Handler β σ below ε st α :=
  askDirect (HasOp.lift x)

/-- Report an event to the layers above. -/
@[inline] def tell (e : ε) : Handler β σ below ε st Unit :=
  fun s _ _ w ctx events => (((), s), w, ctx, events.push e)

@[inline] def clock : Handler β σ below ε st Clock := sys fun ctx => (ctx.clock, ctx)
@[inline] def now : Handler β σ below ε st Time := (·.now) <$> clock
@[inline] def unix : Handler β σ below ε st UnixTime := (·.unix) <$> clock

@[inline] def clientWindow : Handler β σ below ε st Nat := sys fun ctx => (ctx.clientWindow, ctx)

@[inline] def takeWindow (n : Nat := 1) : Handler β σ below ε st Bool :=
  sys fun ctx =>
    if ctx.clientWindow ≥ n then (true, { ctx with clientWindow := ctx.clientWindow - n })
    else (false, ctx)

@[inline] def spendWindow (n : Nat := 1) : Handler β σ below ε st Unit :=
  sys fun ctx => ((), { ctx with clientWindow := ctx.clientWindow - n })

@[inline] def log (level : LogLevel) (message : String) : Handler β σ below ε st Unit :=
  sys fun ctx => ((), { ctx with logs := ctx.logs.push ⟨level, ctx.currentLayer, message⟩ })

@[inline] def keyDropGroup (h : SignHandle .group) : Handler β σ below ε st Unit :=
  sys fun ctx => ((), { ctx with keys := ctx.keys.dropGroup h })

@[inline] def keyDropMember (sign : SignHandle .member) (box : BoxHandle .member) :
    Handler β σ below ε st Unit :=
  sys fun ctx => ((), { ctx with keys := ctx.keys.dropMember sign box })

section Crypto

variable [Primitives β σ]

@[inline] def randBytes (n : Nat) : Handler β σ below ε st (Bytes n) := draw (·.bytes n)
@[inline] def randU64 : Handler β σ below ε st UInt64 := draw (·.u64)

@[inline] def randBelow (n : Nat) : Handler β σ below ε st Nat := do
  let r ← randU64
  return if n = 0 then 0 else r.toNat % n

@[inline] def randSecret (role : KeyRole) : Handler β σ below ε st (SecretKey σ role) :=
  draw (·.secretKey)

@[inline] def randShared : Handler β σ below ε st (SharedKey σ) := draw (·.sharedKey)
@[inline] def randAuth : Handler β σ below ε st (AuthKey σ) := draw (·.authKey)
@[inline] def randNonceSeed : Handler β σ below ε st (NonceSeed β) := draw (·.nonceSeed)

@[inline] def sealSharedRaw (key : SharedKey σ) (plain : β) :
    Handler β σ below ε st (Nonce β × β) :=
  draw fun entropy =>
    let (n, c, entropy) := key.sealFreshRaw plain entropy
    ((n, c), entropy)

@[inline] def sealTaggedRaw (key : SharedKey σ) (tagKey : AuthKey σ) (plain : β) :
    Handler β σ below ε st (Nonce β × β) :=
  draw fun entropy =>
    let (n, c, entropy) := key.sealTaggedRaw tagKey plain entropy
    ((n, c), entropy)

@[inline] def sealShared [Wire β α s] (key : SharedKey σ) (value : α) :
    Handler β σ below ε st (Nonce β × Sealed β α) := do
  let (n, c) ← sealSharedRaw key (Wire.encode value)
  return (n, ⟨c⟩)

@[inline] def sealOnion2 (k2 k3 : SharedKey σ) (step3 : β) (wrap2 : β → β) :
    Handler β σ below ε st (Nonce β × β) :=
  draw fun entropy =>
    let (n, c, entropy) := Crypto.sealOnion2 k2 k3 step3 wrap2 entropy
    ((n, c), entropy)

@[inline] def keyBoxPublic (h : BoxHandle r) :
    Handler β σ below ε st (Option (PublicKey β r.toKeyRole)) :=
  sys fun ctx => (ctx.keys.boxPublic? h, ctx)

@[inline] def keySealRaw (h : BoxHandle r) (peer : PublicKey β s) (plain : β) :
    Handler β σ below ε st (Option (Nonce β × β)) :=
  withKeys (·.sealFresh h peer plain ·)

@[inline] def keySeal [Wire β α sp] (h : BoxHandle r) (peer : PublicKey β s) (value : α) :
    Handler β σ below ε st (Option (Nonce β × Sealed β α)) := do
  let res ← keySealRaw h peer (Wire.encode value)
  return res.map fun (n, c) => (n, ⟨c⟩)

@[inline] def keyOpenRaw (h : BoxHandle r) (peer : PublicKey β s) (nonce : Nonce β) (cipher : β) :
    Handler β σ below ε st (Option β) :=
  sys fun ctx =>
    let (res, keys) := ctx.keys.openRaw h peer nonce cipher
    (res, { ctx with keys })

@[inline] def keyOpen [Wire β α sp] (h : BoxHandle r) (peer : PublicKey β s) (nonce : Nonce β)
    (box : Sealed β α) : Handler β σ below ε st (Option α) := do
  let plain? ← keyOpenRaw h peer nonce box.cipher
  return plain? >>= Wire.decode

@[inline] def keyMixKey (h : BoxHandle .identity) (peer : PublicKey β r)
    (ck : Noise.ChainKey σ) :
    Handler β σ below ε st (Option (Noise.ChainKey σ × Noise.CipherKey σ)) :=
  sys fun ctx => (ctx.keys.mixKey h peer ck, ctx)

@[inline] def noiseMixKey (h : BoxHandle .identity) (peer : PublicKey β r)
    (s : Noise.Symmetric β σ) :
    Handler β σ below ε st (Option (Noise.Symmetric β σ × Noise.CipherKey σ)) := do
  let res ← keyMixKey h peer s.ck
  return res.map fun (ck, k) => ({ s with ck }, k)

@[inline] def keySign (h : SignHandle r) (msg : β) :
    Handler β σ below ε st (Option (Signature β)) :=
  sys fun ctx => (ctx.keys.sign h msg, ctx)

@[inline] def keySealOnion3 (h : BoxHandle .node) (hop1 : PublicKey β .node) (k2 k3 : SharedKey σ)
    (step3 : β) (wrap2 wrap1 : β → β) : Handler β σ below ε st (Option (Nonce β × β)) :=
  withKeys (·.sealOnion3 h hop1 k2 k3 step3 wrap2 wrap1 ·)

@[inline] def keySealOnionData (h : BoxHandle .identity) (contact : PublicKey β .identity)
    (innerPlain : β) (wrapOuter : β → β) (targets : Array (PublicKey β .data)) :
    Handler β σ below ε st (Option (Nonce β × Array (Option (PublicKey β .onion × β)))) :=
  withKeys (·.sealOnionData h contact innerPlain wrapOuter targets ·)

@[inline] def keyNewGroup :
    Handler β σ below ε st (SignHandle .group × SignPublicKey β .group × PublicKey β .group) :=
  withKeys fun keys entropy =>
    let (h, sign, box, keys, entropy) := keys.createGroupKey entropy
    ((h, sign, box), keys, entropy)

@[inline] def keyNewMember :
    Handler β σ below ε st (SignHandle .member × BoxHandle .member × SignPublicKey β .member ×
      PublicKey β .member) :=
  withKeys fun keys entropy =>
    let (hs, hb, sign, box, keys, entropy) := keys.createMemberKey entropy
    ((hs, hb, sign, box), keys, entropy)

end Crypto

/-- Run a stateless handler inside a stateful one. -/
@[inline] def sub (p : Handler β σ below ε Unit α) : Handler β σ below ε st α :=
  fun s => (p ()).andThen fun (a, _) => .done (a, s)

/-- Run a handler on an explicit sub-state value, returning the new sub-state. -/
@[inline] def runOn (t : τ) (p : Handler β σ below ε τ α) : Handler β σ below ε st (α × τ) :=
  fun s => (p t).andThen fun (a, t') => .done ((a, t'), s)

/-- Lift a handler that emits no events into one with any event type. -/
@[inline] def quiet (p : Handler β σ below Empty st α) : Handler β σ below ε st α :=
  fun s => (p s).liftNoEvent

/-- Transform emitted events. -/
@[inline] def mapEvent (f : ε → ε') (p : Handler β σ below ε st α) : Handler β σ below ε' st α :=
  fun s => (p s).mapEvent f

/-- Lift a handler that makes no lower-layer calls. -/
@[inline] def liftPure (p : Handler β σ Interface.empty ε st α) : Handler β σ below ε st α :=
  fun s => (p s).liftPure

/-- Run a handler directly against a lower-layer interpreter and `StepCtx`. -/
@[inline] def run {ω : Type} (lower : Lower β σ below ω)
    (p : Handler β σ below ε st α) (s : st) (w : ω) (ctx : StepCtx β σ) :
    α × st × ω × StepCtx β σ × Array ε :=
  let ((a, s'), w', ctx', evs) := Program.run lower (p s) w ctx #[]
  (a, s', w', ctx', evs)

end Handler

-- A layer can only use the functions above, because it can't see what a program is.
attribute [irreducible] Program

/-- A layer offering `above` on top of `below`, with state `st` and saved state
`saved`. `call` and `stop` cannot emit events, so event propagation is strictly
upwards and terminates without loops.

If a function has type class parameters, Lean makes a copy for each caller and only optimises those.
Use `@[nospecialize]` for the functions of a layer to avoid this. -/
structure Layer (β σ : Type) [WireBytes β] (above below : Interface) (st saved : Type) where
  call : {α : Type} → above.Op α → Handler β σ below Empty st α
  /-- True when this layer accepts `event` from below. The node skips and does
  not count events that return `false`. -/
  filter : below.Event → Bool := fun _ => true
  handleEvent : below.Event → Handler β σ below above.Event st Unit
  handleTimer : Handler β σ below above.Event st Unit
  drain : Handler β σ below above.Event st Unit := pure ()
  stop : Handler β σ below Empty st Unit := pure ()
  /-- Soonest latest deadline at which the node must wake this layer. -/
  latest : st → Option Time
  /-- Soonest earliest time at which this layer can share a wake-up. -/
  earliest : st → Option Time := latest
  /-- True when this layer is holding packets back for `clientWindow`. -/
  buffered : st → Bool := fun _ => false
  save : st → UnixTime → saved
  sizes : st → List Size
  counts : st → PacketCounts := fun _ => {}
  status : st → Time → String := fun _ _ => ""

end Tox.Framework
