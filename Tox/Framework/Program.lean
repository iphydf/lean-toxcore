import Tox.Crypto.KeyRing
import Tox.Framework.Interface
import Tox.Framework.Metrics

/-!
Handler programs, shared step operations, and the `Layer` interface.

Shared step state (entropy, client's window, key ring, and logs) is accessed
through `SysOp` instead of `StateT` around `Program`. That threads updates through
calls to lower layers without duplicating entropy, and keeps layers from
rewinding entropy or exporting keys from the key ring.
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

/-- Shared step operations available to every layer handler. -/
inductive SysOp (β σ : Type) [WireBytes β] : Type → Type where
  | clock : SysOp β σ Clock
  | randBytes (n : Nat) : SysOp β σ (Bytes n)
  | randU64 : SysOp β σ UInt64
  | randSecret (role : KeyRole) : SysOp β σ (SecretKey σ role)
  | randShared : SysOp β σ (SharedKey σ)
  | randAuth : SysOp β σ (AuthKey σ)
  | randNonceSeed : SysOp β σ (NonceSeed β)
  | sealShared (key : SharedKey σ) (plain : β) : SysOp β σ (Nonce β × β)
  | sealOnion2 (k2 k3 : SharedKey σ) (step3 : β) (wrap2 : β → β) : SysOp β σ (Nonce β × β)
  | keyBoxPublic {r : BoxRole} (h : BoxHandle r) : SysOp β σ (Option (PublicKey β r.toKeyRole))
  | keySeal {r : BoxRole} {s : KeyRole} (h : BoxHandle r) (peer : PublicKey β s) (plain : β) :
      SysOp β σ (Option (Nonce β × β))
  | keyOpen {r : BoxRole} {s : KeyRole} (h : BoxHandle r) (peer : PublicKey β s)
      (nonce : Nonce β) (cipher : β) : SysOp β σ (Option β)
  | keyMixKey {r : KeyRole} (h : BoxHandle .identity) (peer : PublicKey β r)
      (ck : Noise.ChainKey σ) : SysOp β σ (Option (Noise.ChainKey σ × Noise.CipherKey σ))
  | keySign {r : SignRole} (h : SignHandle r) (msg : β) : SysOp β σ (Option (Signature β))
  | keySealOnion3 (h : BoxHandle .node) (hop1 : PublicKey β .node) (k2 k3 : SharedKey σ)
      (step3 : β) (wrap2 wrap1 : β → β) : SysOp β σ (Option (Nonce β × β))
  | keySealOnionData (h : BoxHandle .identity) (contact : PublicKey β .identity)
      (innerPlain : β) (wrapOuter : β → β) (targets : Array (PublicKey β .data)) :
      SysOp β σ (Option (Nonce β × Array (Option (PublicKey β .onion × β))))
  | keyNewGroup : SysOp β σ (SignHandle .group × SignPublicKey β .group × PublicKey β .group)
  | keyNewMember :
      SysOp β σ (SignHandle .member × BoxHandle .member × SignPublicKey β .member ×
        PublicKey β .member)
  | keyDropGroup (h : SignHandle .group) : SysOp β σ Unit
  | keyDropMember (sign : SignHandle .member) (box : BoxHandle .member) : SysOp β σ Unit
  | clientWindow : SysOp β σ Nat
  | takeWindow (n : Nat) : SysOp β σ Bool
  | spendWindow (n : Nat) : SysOp β σ Unit
  | log (level : LogLevel) (message : String) : SysOp β σ Unit

/-- A program that calls `below`, uses shared `SysOp`s, and reports events of
type `ε`. The `bind` constructor keeps left-associated binds linear. -/
inductive Program (β σ : Type) [WireBytes β] (below : Interface) (ε : Type) : Type → Type 1 where
  | done : α → Program β σ below ε α
  | call : below.Op γ → (γ → Program β σ below ε α) → Program β σ below ε α
  | sys : SysOp β σ γ → (γ → Program β σ below ε α) → Program β σ below ε α
  | tell : ε → Program β σ below ε α → Program β σ below ε α
  | bind : Program β σ below ε γ → (γ → Program β σ below ε α) → Program β σ below ε α

namespace Program

variable {β σ : Type} [WireBytes β]

@[inline] def andThen : Program β σ below ε α → (α → Program β σ below ε γ) → Program β σ below ε γ
  | .done a, k => k a
  | p, k => .bind p k

instance : Monad (Program β σ below ε) where
  pure := .done
  bind := andThen

/-- Transform every reported event. -/
def mapEvent (f : ε → ε') : Program β σ below ε α → Program β σ below ε' α
  | .done a => .done a
  | .call op k => .call op fun x => mapEvent f (k x)
  | .sys op k => .sys op fun x => mapEvent f (k x)
  | .tell e next => .tell (f e) (mapEvent f next)
  | .bind p k => .bind (mapEvent f p) fun x => mapEvent f (k x)

/-- Embed a program that emits no events into any event type. -/
def liftNoEvent (p : Program β σ below Empty α) : Program β σ below ε α :=
  p.mapEvent Empty.elim

/-- Embed a program with no lower-layer calls into any `below` interface. -/
def liftPure : Program β σ Interface.empty ε α → Program β σ below ε α
  | .done a => .done a
  | .call op _ => Empty.elim op
  | .sys op k => .sys op fun x => liftPure (k x)
  | .tell e next => .tell e (liftPure next)
  | .bind p k => .bind (liftPure p) fun x => liftPure (k x)

end Program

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

namespace StepCtx

/-- Execute one `SysOp` against the shared step context. -/
def exec {β σ : Type} [WireBytes β] [Primitives β σ] (ctx : StepCtx β σ) :
    {γ : Type} → SysOp β σ γ → γ × StepCtx β σ
  | _, .clock => (ctx.clock, ctx)
  | _, .randBytes n =>
    let (b, e) := ctx.entropy.bytes n
    (b, { ctx with entropy := e })
  | _, .randU64 =>
    let (v, e) := ctx.entropy.u64
    (v, { ctx with entropy := e })
  | _, .randSecret _ =>
    let (k, e) := ctx.entropy.secretKey
    (k, { ctx with entropy := e })
  | _, .randShared =>
    let (k, e) := ctx.entropy.sharedKey
    (k, { ctx with entropy := e })
  | _, .randAuth =>
    let (k, e) := ctx.entropy.authKey
    (k, { ctx with entropy := e })
  | _, .randNonceSeed =>
    let (s, e) := ctx.entropy.nonceSeed
    (s, { ctx with entropy := e })
  | _, .sealShared key plain =>
    let (n, c, e) := key.sealFreshRaw plain ctx.entropy
    ((n, c), { ctx with entropy := e })
  | _, .sealOnion2 k2 k3 step3 wrap2 =>
    let (n, c, e) := Crypto.sealOnion2 k2 k3 step3 wrap2 ctx.entropy
    ((n, c), { ctx with entropy := e })
  | _, .keyBoxPublic h => (ctx.keys.boxPublic? h, ctx)
  | _, .keySeal h peer plain =>
    let (res, kr, e) := ctx.keys.sealFresh h peer plain ctx.entropy
    (res, { ctx with keys := kr, entropy := e })
  | _, .keyOpen h peer nonce cipher =>
    let (res, kr) := ctx.keys.openRaw h peer nonce cipher
    (res, { ctx with keys := kr })
  | _, .keyMixKey h peer ck => (ctx.keys.mixKey h peer ck, ctx)
  | _, .keySign h msg => (ctx.keys.sign h msg, ctx)
  | _, .keySealOnion3 h hop1 k2 k3 step3 wrap2 wrap1 =>
    let (res, kr, e) := ctx.keys.sealOnion3 h hop1 k2 k3 step3 wrap2 wrap1 ctx.entropy
    (res, { ctx with keys := kr, entropy := e })
  | _, .keySealOnionData h contact innerPlain wrapOuter targets =>
    let (res, kr, e) := ctx.keys.sealOnionData h contact innerPlain wrapOuter targets ctx.entropy
    (res, { ctx with keys := kr, entropy := e })
  | _, .keyNewGroup =>
    let (h, spk, bpk, kr, e) := ctx.keys.createGroupKey ctx.entropy
    ((h, spk, bpk), { ctx with keys := kr, entropy := e })
  | _, .keyNewMember =>
    let (sh, bh, spk, bpk, kr, e) := ctx.keys.createMemberKey ctx.entropy
    ((sh, bh, spk, bpk), { ctx with keys := kr, entropy := e })
  | _, .keyDropGroup h =>
    ((), { ctx with keys := ctx.keys.dropGroup h })
  | _, .keyDropMember sh bh =>
    ((), { ctx with keys := ctx.keys.dropMember sh bh })
  | _, .clientWindow => (ctx.clientWindow, ctx)
  | _, .takeWindow n =>
    if ctx.clientWindow ≥ n then (true, { ctx with clientWindow := ctx.clientWindow - n })
    else (false, ctx)
  | _, .spendWindow n =>
    ((), { ctx with clientWindow := ctx.clientWindow - n })
  | _, .log level message =>
    ((), { ctx with logs := ctx.logs.push ⟨level, ctx.currentLayer, message⟩ })

end StepCtx

/-- Interpret a `Program` with a disjoint lower-layer state `ω` and shared `StepCtx`.
Events are appended to `events` in emission order. -/
def Program.run {β σ ω : Type} [WireBytes β] [Primitives β σ] {below : Interface} {ε : Type}
    (lower : {γ : Type} → below.Op γ → ω → StepCtx β σ → γ × ω × StepCtx β σ) :
    {α : Type} → Program β σ below ε α → ω → StepCtx β σ → Array ε →
      α × ω × StepCtx β σ × Array ε
  | _, .done a, w, ctx, events => (a, w, ctx, events)
  | _, .call op k, w, ctx, events =>
    let (x, w, ctx) := lower op w ctx
    Program.run lower (k x) w ctx events
  | _, .sys op k, w, ctx, events =>
    let (x, ctx) := ctx.exec op
    Program.run lower (k x) w ctx events
  | _, .tell e next, w, ctx, events =>
    Program.run lower next w ctx (events.push e)
  | _, .bind p k, w, ctx, events =>
    let (x, w, ctx, events) := Program.run lower p w ctx events
    Program.run lower (k x) w ctx events

/-- Interpret a `Program` that emits no events. -/
@[inline] def Program.runQuiet {β σ ω : Type} [WireBytes β] [Primitives β σ] {below : Interface}
    (lower : {γ : Type} → below.Op γ → ω → StepCtx β σ → γ × ω × StepCtx β σ)
    (p : Program β σ below Empty α) (w : ω) (ctx : StepCtx β σ) : α × ω × StepCtx β σ :=
  let (a, w, ctx, _) := Program.run lower p w ctx #[]
  (a, w, ctx)

/-- Interpret a `Program` that makes no lower-layer calls. -/
@[inline] def Program.runPure {β σ : Type} [WireBytes β] [Primitives β σ] {ε : Type}
    (p : Program β σ Interface.empty ε α) (ctx : StepCtx β σ) : α × StepCtx β σ × Array ε :=
  let (a, _, ctx, events) := Program.run (fun op _ _ => Empty.elim op) p () ctx #[]
  (a, ctx, events)

/-- A layer handler modifying state `st`, calling `below`, and emitting `ε`. -/
abbrev Handler (β σ : Type) [WireBytes β] (below : Interface) (ε st : Type) :=
  StateT st (Program β σ below ε)

namespace Handler

variable {β σ : Type} [WireBytes β] {below : Interface} {ε st : Type}

@[inline] def sys (op : SysOp β σ α) : Handler β σ below ε st α :=
  fun s => .sys op fun a => .done (a, s)

/-- Call an operation of `below` directly. -/
@[inline] def askDirect (op : below.Op α) : Handler β σ below ε st α :=
  fun s => .call op fun a => .done (a, s)

/-- Call an operation belonging to one of the interfaces in `below`. -/
@[inline] def ask {op : Type → Type} [HasOp below op] (x : op α) : Handler β σ below ε st α :=
  askDirect (HasOp.lift x)

/-- Report an event to the layers above. -/
@[inline] def tell (e : ε) : Handler β σ below ε st Unit :=
  fun s => .tell e (.done ((), s))

@[inline] def clock : Handler β σ below ε st Clock := sys .clock
@[inline] def now : Handler β σ below ε st Time := (·.now) <$> clock
@[inline] def unix : Handler β σ below ε st UnixTime := (·.unix) <$> clock

@[inline] def randBytes (n : Nat) : Handler β σ below ε st (Bytes n) := sys (.randBytes n)
@[inline] def randU64 : Handler β σ below ε st UInt64 := sys .randU64

@[inline] def randBelow (n : Nat) : Handler β σ below ε st Nat := do
  let r ← randU64
  return if n = 0 then 0 else r.toNat % n

@[inline] def randSecret (role : KeyRole) : Handler β σ below ε st (SecretKey σ role) :=
  sys (.randSecret role)

@[inline] def randShared : Handler β σ below ε st (SharedKey σ) := sys .randShared
@[inline] def randAuth : Handler β σ below ε st (AuthKey σ) := sys .randAuth
@[inline] def randNonceSeed : Handler β σ below ε st (NonceSeed β) := sys .randNonceSeed

@[inline] def sealSharedRaw (key : SharedKey σ) (plain : β) :
    Handler β σ below ε st (Nonce β × β) :=
  sys (.sealShared key plain)

@[inline] def sealShared [Wire β α s] (key : SharedKey σ) (value : α) :
    Handler β σ below ε st (Nonce β × Sealed β α) := do
  let (n, c) ← sealSharedRaw key (Wire.encode value)
  return (n, ⟨c⟩)

@[inline] def sealOnion2 (k2 k3 : SharedKey σ) (step3 : β) (wrap2 : β → β) :
    Handler β σ below ε st (Nonce β × β) :=
  sys (.sealOnion2 k2 k3 step3 wrap2)

@[inline] def keyBoxPublic (h : BoxHandle r) :
    Handler β σ below ε st (Option (PublicKey β r.toKeyRole)) :=
  sys (.keyBoxPublic h)

@[inline] def keySealRaw (h : BoxHandle r) (peer : PublicKey β s) (plain : β) :
    Handler β σ below ε st (Option (Nonce β × β)) :=
  sys (.keySeal h peer plain)

@[inline] def keySeal [Wire β α sp] (h : BoxHandle r) (peer : PublicKey β s) (value : α) :
    Handler β σ below ε st (Option (Nonce β × Sealed β α)) := do
  let res ← keySealRaw h peer (Wire.encode value)
  return res.map fun (n, c) => (n, ⟨c⟩)

@[inline] def keyOpenRaw (h : BoxHandle r) (peer : PublicKey β s) (nonce : Nonce β) (cipher : β) :
    Handler β σ below ε st (Option β) :=
  sys (.keyOpen h peer nonce cipher)

@[inline] def keyOpen [Wire β α sp] (h : BoxHandle r) (peer : PublicKey β s) (nonce : Nonce β)
    (box : Sealed β α) : Handler β σ below ε st (Option α) := do
  let plain? ← keyOpenRaw h peer nonce box.cipher
  return plain? >>= Wire.decode

@[inline] def keyMixKey (h : BoxHandle .identity) (peer : PublicKey β r)
    (ck : Noise.ChainKey σ) :
    Handler β σ below ε st (Option (Noise.ChainKey σ × Noise.CipherKey σ)) :=
  sys (.keyMixKey h peer ck)

@[inline] def noiseMixKey (h : BoxHandle .identity) (peer : PublicKey β r)
    (s : Noise.Symmetric β σ) :
    Handler β σ below ε st (Option (Noise.Symmetric β σ × Noise.CipherKey σ)) := do
  let res ← keyMixKey h peer s.ck
  return res.map fun (ck, k) => ({ s with ck }, k)

@[inline] def keySign (h : SignHandle r) (msg : β) :
    Handler β σ below ε st (Option (Signature β)) :=
  sys (.keySign h msg)

@[inline] def keySealOnion3 (h : BoxHandle .node) (hop1 : PublicKey β .node) (k2 k3 : SharedKey σ)
    (step3 : β) (wrap2 wrap1 : β → β) : Handler β σ below ε st (Option (Nonce β × β)) :=
  sys (.keySealOnion3 h hop1 k2 k3 step3 wrap2 wrap1)

@[inline] def keySealOnionData (h : BoxHandle .identity) (contact : PublicKey β .identity)
    (innerPlain : β) (wrapOuter : β → β) (targets : Array (PublicKey β .data)) :
    Handler β σ below ε st (Option (Nonce β × Array (Option (PublicKey β .onion × β)))) :=
  sys (.keySealOnionData h contact innerPlain wrapOuter targets)

@[inline] def keyNewGroup :
    Handler β σ below ε st (SignHandle .group × SignPublicKey β .group × PublicKey β .group) :=
  sys .keyNewGroup

@[inline] def keyNewMember :
    Handler β σ below ε st (SignHandle .member × BoxHandle .member × SignPublicKey β .member ×
      PublicKey β .member) :=
  sys .keyNewMember

@[inline] def keyDropGroup (h : SignHandle .group) : Handler β σ below ε st Unit :=
  sys (.keyDropGroup h)

@[inline] def keyDropMember (sign : SignHandle .member) (box : BoxHandle .member) :
    Handler β σ below ε st Unit :=
  sys (.keyDropMember sign box)

@[inline] def clientWindow : Handler β σ below ε st Nat := sys .clientWindow
@[inline] def takeWindow (n : Nat := 1) : Handler β σ below ε st Bool := sys (.takeWindow n)
@[inline] def spendWindow (n : Nat := 1) : Handler β σ below ε st Unit := sys (.spendWindow n)
@[inline] def log (level : LogLevel) (msg : String) : Handler β σ below ε st Unit :=
  sys (.log level msg)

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
@[inline] def run {ω : Type} [Primitives β σ]
    (lower : {γ : Type} → below.Op γ → ω → StepCtx β σ → γ × ω × StepCtx β σ)
    (p : Handler β σ below ε st α) (s : st) (w : ω) (ctx : StepCtx β σ) :
    α × st × ω × StepCtx β σ × Array ε :=
  let ((a, s'), w', ctx', evs) := Program.run lower (p s) w ctx #[]
  (a, s', w', ctx', evs)

end Handler

/-- A layer offering `above` on top of `below`, with state `st` and saved state
`saved`. `call` and `stop` cannot emit events, so event propagation is strictly
upwards and terminates without loops. -/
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
