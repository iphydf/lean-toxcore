import Tox.OnionRouter.Layer
import Tox.Overlay.Layer
import Tox.RelayServer.Layer

/-!
Wiring for the bottom four layers (`Io`, `Overlay`, `RelayServer`, and
`OnionRouter`), exposed both as a standalone `Bootstrap` node and as shared
helpers for the full `Node`.
-/

namespace Tox.Node

open Crypto Framework Net Wire

/-- Outgoing I/O operations and node-level counters collected during a step. -/
structure IoState (β : Type) where
  out : Array (Io.Out β) := #[]
  metrics : Metrics := {}

/-- Lower-layer state below `OnionRouter`. -/
structure BelowOnion (β σ : Type) [WireBytes β] where
  io : IoState β
  overlay : Overlay.State β σ
  relayServer : Option (RelayServer.State β σ)

/-- Lower-layer state bundles that carry node-level `Metrics`. Instances
destructure their record so active layer states keep reference count 1. -/
class HasMetrics (ω : Type) where
  mapMetrics : (Metrics → Metrics) → ω → ω

instance : HasMetrics (IoState β) where
  mapMetrics f | ⟨out, m⟩ => ⟨out, f m⟩

instance [WireBytes β] : HasMetrics (BelowOnion β σ) where
  mapMetrics f
    | ⟨io, overlay, relayServer⟩ =>
      ⟨HasMetrics.mapMetrics f io, overlay, relayServer⟩

/-- Shift a caller-supplied entropy stream past every index this node has
already drawn, so repeating a seed across steps never reuses a nonce. -/
@[inline] def advanceEntropy {β σ : Type} (e : Entropy β σ) (nextIndex : Nat) : Entropy β σ :=
  { e with index := e.index + nextIndex }

/-- Clamp `clock.now` up to `lastNow` so monotonic time never moves backwards. -/
@[inline] def clampClock (lastNow : Time) (clock : Clock) : Clock :=
  { clock with now := Time.max lastNow clock.now }

/-- Short display name for each layer, used in `sizes` and `status`. -/
def layerName : LayerId → String
  | .io => "io"
  | .overlay => "overlay"
  | .relayServer => "relay_server"
  | .onionRouter => "onion_router"
  | .rendezvous => "rendezvous"
  | .session => "session"
  | .messaging => "messaging"
  | .conference => "conference"
  | .group => "group"
  | .api => "api"
  | .client => "client"

/-- Prefix each reported collection name with its layer name if absent. -/
def tagSizes (id : LayerId) (items : List Size) : List Size :=
  let prefix_ := layerName id ++ "."
  items.map fun s => if s.name.startsWith prefix_ then s else { s with name := prefix_ ++ s.name }

/-- Tag collection sizes for an optional layer, returning `[]` when disabled. -/
def optionalSizes {st : Type} (id : LayerId) (sizes : st → List Size) (s : Option st) : List Size :=
  s.elim [] fun st => tagSizes id (sizes st)

/-- Format status text for an optional layer, returning `""` when disabled. -/
def optionalStatus {st : Type} (status : st → Time → String) (s : Option st) (now : Time) : String :=
  s.elim "" (status · now)

/-- Join non-empty status blocks with single newlines. -/
def joinStatus (parts : List String) : String :=
  String.intercalate "\n" (parts.filter (fun s => !s.isEmpty))

/-- True when an optional deadline has reached `now`. -/
@[inline] def isDue (deadline : Option Time) (now : Time) : Bool :=
  deadline.any (· ≤ now)

/-- Run a layer handler while attributing its logs to `id`. -/
@[inline] def runLayer {β σ ω st α ε : Type} [WireBytes β] [Primitives β σ] {below : Interface}
    (id : LayerId)
    (lower : {γ : Type} → below.Op γ → ω → StepCtx β σ → γ × ω × StepCtx β σ)
    (p : Handler β σ below ε st α) (s : st) (w : ω) (ctx : StepCtx β σ)
    (events : Array ε := #[]) : α × st × ω × StepCtx β σ × Array ε :=
  let prev := ctx.currentLayer
  let ((a, s'), w', ctx', evs) :=
    Program.run lower (p s) w { ctx with currentLayer := some id } events
  (a, s', w', { ctx' with currentLayer := prev }, evs)

/-- Run an event-free layer handler while attributing its logs to `id`. -/
@[inline] def runLayerQuiet {β σ ω st α : Type} [WireBytes β] [Primitives β σ] {below : Interface}
    (id : LayerId)
    (lower : {γ : Type} → below.Op γ → ω → StepCtx β σ → γ × ω × StepCtx β σ)
    (p : Handler β σ below Empty st α) (s : st) (w : ω) (ctx : StepCtx β σ) :
    α × st × ω × StepCtx β σ :=
  let prev := ctx.currentLayer
  let ((a, s'), w', ctx') :=
    Program.runQuiet lower (p s) w { ctx with currentLayer := some id }
  (a, s', w', { ctx' with currentLayer := prev })

/-- Record a call from `caller` to `callee` and run `layer.call`. -/
@[inline] def callLayer {β σ ω st saved γ : Type} [WireBytes β] [Primitives β σ] [HasMetrics ω]
    {above below : Interface} (caller callee : LayerId)
    (layer : Layer β σ above below st saved)
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    (op : above.Op γ) (s : st) (w : ω) (ctx : StepCtx β σ) :
    γ × st × ω × StepCtx β σ :=
  let w := HasMetrics.mapMetrics (·.recordCall caller callee) w
  runLayerQuiet callee lower (layer.call op) s w ctx

/-- Call an optional layer, or return `disabled op` without counting a call when
the layer is disabled. -/
@[inline] def callOptionalLayer {β σ ω st saved γ : Type} [WireBytes β] [Primitives β σ] [HasMetrics ω]
    {above below : Interface} (caller callee : LayerId)
    (layer : Layer β σ above below st saved)
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    (disabled : above.Op γ → γ)
    (op : above.Op γ) (s : Option st) (w : ω) (ctx : StepCtx β σ) :
    γ × Option st × ω × StepCtx β σ :=
  match s with
  | none => (disabled op, none, w, ctx)
  | some st =>
    let (res, st, w, ctx) := callLayer caller callee layer lower op st w ctx
    (res, some st, w, ctx)

/-- Deliver every event from `items` accepted by `layer.filter` in order, and
record the delivered count in `Metrics`. -/
@[inline] def feedFrom {β σ ω st saved ev : Type} [WireBytes β] [Primitives β σ] [HasMetrics ω]
    {above below : Interface} (src dst : LayerId)
    (layer : Layer β σ above below st saved)
    (lower : {γ : Type} → below.Op γ → ω → StepCtx β σ → γ × ω × StepCtx β σ)
    (lift : ev → below.Event) (items : Array ev)
    (s : st) (w : ω) (ctx : StepCtx β σ) (acc : Array above.Event) :
    st × ω × StepCtx β σ × Array above.Event :=
  let (n, s, w, ctx, acc) :=
    items.foldl (init := (0, s, w, ctx, acc)) fun (n, s, w, ctx, acc) item =>
      let bev := lift item
      if layer.filter bev then
        let ((), s, w, ctx, acc) := runLayer dst lower (layer.handleEvent bev) s w ctx acc
        (n + 1, s, w, ctx, acc)
      else (n, s, w, ctx, acc)
  let w := if n > 0 then HasMetrics.mapMetrics (·.recordEvent src dst n) w else w
  (s, w, ctx, acc)

/-- Wake `layer` when eligible (logging a warning if a deadline stays due
afterwards) and drain held events when `doDrain` and `clientWindow` allow. -/
@[inline] def wakeAndDrain {β σ ω st saved : Type} [WireBytes β] [Primitives β σ] [HasMetrics ω]
    {above below : Interface} (id : LayerId)
    (layer : Layer β σ above below st saved)
    (lower : {γ : Type} → below.Op γ → ω → StepCtx β σ → γ × ω × StepCtx β σ)
    (doHandleTimer doDrain : Bool)
    (s : st) (w : ω) (ctx : StepCtx β σ) (acc : Array above.Event) :
    st × ω × StepCtx β σ × Array above.Event :=
  let now := ctx.clock.now
  let (s, w, ctx, acc) :=
    if doHandleTimer && isDue (layer.earliest s) now then
      let w := HasMetrics.mapMetrics (·.recordWakeup id) w
      let ((), s, w, ctx, acc) := runLayer id lower layer.handleTimer s w ctx acc
      let ctx :=
        if isDue (layer.earliest s) now then
          { ctx with logs := ctx.logs.push ⟨.warn, some id, "deadline remained due after wake"⟩ }
        else ctx
      (s, w, ctx, acc)
    else (s, w, ctx, acc)
  if doDrain && layer.buffered s && ctx.clientWindow > 0 then
    let ((), s, w, ctx, acc) := runLayer id lower layer.drain s w ctx acc
    (s, w, ctx, acc)
  else (s, w, ctx, acc)

/-- Check if a layer has something to do in this step. Most packets only concern a few layers. -/
@[inline] def mustRun (hasEvents doHandleTimer : Bool) (earliest : Option Time) (now : Time)
    (mustDrain : Bool := false) : Bool :=
  hasEvents || (doHandleTimer && isDue earliest now) || mustDrain

/-- Record one outgoing `Io.Op` and count outgoing datagrams by kind. -/
def callIo {β σ : Type} [WireBytes β] (caller : LayerId) :
    {γ : Type} → Io.Op β γ → IoState β → StepCtx β σ → γ × IoState β × StepCtx β σ
  | _, op, ⟨out, metrics⟩, ctx =>
    let metrics := metrics.recordCall caller .io
    let recordOut (data : β) (m : Metrics) : Metrics :=
      match WireBytes.byteAt? data 0 with
      | some kind => m.recordDatagramOut kind (WireBytes.size data)
      | none => m
    match op with
    | .send to data => ((), ⟨out.push (.send to data), recordOut data metrics⟩, ctx)
    | .broadcast port data => ((), ⟨out.push (.broadcast port data), recordOut data metrics⟩, ctx)
    | .connect stream addr => ((), ⟨out.push (.connect stream addr), metrics⟩, ctx)
    | .write stream data => ((), ⟨out.push (.write stream data), metrics⟩, ctx)
    | .close stream => ((), ⟨out.push (.close stream), metrics⟩, ctx)

/-- Count an incoming datagram by its leading type byte. -/
def recordIncomingIo {β : Type} [WireBytes β] (ev : Io.Event β) (acc : IoState β) :
    IoState β :=
  match ev with
  | .datagram _ data =>
    match WireBytes.byteAt? data 0 with
    | some kind =>
      let ⟨out, metrics⟩ := acc
      ⟨out, metrics.recordDatagramIn kind (WireBytes.size data)⟩
    | none => acc
  | _ => acc

/-- Answer one `Overlay.Op` from `caller`. -/
def callOverlay {β σ : Type} [WireBytes β] [Primitives β σ] (caller : LayerId)
    {γ : Type} (op : Overlay.Op β γ) (overlay : Overlay.State β σ) (io : IoState β)
    (ctx : StepCtx β σ) : γ × Overlay.State β σ × IoState β × StepCtx β σ :=
  callLayer caller .overlay (Overlay.layer (β := β) (σ := σ)) (callIo .overlay)
    op overlay io ctx

/-- Answer one `RelayServer.Op` from `caller`, returning `false` when disabled. -/
def callRelayServer {β σ : Type} [WireBytes β] [Primitives β σ] (caller : LayerId)
    {γ : Type} (op : RelayServer.Op β γ) (server : Option (RelayServer.State β σ))
    (io : IoState β) (ctx : StepCtx β σ) :
    γ × Option (RelayServer.State β σ) × IoState β × StepCtx β σ :=
  callOptionalLayer caller .relayServer (RelayServer.layer (β := β) (σ := σ)) (callIo .relayServer)
    RelayServer.Op.disabled op server io ctx

/-- Lower-layer interpreter for `OnionRouter`. -/
def lowerOnionRouter {β σ : Type} [WireBytes β] [Primitives β σ] :
    {γ : Type} → (OnionRouter.Below β).Op γ → BelowOnion β σ → StepCtx β σ →
      γ × BelowOnion β σ × StepCtx β σ
  | _, .inl op, ⟨io, overlay, relayServer⟩, ctx =>
    let (res, overlay, io, ctx) := callOverlay .onionRouter (Overlay.liftNet op) overlay io ctx
    (res, ⟨io, overlay, relayServer⟩, ctx)
  | _, .inr op, ⟨io, overlay, relayServer⟩, ctx =>
    let (res, relayServer, io, ctx) := callRelayServer .onionRouter op relayServer io ctx
    (res, ⟨io, overlay, relayServer⟩, ctx)

/-- Answer one `OnionRouter.Op` from `caller`, doing nothing when disabled. -/
def callOnionRouter {β σ : Type} [WireBytes β] [Primitives β σ] (caller : LayerId)
    {γ : Type} (op : OnionRouter.Op β γ) (router : Option (OnionRouter.State β σ))
    (w : BelowOnion β σ) (ctx : StepCtx β σ) :
    γ × Option (OnionRouter.State β σ) × BelowOnion β σ × StepCtx β σ :=
  callOptionalLayer caller .onionRouter (OnionRouter.layer (β := β) (σ := σ)) lowerOnionRouter
    OnionRouter.Op.disabled op router w ctx

/-- Initialise `Overlay`, and optionally `RelayServer` and `OnionRouter`. -/
def initBase {β σ : Type} [WireBytes β] [Primitives β σ]
    (ovCfg : Overlay.Config)
    (relayServerCfg : Option RelayServer.Config)
    (onionRelayCfg : Option OnionRouter.Config)
    (nodeHandle : BoxHandle .node) (nodePub : PublicKey β .node)
    (saved : Overlay.Saved β) (io : IoState β) (ctx : StepCtx β σ) :
    Overlay.State β σ × Option (RelayServer.State β σ) × Option (OnionRouter.State β σ) ×
      IoState β × StepCtx β σ :=
  let (overlay, (), io, ctx) :=
    runLayerQuiet .overlay (callIo .overlay)
      (Overlay.init ovCfg nodeHandle nodePub saved) () io ctx
  let relayServer := relayServerCfg.map fun cfg => RelayServer.init cfg nodeHandle nodePub
  match onionRelayCfg with
  | none => (overlay, relayServer, none, io, ctx)
  | some cfg =>
    let (onr, (), ⟨io, overlay, relayServer⟩, ctx) :=
      runLayerQuiet .onionRouter lowerOnionRouter
        (OnionRouter.init cfg nodeHandle) () ⟨io, overlay, relayServer⟩ ctx
    (overlay, relayServer, some onr, io, ctx)

/-- Run `Overlay`, `RelayServer`, and `OnionRouter` for one bottom-up pass.
Returns the `Overlay` events for any higher layers in a full node. -/
def stepBase {β σ : Type} [WireBytes β] [Primitives β σ]
    (ioEvs : Array (Io.Event β)) (doHandleTimer : Bool) (doDrain : Bool)
    (overlay : Overlay.State β σ) (relayServer : Option (RelayServer.State β σ))
    (onionRouter : Option (OnionRouter.State β σ))
    (io : IoState β) (ctx : StepCtx β σ) :
    Overlay.State β σ × Option (RelayServer.State β σ) × Option (OnionRouter.State β σ) ×
      IoState β × StepCtx β σ × Array (Overlay.Event β) :=
  let io := ioEvs.foldl (fun io ev => recordIncomingIo ev io) io
  let now := ctx.clock.now
  let (overlay, io, ctx, ovEvs) :=
    if !mustRun (ioEvs.any Overlay.wantsEvent) doHandleTimer (Overlay.earliest overlay) now then
      (overlay, io, ctx, #[])
    else
      let ovLayer := Overlay.layer (β := β) (σ := σ)
      let (overlay, io, ctx, ovEvs) :=
        feedFrom .io .overlay ovLayer (callIo .overlay) id ioEvs overlay io ctx #[]
      wakeAndDrain .overlay ovLayer (callIo .overlay) doHandleTimer doDrain overlay io ctx ovEvs
  let (relayServer, io, ctx, rsEvs) :=
    match relayServer with
    | none => (none, io, ctx, #[])
    | some rs =>
      let rsLayer := RelayServer.layer (β := β) (σ := σ)
      let (rs, io, ctx, evs) :=
        feedFrom .io .relayServer rsLayer (callIo .relayServer) id ioEvs rs io ctx #[]
      let (rs, io, ctx, evs) :=
        wakeAndDrain .relayServer rsLayer (callIo .relayServer) doHandleTimer doDrain rs io ctx evs
      (some rs, io, ctx, evs)
  let (overlay, relayServer, onionRouter, io, ctx) :=
    match onionRouter with
    | none => (overlay, relayServer, none, io, ctx)
    | some onr =>
      -- It has no timers.
      if rsEvs.isEmpty && !ovEvs.any (OnionRouter.wantsEvent <| .inl ·) then
        (overlay, relayServer, some onr, io, ctx)
      else
      let onLayer := OnionRouter.layer (β := β) (σ := σ)
      let w : BelowOnion β σ := ⟨io, overlay, relayServer⟩
      let (onr, w, ctx, evs) :=
        feedFrom .overlay .onionRouter onLayer lowerOnionRouter Sum.inl ovEvs onr w ctx #[]
      let (onr, w, ctx, evs) :=
        feedFrom .relayServer .onionRouter onLayer lowerOnionRouter Sum.inr rsEvs onr w ctx evs
      let (onr, ⟨io, overlay, relayServer⟩, ctx, _) :=
        wakeAndDrain .onionRouter onLayer lowerOnionRouter doHandleTimer doDrain onr w ctx evs
      (overlay, relayServer, some onr, io, ctx)
  (overlay, relayServer, onionRouter, io, ctx, ovEvs)

/-- Stop `OnionRouter`, `RelayServer`, and `Overlay` in top-down order. -/
def stopBase {β σ : Type} [WireBytes β] [Primitives β σ]
    (overlay : Overlay.State β σ) (relayServer : Option (RelayServer.State β σ))
    (onionRouter : Option (OnionRouter.State β σ))
    (io : IoState β) (ctx : StepCtx β σ) :
    Overlay.State β σ × Option (RelayServer.State β σ) × Option (OnionRouter.State β σ) ×
      IoState β × StepCtx β σ :=
  let (overlay, relayServer, onionRouter, io, ctx) :=
    match onionRouter with
    | none => (overlay, relayServer, none, io, ctx)
    | some onr =>
      let onLayer := OnionRouter.layer (β := β) (σ := σ)
      let ((), onr, ⟨io, overlay, relayServer⟩, ctx) :=
        runLayerQuiet .onionRouter lowerOnionRouter onLayer.stop onr
          ⟨io, overlay, relayServer⟩ ctx
      (overlay, relayServer, some onr, io, ctx)
  let (relayServer, io, ctx) :=
    match relayServer with
    | none => (none, io, ctx)
    | some rs =>
      let rsLayer := RelayServer.layer (β := β) (σ := σ)
      let ((), rs, io, ctx) :=
        runLayerQuiet .relayServer (callIo .relayServer) rsLayer.stop rs io ctx
      (some rs, io, ctx)
  let ovLayer := Overlay.layer (β := β) (σ := σ)
  let ((), overlay, io, ctx) :=
    runLayerQuiet .overlay (callIo .overlay) ovLayer.stop overlay io ctx
  (overlay, relayServer, onionRouter, io, ctx)

/-- Collection sizes for the shared key ring. -/
def keyRingSizes {β σ : Type} [WireBytes β] (keys : KeyRing β σ) : List Size :=
  [ ⟨"keyring.cache", keys.cacheSize, some maxSharedCache, none⟩
  , ⟨"keyring.box_keys", keys.boxCount, none, none⟩
  , ⟨"keyring.sign_keys", keys.signCount, none, none⟩ ]

/-- Soonest latest deadline across `Overlay`, `RelayServer`, and `OnionRouter`. -/
def baseWake {β σ : Type} [WireBytes β] [Primitives β σ]
    (overlay : Overlay.State β σ) (relayServer : Option (RelayServer.State β σ))
    (onionRouter : Option (OnionRouter.State β σ)) : Option Time :=
  let rs := relayServer.bind (RelayServer.layer (β := β) (σ := σ)).latest
  let onr := onionRouter.bind (OnionRouter.layer (β := β) (σ := σ)).latest
  Time.earliest (Overlay.latest overlay) (Time.earliest rs onr)

/-- Collection sizes across the key ring and the active base layers. -/
def baseSizes {β σ : Type} [WireBytes β] [Primitives β σ]
    (keys : KeyRing β σ) (overlay : Overlay.State β σ)
    (relayServer : Option (RelayServer.State β σ))
    (onionRouter : Option (OnionRouter.State β σ)) : List Size :=
  keyRingSizes keys
    ++ tagSizes .overlay ((Overlay.layer (β := β) (σ := σ)).sizes overlay)
    ++ optionalSizes .relayServer (RelayServer.layer (β := β) (σ := σ)).sizes relayServer
    ++ optionalSizes .onionRouter (OnionRouter.layer (β := β) (σ := σ)).sizes onionRouter

/-- Inner packet counts reported by the active base layers. -/
def baseCounts {β σ : Type} [WireBytes β] [Primitives β σ]
    (overlay : Overlay.State β σ) (relayServer : Option (RelayServer.State β σ))
    (onionRouter : Option (OnionRouter.State β σ)) : List (LayerId × PacketCounts) :=
  [(.overlay, (Overlay.layer (β := β) (σ := σ)).counts overlay)]
    ++ relayServer.toList.map ((.relayServer, (RelayServer.layer (β := β) (σ := σ)).counts ·))
    ++ onionRouter.toList.map ((.onionRouter, (OnionRouter.layer (β := β) (σ := σ)).counts ·))

/-- Status blocks for the base layers, with empty strings for disabled ones. -/
def baseStatus {β σ : Type} [WireBytes β] [Primitives β σ]
    (overlay : Overlay.State β σ) (relayServer : Option (RelayServer.State β σ))
    (onionRouter : Option (OnionRouter.State β σ)) (now : Time) : List String :=
  [ (Overlay.layer (β := β) (σ := σ)).status overlay now
  , optionalStatus (RelayServer.layer (β := β) (σ := σ)).status relayServer now
  , optionalStatus (OnionRouter.layer (β := β) (σ := σ)).status onionRouter now ]

/-- Standalone bootstrap node containing only the first four layers. -/
structure Bootstrap (β σ : Type) [WireBytes β] where
  private mk ::
  private nodeHandle : BoxHandle .node
  nodePublic : PublicKey β .node
  keys : KeyRing β σ
  private overlay : Overlay.State β σ
  private relayServer : Option (RelayServer.State β σ)
  private onionRouter : Option (OnionRouter.State β σ)
  private entropyIndex : Nat := 0
  /-- Latest monotonic timestamp observed by this node. -/
  lastNow : Time := ⟨0⟩
  metrics : Metrics := {}

namespace Bootstrap

/-- Startup configuration for a bootstrap node. -/
structure Options where
  udp : Bool := true
  ipv6 : Bool := true
  lan : Bool := false
  relayServer : Bool := false
  onionRouter : Bool := true
  overlay : Overlay.Config := {}
  relayServerCfg : RelayServer.Config := {}
  onionRelayCfg : OnionRouter.Config := {}

/-- Inputs accepted by a bootstrap node. -/
inductive Input (β : Type) [WireBytes β] where
  /-- Several events in one step share the work for the timers. -/
  | io (events : Array (Io.Event β))
  | wakeUp
  deriving DecidableEq

/-- Outputs produced by one bootstrap node step. -/
structure StepOut (β : Type) where
  io : Array (Io.Out β) := #[]
  logs : Array Log := #[]
  deriving DecidableEq

section Ops

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Start a bootstrap node with an optional saved node ID and overlay state. -/
@[nospecialize] def start (opts : Options) (clock : Clock) (entropy : Entropy β σ)
    (nodeId : Option (SecretKey σ .node) := none) (saved : Overlay.Saved β := {}) :
    Bootstrap β σ × Array (Io.Out β) × Array Log :=
  let (nodeSec, entropy) := match nodeId with
    | some k => (k, entropy)
    | none => entropy.secretKey (role := .node)
  let (nodeHandle, nodePub, keys) := KeyRing.empty.insertBox .node nodeSec
  let clock := clampClock ⟨0⟩ clock
  let ctx : StepCtx β σ := { clock, entropy, keys }
  let ovCfg : Overlay.Config :=
    { opts.overlay with udp := opts.udp, ipv6 := opts.ipv6, lan := opts.lan, hasNodeEndpoint := false }
  let rsCfg := if opts.relayServer then some opts.relayServerCfg else none
  let onCfg := if opts.onionRouter then some { opts.onionRelayCfg with lan := opts.lan } else none
  let (overlay, relayServer, onionRouter, io, ctx) :=
    initBase ovCfg rsCfg onCfg nodeHandle nodePub saved {} ctx
  let node : Bootstrap β σ :=
    ⟨nodeHandle, nodePub, ctx.keys, overlay, relayServer, onionRouter, ctx.entropy.index,
      clock.now, io.metrics⟩
  (node, io.out, ctx.logs)

/-- Advance the bootstrap node by one input. -/
@[nospecialize] def step (b : Bootstrap β σ) (clock : Clock) (entropy : Entropy β σ) (input : Input β) :
    Bootstrap β σ × StepOut β :=
  let ⟨nodeHandle, nodePub, keys, overlay, relayServer, onionRouter, entropyIndex, lastNow,
      metrics⟩ := b
  let clock := clampClock lastNow clock
  let ctx : StepCtx β σ := { clock, entropy := advanceEntropy entropy entropyIndex, keys }
  let (ioEvs, doHandleTimer) := match input with
    | .io events => (events, false)
    | .wakeUp => (#[], true)
  let (overlay, relayServer, onionRouter, io, ctx, _) :=
    stepBase ioEvs doHandleTimer false overlay relayServer onionRouter ⟨#[], metrics⟩ ctx
  (⟨nodeHandle, nodePub, ctx.keys, overlay, relayServer, onionRouter, ctx.entropy.index,
      clock.now, io.metrics⟩,
    ⟨io.out, ctx.logs⟩)

/-- Shut down the bootstrap node without waiting for replies. -/
@[nospecialize] def stop (b : Bootstrap β σ) (clock : Clock) (entropy : Entropy β σ) :
    Bootstrap β σ × StepOut β :=
  let ⟨nodeHandle, nodePub, keys, overlay, relayServer, onionRouter, entropyIndex, lastNow,
      metrics⟩ := b
  let clock := clampClock lastNow clock
  let ctx : StepCtx β σ := { clock, entropy := advanceEntropy entropy entropyIndex, keys }
  let (overlay, relayServer, onionRouter, io, ctx) :=
    stopBase overlay relayServer onionRouter ⟨#[], metrics⟩ ctx
  (⟨nodeHandle, nodePub, ctx.keys, overlay, relayServer, onionRouter, ctx.entropy.index,
      clock.now, io.metrics⟩,
    ⟨io.out, ctx.logs⟩)

/-- Soonest latest deadline across active layers. -/
@[nospecialize] def latest (b : Bootstrap β σ) : Option Time :=
  baseWake b.overlay b.relayServer b.onionRouter

/-- Export the overlay saved state. -/
@[nospecialize] def save (b : Bootstrap β σ) (unix : UnixTime) : Overlay.Saved β :=
  (Overlay.layer (β := β) (σ := σ)).save b.overlay unix

@[nospecialize] def routingTableSize (b : Bootstrap β σ) : Nat :=
  Overlay.routingTableSize b.overlay

@[nospecialize] def announceCount (b : Bootstrap β σ) : Nat :=
  b.onionRouter.elim 0 OnionRouter.announceCount

@[nospecialize] def clientCount (b : Bootstrap β σ) : Nat :=
  b.relayServer.elim 0 RelayServer.clientCount

@[nospecialize] def sizes (b : Bootstrap β σ) : List Size :=
  baseSizes b.keys b.overlay b.relayServer b.onionRouter

/-- Inner packet counts reported by active layers. -/
@[nospecialize] def layerCounts (b : Bootstrap β σ) : List (LayerId × PacketCounts) :=
  baseCounts b.overlay b.relayServer b.onionRouter

@[nospecialize] def status (b : Bootstrap β σ) (now : Time) : String :=
  joinStatus (baseStatus b.overlay b.relayServer b.onionRouter now)

end Ops

end Bootstrap

end Tox.Node
