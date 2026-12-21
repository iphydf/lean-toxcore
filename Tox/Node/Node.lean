import Tox.Api.Layer
import Tox.Conference.Layer
import Tox.Group.Layer
import Tox.Messaging.Layer
import Tox.Node.Bootstrap
import Tox.Session.Layer
import Tox.Rendezvous.Layer

/-!
The full Tox node: the layer table as code.

Calls travel strictly downwards and return no events. Events propagate strictly
upwards in a single loop-free pass, lowest target layer first, and for each
target layer in ascending source-layer order. Every helper destructures its
state record so active layer states keep reference count 1.
-/

namespace Tox

open Crypto Framework Net Wire

/-- Full Tox node wiring all ten layers together. -/
structure Node (β σ : Type) [WireBytes β] where
  private mk ::
  private idHandle : BoxHandle .identity
  private nodeHandle : BoxHandle .node
  identityPublic : PublicKey β .identity
  nodePublic : PublicKey β .node
  keys : KeyRing β σ
  /-- Number of events the client can still take. Urgent events can push the
  number below zero. `Input.clientTook` credits raise the number again. -/
  clientWindow : Int
  /-- Immediate wake scheduled when an in-step window reservation ran out on
  packets that produced fewer client events than reserved. -/
  private drainAt : Option Time := none
  private entropyIndex : Nat := 0
  /-- Latest monotonic timestamp observed by this node. -/
  lastNow : Time := ⟨0⟩
  private overlay : Overlay.State β σ
  private relayServer : Option (RelayServer.State β σ)
  private onionRouter : Option (OnionRouter.State β σ)
  private rendezvous : Rendezvous.State β σ
  private session : Session.State β σ
  private messaging : Messaging.State β
  private conference : Option (Conference.State β)
  private group : Option (Group.State β σ)
  private api : Api.State
  private disabledConference : Conference.Saved β
  private disabledGroup : Group.Saved β
  private others : Array (UInt16 × ByteArray)
  private unreadGroupSection : Option ByteArray
  metrics : Metrics := {}

namespace Node

/-- Startup options for a full node. -/
structure Options where
  udp : Bool := true
  ipv6 : Bool := true
  lan : Bool := false
  relayServer : Bool := false
  onionRouter : Bool := true
  conferences : Bool := true
  groups : Bool := true
  handshakeMode : Session.HandshakeMode := .preferNoise
  initialClientWindow : Nat := 1_000_000
  overlay : Overlay.Config := {}
  relayServerCfg : RelayServer.Config := {}
  onionRelayCfg : OnionRouter.Config := {}
  rendezvous : Rendezvous.Config := {}
  session : Session.Config := {}
  group : Group.Config := {}

/-- Combined saved state across all layers, plus preserved unknown sections. -/
structure Saved (β : Type) [WireBytes β] where
  overlay : Overlay.Saved β := {}
  rendezvous : Rendezvous.Saved β := {}
  messaging : Option (Messaging.Saved β) := none
  conference : Conference.Saved β := {}
  group : Group.Saved β := {}
  others : Array (UInt16 × ByteArray) := #[]
  unreadGroupSection : Option ByteArray := none

/-- Non-call inputs accepted by `Node.step`. -/
inductive Input (β : Type) [WireBytes β] where
  /-- Several events in one step share the work for the timers and for the client. -/
  | io (events : Array (Io.Event β))
  | wakeUp
  | clientTook (taken : Nat)
  deriving DecidableEq

/-- Outputs produced by one node step, call, or stop. -/
structure StepOut (β : Type) [WireBytes β] where
  io : Array (Io.Out β) := #[]
  events : Array (Api.Event β) := #[]
  logs : Array Log := #[]
  deriving DecidableEq

private structure UpToOverlay (β σ : Type) [WireBytes β] where
  io : IoState β
  overlay : Overlay.State β σ

private structure UpToRendezvous (β σ : Type) [WireBytes β] where
  io : IoState β
  overlay : Overlay.State β σ
  rendezvous : Rendezvous.State β σ

private structure UpToSession (β σ : Type) [WireBytes β] where
  io : IoState β
  overlay : Overlay.State β σ
  rendezvous : Rendezvous.State β σ
  session : Session.State β σ

private structure UpToMessaging (β σ : Type) [WireBytes β] where
  io : IoState β
  overlay : Overlay.State β σ
  rendezvous : Rendezvous.State β σ
  session : Session.State β σ
  messaging : Messaging.State β

private structure UpToGroup (β σ : Type) [WireBytes β] where
  base : UpToMessaging β σ
  relayServer : Option (RelayServer.State β σ)
  onionRouter : Option (OnionRouter.State β σ)

private structure UpToUpper (β σ : Type) [WireBytes β] where
  base : UpToMessaging β σ
  relayServer : Option (RelayServer.State β σ)
  onionRouter : Option (OnionRouter.State β σ)
  conference : Option (Conference.State β)
  group : Option (Group.State β σ)

private instance [WireBytes β] : HasMetrics (UpToOverlay β σ) where
  mapMetrics f | ⟨io, ov⟩ => ⟨HasMetrics.mapMetrics f io, ov⟩

private instance [WireBytes β] : HasMetrics (UpToRendezvous β σ) where
  mapMetrics f | ⟨io, ov, rv⟩ => ⟨HasMetrics.mapMetrics f io, ov, rv⟩

private instance [WireBytes β] : HasMetrics (UpToSession β σ) where
  mapMetrics f | ⟨io, ov, rv, pr⟩ => ⟨HasMetrics.mapMetrics f io, ov, rv, pr⟩

private instance [WireBytes β] : HasMetrics (UpToMessaging β σ) where
  mapMetrics f | ⟨io, ov, rv, pr, ms⟩ => ⟨HasMetrics.mapMetrics f io, ov, rv, pr, ms⟩

private instance [WireBytes β] : HasMetrics (UpToGroup β σ) where
  mapMetrics f | ⟨base, rs, onr⟩ => ⟨HasMetrics.mapMetrics f base, rs, onr⟩

private instance [WireBytes β] : HasMetrics (UpToUpper β σ) where
  mapMetrics f | ⟨base, rs, onr, cf, gr⟩ => ⟨HasMetrics.mapMetrics f base, rs, onr, cf, gr⟩

section Wiring

variable {β σ : Type} [WireBytes β] [Primitives β σ]

private def lowerRendezvous :
    {γ : Type} → (Overlay.netInterface β).Op γ → UpToOverlay β σ → StepCtx β σ →
      γ × UpToOverlay β σ × StepCtx β σ
  | _, op, ⟨io, overlay⟩, ctx =>
    let (res, overlay, io, ctx) := callOverlay .rendezvous (Overlay.liftNet op) overlay io ctx
    (res, ⟨io, overlay⟩, ctx)

private def callRendezvous (caller : LayerId) {γ : Type} (op : Rendezvous.Op β γ)
    (rendezvous : Rendezvous.State β σ) (overlay : Overlay.State β σ) (io : IoState β)
    (ctx : StepCtx β σ) :
    γ × Rendezvous.State β σ × Overlay.State β σ × IoState β × StepCtx β σ :=
  let (res, rendezvous, ⟨io, overlay⟩, ctx) :=
    callLayer caller .rendezvous (Rendezvous.layer (β := β) (σ := σ)) lowerRendezvous
      op rendezvous (UpToOverlay.mk io overlay) ctx
  (res, rendezvous, overlay, io, ctx)

private def lowerSession :
    {γ : Type} → (Session.Below β).Op γ → UpToRendezvous β σ → StepCtx β σ →
      γ × UpToRendezvous β σ × StepCtx β σ
  | _, .inl op, ⟨io, overlay, rendezvous⟩, ctx =>
    let (res, overlay, io, ctx) := callOverlay .session (Overlay.liftNode op) overlay io ctx
    (res, ⟨io, overlay, rendezvous⟩, ctx)
  | _, .inr op, ⟨io, overlay, rendezvous⟩, ctx =>
    let (res, rendezvous, overlay, io, ctx) :=
      callRendezvous .session op rendezvous overlay io ctx
    (res, ⟨io, overlay, rendezvous⟩, ctx)

private def callSession (caller : LayerId) {γ : Type} (op : Session.Op β γ)
    (session : Session.State β σ) (w : UpToRendezvous β σ) (ctx : StepCtx β σ) :
    γ × Session.State β σ × UpToRendezvous β σ × StepCtx β σ :=
  callLayer caller .session (Session.layer (β := β) (σ := σ)) lowerSession op session w ctx

private def lowerMessaging :
    {γ : Type} → (Session.interface β).Op γ → UpToSession β σ → StepCtx β σ →
      γ × UpToSession β σ × StepCtx β σ
  | _, op, ⟨io, overlay, rendezvous, session⟩, ctx =>
    let (res, session, ⟨io, overlay, rendezvous⟩, ctx) :=
      callSession .messaging op session ⟨io, overlay, rendezvous⟩ ctx
    (res, ⟨io, overlay, rendezvous, session⟩, ctx)

private def callMessagingLayer (caller : LayerId) {γ : Type} (op : Messaging.Op β γ)
    (messaging : Messaging.State β) (w : UpToSession β σ) (ctx : StepCtx β σ) :
    γ × Messaging.State β × UpToSession β σ × StepCtx β σ :=
  callLayer caller .messaging (Messaging.layer (β := β) (σ := σ)) lowerMessaging
    op messaging w ctx

private def lowerConference :
    {γ : Type} → (Conference.Below β).Op γ → UpToMessaging β σ → StepCtx β σ →
      γ × UpToMessaging β σ × StepCtx β σ
  | _, .inl op, ⟨io, overlay, rendezvous, session, messaging⟩, ctx =>
    let (res, session, ⟨io, overlay, rendezvous⟩, ctx) :=
      callSession .conference op session ⟨io, overlay, rendezvous⟩ ctx
    (res, ⟨io, overlay, rendezvous, session, messaging⟩, ctx)
  | _, .inr op, ⟨io, overlay, rendezvous, session, messaging⟩, ctx =>
    let (res, messaging, ⟨io, overlay, rendezvous, session⟩, ctx) :=
      callMessagingLayer .conference (.inr op) messaging ⟨io, overlay, rendezvous, session⟩ ctx
    (res, ⟨io, overlay, rendezvous, session, messaging⟩, ctx)

private def lowerGroup :
    {γ : Type} → (Group.Below β).Op γ → UpToGroup β σ → StepCtx β σ →
      γ × UpToGroup β σ × StepCtx β σ
  | _, .inl op, ⟨⟨io, overlay, rendezvous, session, messaging⟩, relayServer, onionRouter⟩, ctx =>
    let (res, overlay, io, ctx) := callOverlay .group (Overlay.liftMember op) overlay io ctx
    (res, ⟨⟨io, overlay, rendezvous, session, messaging⟩, relayServer, onionRouter⟩, ctx)
  | _, .inr (.inl op), ⟨⟨io, overlay, rendezvous, session, messaging⟩, relayServer, onionRouter⟩, ctx =>
    let (res, onionRouter, ⟨io, overlay, relayServer⟩, ctx) :=
      callOnionRouter .group op onionRouter ⟨io, overlay, relayServer⟩ ctx
    (res, ⟨⟨io, overlay, rendezvous, session, messaging⟩, relayServer, onionRouter⟩, ctx)
  | _, .inr (.inr (.inl op)), ⟨⟨io, overlay, rendezvous, session, messaging⟩, relayServer, onionRouter⟩, ctx =>
    let (res, rendezvous, overlay, io, ctx) :=
      callRendezvous .group op rendezvous overlay io ctx
    (res, ⟨⟨io, overlay, rendezvous, session, messaging⟩, relayServer, onionRouter⟩, ctx)
  | _, .inr (.inr (.inr op)), ⟨⟨io, overlay, rendezvous, session, messaging⟩, relayServer, onionRouter⟩, ctx =>
    let (res, messaging, ⟨io, overlay, rendezvous, session⟩, ctx) :=
      callMessagingLayer .group (.inr op) messaging ⟨io, overlay, rendezvous, session⟩ ctx
    (res, ⟨⟨io, overlay, rendezvous, session, messaging⟩, relayServer, onionRouter⟩, ctx)

private def lowerApi :
    {γ : Type} → (Api.Below β).Op γ → UpToUpper β σ → StepCtx β σ →
      γ × UpToUpper β σ × StepCtx β σ
  | _, .inl op, ⟨⟨io, overlay, rendezvous, session, messaging⟩, relayServer, onionRouter, conference, group⟩, ctx =>
    let (res, messaging, ⟨io, overlay, rendezvous, session⟩, ctx) :=
      callMessagingLayer .api op messaging ⟨io, overlay, rendezvous, session⟩ ctx
    (res, ⟨⟨io, overlay, rendezvous, session, messaging⟩, relayServer, onionRouter, conference, group⟩, ctx)
  | _, .inr (.inl op), ⟨base, relayServer, onionRouter, conference, group⟩, ctx =>
    let (res, conference, base, ctx) :=
      callOptionalLayer .api .conference (Conference.layer (β := β) (σ := σ)) lowerConference
        Conference.Op.disabled op conference base ctx
    (res, ⟨base, relayServer, onionRouter, conference, group⟩, ctx)
  | _, .inr (.inr op), ⟨base, relayServer, onionRouter, conference, group⟩, ctx =>
    let (res, group, ⟨base, relayServer, onionRouter⟩, ctx) :=
      callOptionalLayer .api .group (Group.layer (β := β) (σ := σ)) lowerGroup
        Group.Op.disabled op group ⟨base, relayServer, onionRouter⟩ ctx
    (res, ⟨base, relayServer, onionRouter, conference, group⟩, ctx)

/-- Start a full node.

Identity key, nospam, and node ID are drawn first (when omitted) in that
exact order, before any optional layer runs. This keeps seeded keys identical
regardless of which optional layers are enabled. -/
@[nospecialize] def start (opts : Options) (clock : Clock) (entropy : Entropy β σ)
    (identityKey : Option (SecretKey σ .identity) := none)
    (nospam : Option Messaging.Nospam := none)
    (nodeId : Option (SecretKey σ .node) := none)
    (saved : Saved β := {}) (keys : KeyRing β σ := .empty) :
    Node β σ × Array (Io.Out β) × Array Log :=
  let (idSec, entropy) := match identityKey with
    | some k => (k, entropy)
    | none => entropy.secretKey (role := .identity)
  let (msgSaved, entropy) := Messaging.Saved.orFresh saved.messaging nospam entropy
  let (nodeSec, entropy) := match nodeId with
    | some k => (k, entropy)
    | none => entropy.secretKey (role := .node)
  let (idHandle, idPub, keys) := keys.insertBox .identity idSec
  let (nodeHandle, nodePub, keys) := keys.insertBox .node nodeSec
  let clock := clampClock ⟨0⟩ clock
  let ctx : StepCtx β σ := { clock, entropy, keys, clientWindow := opts.initialClientWindow }
  let ovCfg : Overlay.Config :=
    { opts.overlay with udp := opts.udp, ipv6 := opts.ipv6, lan := opts.lan, hasNodeEndpoint := true }
  let rsCfg := if opts.relayServer then some opts.relayServerCfg else none
  let onCfg := if opts.onionRouter then some { opts.onionRelayCfg with lan := opts.lan } else none
  let (overlay, relayServer, onionRouter, io, ctx) :=
    initBase ovCfg rsCfg onCfg nodeHandle nodePub saved.overlay {} ctx
  let rvCfg : Rendezvous.Config := { opts.rendezvous with ipv6 := opts.ipv6 }
  let (rendezvous, (), ⟨io, overlay⟩, ctx) :=
    runLayerQuiet .rendezvous lowerRendezvous
      (Rendezvous.init rvCfg nodeHandle nodePub idHandle idPub saved.rendezvous)
      () (UpToOverlay.mk io overlay) ctx
  let peerCfg : Session.Config :=
    { opts.session with handshakeMode := opts.handshakeMode, udp := opts.udp }
  let (session, (), ⟨io, overlay, rendezvous⟩, ctx) :=
    runLayerQuiet .session lowerSession
      (Session.init peerCfg Overlay.nodeEndpointId nodeHandle nodePub idHandle idPub)
      () ⟨io, overlay, rendezvous⟩ ctx
  let (messaging, (), ⟨io, overlay, rendezvous, session⟩, ctx) :=
    runLayerQuiet .messaging lowerMessaging
      (Messaging.init idPub nodePub msgSaved) () (UpToSession.mk io overlay rendezvous session) ctx
  let base : UpToMessaging β σ := ⟨io, overlay, rendezvous, session, messaging⟩
  let (conference, disabledConference, base, ctx) :=
    if opts.conferences then
      let (conf, (), base, ctx) :=
        runLayerQuiet .conference lowerConference
          (Conference.init idPub nodePub msgSaved.name saved.conference) () base ctx
      (some conf, ({} : Conference.Saved β), base, ctx)
    else (none, saved.conference, base, ctx)
  let (group, disabledGroup, ⟨base, relayServer, onionRouter⟩, ctx) :=
    if opts.groups then
      let grpCfg : Group.Config := { opts.group with udp := opts.udp, lan := opts.lan }
      let (grp, (), wGrp, ctx) :=
        runLayerQuiet .group lowerGroup (Group.init grpCfg saved.group) ()
          ⟨base, relayServer, onionRouter⟩ ctx
      (some grp, ({} : Group.Saved β), wGrp, ctx)
    else (none, saved.group, ⟨base, relayServer, onionRouter⟩, ctx)
  let ⟨io, overlay, rendezvous, session, messaging⟩ := base
  let node : Node β σ :=
    ⟨idHandle, nodeHandle, idPub, nodePub, ctx.keys, opts.initialClientWindow, none,
      ctx.entropy.index, clock.now,
      overlay, relayServer, onionRouter, rendezvous, session, messaging,
      conference, group, {}, disabledConference, disabledGroup,
      saved.others, saved.unreadGroupSection, io.metrics⟩
  (node, io.out, ctx.logs)

/-- Execute one client operation on the `Api` interface. -/
@[nospecialize] def call (n : Node β σ) (clock : Clock) (entropy : Entropy β σ) {α : Type} (op : Api.Op β α) :
    α × Node β σ × StepOut β :=
  let ⟨idHandle, nodeHandle, idPub, nodePub, keys, clientWindow, drainAt, entropyIndex,
      lastNow, overlay, relayServer, onionRouter, rendezvous, session, messaging,
      conference, group, api, disabledConf, disabledGrp, others, unreadGrp, metrics⟩ := n
  let clock := clampClock lastNow clock
  let ctx : StepCtx β σ :=
    { clock, entropy := advanceEntropy entropy entropyIndex, keys,
      clientWindow := clientWindow.toNat }
  let w : UpToUpper β σ :=
    ⟨⟨⟨#[], metrics⟩, overlay, rendezvous, session, messaging⟩, relayServer, onionRouter, conference, group⟩
  let (res, api, ⟨⟨io, overlay, rendezvous, session, messaging⟩, relayServer, onionRouter, conference, group⟩, ctx) :=
    callLayer .client .api (Api.layer β σ) lowerApi op api w ctx
  let n' : Node β σ :=
    ⟨idHandle, nodeHandle, idPub, nodePub, ctx.keys, clientWindow, drainAt,
      ctx.entropy.index, clock.now,
      overlay, relayServer, onionRouter, rendezvous, session, messaging,
      conference, group, api, disabledConf, disabledGrp, others, unreadGrp, io.metrics⟩
  (res, n', ⟨io.out, #[], ctx.logs⟩)

@[nospecialize] def callMessaging (n : Node β σ) (clock : Clock) (entropy : Entropy β σ) {α : Type}
    (op : Messaging.ClientOp β α) : α × Node β σ × StepOut β :=
  n.call clock entropy (.inl op)

@[nospecialize] def callConference (n : Node β σ) (clock : Clock) (entropy : Entropy β σ) {α : Type}
    (op : Conference.ClientOp β α) : α × Node β σ × StepOut β :=
  n.call clock entropy (.inr (.inl op))

@[nospecialize] def callGroup (n : Node β σ) (clock : Clock) (entropy : Entropy β σ) {α : Type}
    (op : Group.Op β α) : α × Node β σ × StepOut β :=
  n.call clock entropy (.inr (.inr op))

/-- True when any active layer is holding events back for `clientWindow`. -/
@[nospecialize] def buffered (n : Node β σ) : Bool :=
  Session.isHolding n.session || Messaging.isHolding n.messaging || n.group.any Group.isHolding

/-- Soonest latest deadline across all active layers. -/
@[nospecialize] def latest (n : Node β σ) : Option Time :=
  [ n.drainAt
  , baseWake n.overlay n.relayServer n.onionRouter
  , Rendezvous.latest n.rendezvous
  , Session.latest n.session
  , Messaging.latest n.messaging
  , n.conference.bind Conference.latest
  , n.group.bind Group.latest
  ].foldl Time.earliest none

@[nospecialize] private def stepOnce (n : Node β σ) (clock : Clock) (entropy : Entropy β σ)
    (input : Input β) : Node β σ × StepOut β :=
  let ⟨idHandle, nodeHandle, idPub, nodePub, keys, clientWindow, drainAt, entropyIndex,
      lastNow, overlay, relayServer, onionRouter, rendezvous, session, messaging,
      conference, group, api, disabledConf, disabledGrp, others, unreadGrp, metrics⟩ := n
  let clock := clampClock lastNow clock
  let (ioEvs, doHandleTimer, doDrain, startWindow) := match input with
    | .io events => (events, false, false, clientWindow)
    | .wakeUp => (#[], true, drainAt.isSome && clientWindow > 0, clientWindow)
    | .clientTook taken => (#[], false, true, clientWindow + taken)
  let ctx : StepCtx β σ :=
    { clock, entropy := advanceEntropy entropy entropyIndex, keys,
      clientWindow := startWindow.toNat }
  -- 1-3. Overlay, RelayServer, OnionRouter.
  let (overlay, relayServer, onionRouter, io, ctx, ovEvs) :=
    stepBase ioEvs doHandleTimer doDrain overlay relayServer onionRouter ⟨#[], metrics⟩ ctx
  let now := clock.now
  -- 4. Rendezvous (on Overlay).
  let (rendezvous, io, overlay, ctx, rvEvs) :=
    if !mustRun (ovEvs.any Rendezvous.wantsEvent) doHandleTimer
        (Rendezvous.earliest rendezvous) now then
      (rendezvous, io, overlay, ctx, #[])
    else
      let rvLayer := Rendezvous.layer (β := β) (σ := σ)
      let (rendezvous, w, ctx, rvEvs) :=
        feedFrom .overlay .rendezvous rvLayer lowerRendezvous id ovEvs
          rendezvous (UpToOverlay.mk io overlay) ctx #[]
      let (rendezvous, ⟨io, overlay⟩, ctx, rvEvs) :=
        wakeAndDrain .rendezvous rvLayer lowerRendezvous doHandleTimer doDrain
          rendezvous w ctx rvEvs
      (rendezvous, io, overlay, ctx, rvEvs)
  -- 5. Session (on Overlay, Rendezvous).
  let hasEvents := ovEvs.any (Session.wantsEvent <| .inl ·)
    || rvEvs.any (Session.wantsEvent <| .inr ·)
  let (session, io, overlay, rendezvous, ctx, seEvs) :=
    if !mustRun hasEvents doHandleTimer (Session.earliest session) now
        (doDrain && Session.isHolding session) then
      (session, io, overlay, rendezvous, ctx, #[])
    else
      let seLayer := Session.layer (β := β) (σ := σ)
      let (session, w, ctx, seEvs) :=
        feedFrom .overlay .session seLayer lowerSession Sum.inl ovEvs
          session (UpToRendezvous.mk io overlay rendezvous) ctx #[]
      let (session, w, ctx, seEvs) :=
        feedFrom .rendezvous .session seLayer lowerSession Sum.inr rvEvs session w ctx seEvs
      let (session, ⟨io, overlay, rendezvous⟩, ctx, seEvs) :=
        wakeAndDrain .session seLayer lowerSession doHandleTimer doDrain session w ctx seEvs
      (session, io, overlay, rendezvous, ctx, seEvs)
  -- 6. Messaging (on Session).
  let base := UpToSession.mk io overlay rendezvous session
  let (messaging, base, ctx, msEvs) :=
    if !mustRun (seEvs.any Messaging.wantsEvent) doHandleTimer (Messaging.earliest messaging) now
        (doDrain && Messaging.isHolding messaging) then
      (messaging, base, ctx, #[])
    else
      let msLayer := Messaging.layer (β := β) (σ := σ)
      let (messaging, w, ctx, msEvs) :=
        feedFrom .session .messaging msLayer lowerMessaging id seEvs messaging base ctx #[]
      wakeAndDrain .messaging msLayer lowerMessaging doHandleTimer doDrain messaging w ctx msEvs
  let ⟨io, overlay, rendezvous, session⟩ := base
  let base : UpToMessaging β σ := ⟨io, overlay, rendezvous, session, messaging⟩
  -- 7. Conference (on Session, Messaging).
  let (conference, base, ctx, cfEvs) :=
    match conference with
    | none => (none, base, ctx, #[])
    | some conf =>
      let hasEvents := seEvs.any (Conference.wantsEvent <| .inl ·)
        || msEvs.any (Conference.wantsEvent <| .inr ·)
      if !mustRun hasEvents doHandleTimer (Conference.earliest conf) now then
        (some conf, base, ctx, #[])
      else
        let cfLayer := Conference.layer (β := β) (σ := σ)
        let (conf, base, ctx, evs) :=
          feedFrom .session .conference cfLayer lowerConference Sum.inl seEvs conf base ctx #[]
        let (conf, base, ctx, evs) :=
          feedFrom .messaging .conference cfLayer lowerConference Sum.inr msEvs conf base ctx evs
        let (conf, base, ctx, evs) :=
          wakeAndDrain .conference cfLayer lowerConference doHandleTimer doDrain conf base ctx evs
        (some conf, base, ctx, evs)
  -- 8. Group (on Overlay, OnionRouter, Rendezvous, Messaging).
  let (group, ⟨base, relayServer, onionRouter⟩, ctx, grEvs) :=
    match group with
    | none => (none, UpToGroup.mk base relayServer onionRouter, ctx, #[])
    | some grp =>
      let wGrp : UpToGroup β σ := ⟨base, relayServer, onionRouter⟩
      let hasEvents := ovEvs.any (Group.wantsEvent <| .inl ·)
        || rvEvs.any (Group.wantsEvent <| .inr <| .inr <| .inl ·)
        || msEvs.any (Group.wantsEvent <| .inr <| .inr <| .inr ·)
      if !mustRun hasEvents doHandleTimer (Group.earliest grp) now
          (doDrain && Group.isHolding grp) then
        (some grp, wGrp, ctx, #[])
      else
        let grLayer := Group.layer (β := β) (σ := σ)
        let (grp, wGrp, ctx, evs) :=
          feedFrom .overlay .group grLayer lowerGroup Sum.inl ovEvs grp wGrp ctx #[]
        let (grp, wGrp, ctx, evs) :=
          feedFrom .rendezvous .group grLayer lowerGroup (fun ev => .inr (.inr (.inl ev)))
            rvEvs grp wGrp ctx evs
        let (grp, wGrp, ctx, evs) :=
          feedFrom .messaging .group grLayer lowerGroup (fun ev => .inr (.inr (.inr ev)))
            msEvs grp wGrp ctx evs
        let (grp, wGrp, ctx, evs) :=
          wakeAndDrain .group grLayer lowerGroup doHandleTimer doDrain grp wGrp ctx evs
        (some grp, wGrp, ctx, evs)
  -- 9. Api (on Messaging, Conference, Group). It has no timers and holds nothing back.
  let (api, w, ctx, acEvs) :=
    if msEvs.isEmpty && cfEvs.isEmpty && grEvs.isEmpty then
      (api, UpToUpper.mk base relayServer onionRouter conference group, ctx, #[])
    else
      let acLayer := Api.layer β σ
      let (api, w, ctx, acEvs) :=
        feedFrom .messaging .api acLayer lowerApi Sum.inl msEvs
          api (UpToUpper.mk base relayServer onionRouter conference group) ctx #[]
      let (api, w, ctx, acEvs) :=
        feedFrom .conference .api acLayer lowerApi (fun ev => .inr (.inl ev))
          cfEvs api w ctx acEvs
      feedFrom .group .api acLayer lowerApi (fun ev => .inr (.inr ev))
        grEvs api w ctx acEvs
  let ⟨⟨⟨out, m⟩, overlay, rendezvous, session, messaging⟩,
    relayServer, onionRouter, conference, group⟩ := w
  let emitted := acEvs.size
  let m := m.recordEvent .api .client emitted
  -- Charge the exact number of events returned to the client so internal
  -- packets and multi-event packets cannot make `clientWindow` drift.
  let nextWindow := startWindow - emitted
  let keptDrain := if doDrain then none else drainAt
  let n' : Node β σ :=
    ⟨idHandle, nodeHandle, idPub, nodePub, ctx.keys, nextWindow, keptDrain,
      ctx.entropy.index, clock.now,
      overlay, relayServer, onionRouter, rendezvous, session, messaging,
      conference, group, api, disabledConf, disabledGrp, others, unreadGrp, m⟩
  let nextDrainAt :=
    if nextWindow > 0 && n'.buffered then
      if ctx.clientWindow == 0 then some clock.now else keptDrain
    else none
  let n' := if nextDrainAt == keptDrain then n' else { n' with drainAt := nextDrainAt }
  (n', ⟨out, acEvs, ctx.logs⟩)

/-- When a timer is this late, the device was asleep, or we weren't running. -/
def lateTimer : Duration := .seconds 1

/-- Advance the node by one system event, wake-up, or client's window update. If we slept, the
timers go first. Otherwise, an old packet that waited for us could keep a session alive that the
other side has given up. -/
@[nospecialize] def step (n : Node β σ) (clock : Clock) (entropy : Entropy β σ) (input : Input β) :
    Node β σ × StepOut β :=
  if input != .wakeUp && n.latest.any (· + lateTimer ≤ clock.now) then
    let (n, woke) := n.stepOnce clock entropy .wakeUp
    let (n, out) := n.stepOnce clock entropy input
    (n, ⟨woke.io ++ out.io, woke.events ++ out.events, woke.logs ++ out.logs⟩)
  else n.stepOnce clock entropy input

/-- Stop all layers strictly top-down without leaving groups or conferences. -/
@[nospecialize] def stop (n : Node β σ) (clock : Clock) (entropy : Entropy β σ) : Node β σ × StepOut β :=
  let ⟨idHandle, nodeHandle, idPub, nodePub, keys, clientWindow, drainAt, entropyIndex,
      lastNow, overlay, relayServer, onionRouter, rendezvous, session, messaging,
      conference, group, api, disabledConf, disabledGrp, others, unreadGrp, metrics⟩ := n
  let clock := clampClock lastNow clock
  let ctx : StepCtx β σ :=
    { clock, entropy := advanceEntropy entropy entropyIndex, keys,
      clientWindow := clientWindow.toNat }
  let w : UpToUpper β σ :=
    ⟨⟨⟨#[], metrics⟩, overlay, rendezvous, session, messaging⟩, relayServer, onionRouter, conference, group⟩
  let ((), api, ⟨base, relayServer, onionRouter, conference, group⟩, ctx) :=
    runLayerQuiet .api lowerApi (Api.layer β σ).stop api w ctx
  let (group, ⟨base, relayServer, onionRouter⟩, ctx) :=
    match group with
    | none => (none, UpToGroup.mk base relayServer onionRouter, ctx)
    | some grp =>
      let ((), grp, wGrp, ctx) :=
        runLayerQuiet .group lowerGroup (Group.layer (β := β) (σ := σ)).stop grp
          ⟨base, relayServer, onionRouter⟩ ctx
      (some grp, wGrp, ctx)
  let (conference, ⟨io, overlay, rendezvous, session, messaging⟩, ctx) :=
    match conference with
    | none => (none, base, ctx)
    | some conf =>
      let ((), conf, base, ctx) :=
        runLayerQuiet .conference lowerConference
          (Conference.layer (β := β) (σ := σ)).stop conf base ctx
      (some conf, base, ctx)
  let ((), messaging, ⟨io, overlay, rendezvous, session⟩, ctx) :=
    runLayerQuiet .messaging lowerMessaging (Messaging.layer (β := β) (σ := σ)).stop
      messaging (UpToSession.mk io overlay rendezvous session) ctx
  let ((), session, ⟨io, overlay, rendezvous⟩, ctx) :=
    runLayerQuiet .session lowerSession (Session.layer (β := β) (σ := σ)).stop
      session ⟨io, overlay, rendezvous⟩ ctx
  let ((), rendezvous, ⟨io, overlay⟩, ctx) :=
    runLayerQuiet .rendezvous lowerRendezvous (Rendezvous.layer (β := β) (σ := σ)).stop
      rendezvous (UpToOverlay.mk io overlay) ctx
  let (overlay, relayServer, onionRouter, io, ctx) :=
    stopBase overlay relayServer onionRouter io ctx
  let n' : Node β σ :=
    ⟨idHandle, nodeHandle, idPub, nodePub, ctx.keys, clientWindow, drainAt,
      ctx.entropy.index, clock.now,
      overlay, relayServer, onionRouter, rendezvous, session, messaging,
      conference, group, api, disabledConf, disabledGrp, others, unreadGrp, io.metrics⟩
  (n', ⟨io.out, #[], ctx.logs⟩)

/-- Collect saved state from every layer. -/
@[nospecialize] def save (n : Node β σ) (unix : UnixTime) : Saved β where
  overlay := (Overlay.layer (β := β) (σ := σ)).save n.overlay unix
  rendezvous := (Rendezvous.layer (β := β) (σ := σ)).save n.rendezvous unix
  messaging := some ((Messaging.layer (β := β) (σ := σ)).save n.messaging unix)
  conference :=
    n.conference.elim n.disabledConference ((Conference.layer (β := β) (σ := σ)).save · unix)
  group := n.group.elim n.disabledGroup ((Group.layer (β := β) (σ := σ)).save · unix)
  others := n.others
  unreadGroupSection := n.unreadGroupSection

/-- Export the identity secret key (for edge save and startup only). -/
def exportIdentitySecret (n : Node β σ) : Option (SecretKey σ .identity) :=
  n.keys.exportBox? n.idHandle

/-- Collection sizes across the key ring and every active layer. -/
@[nospecialize] def sizes (n : Node β σ) : List Size :=
  baseSizes n.keys n.overlay n.relayServer n.onionRouter
    ++ tagSizes .rendezvous ((Rendezvous.layer (β := β) (σ := σ)).sizes n.rendezvous)
    ++ tagSizes .session ((Session.layer (β := β) (σ := σ)).sizes n.session)
    ++ tagSizes .messaging ((Messaging.layer (β := β) (σ := σ)).sizes n.messaging)
    ++ optionalSizes .conference (Conference.layer (β := β) (σ := σ)).sizes n.conference
    ++ optionalSizes .group (Group.layer (β := β) (σ := σ)).sizes n.group

/-- Inner packet counts reported by active layers (for example relay streams,
onion packets, and peer sessions). -/
@[nospecialize] def layerCounts (n : Node β σ) : List (LayerId × PacketCounts) :=
  baseCounts n.overlay n.relayServer n.onionRouter
    ++ [ (.rendezvous, (Rendezvous.layer (β := β) (σ := σ)).counts n.rendezvous)
       , (.session, (Session.layer (β := β) (σ := σ)).counts n.session) ]

/-- Human-readable status snapshot across active layers. -/
@[nospecialize] def status (n : Node β σ) (now : Time) : String :=
  joinStatus <|
    baseStatus n.overlay n.relayServer n.onionRouter now
      ++ [ (Rendezvous.layer (β := β) (σ := σ)).status n.rendezvous now
         , (Session.layer (β := β) (σ := σ)).status n.session now
         , (Messaging.layer (β := β) (σ := σ)).status n.messaging now
         , optionalStatus (Conference.layer (β := β) (σ := σ)).status n.conference now
         , optionalStatus (Group.layer (β := β) (σ := σ)).status n.group now ]

end Wiring

end Node

end Tox
