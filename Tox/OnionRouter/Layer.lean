import Tox.OnionRouter.Announce
import Tox.OnionRouter.Interface
import Tox.OnionRouter.Forward
import Tox.Overlay.Interface
import Tox.RelayServer.Interface
import Tox.Wire.Packet

/-!
The `OnionRouter` layer. It sits on `Overlay` and `RelayServer`, forwards onion
packets for other nodes, and serves the bounded announce store. Key rotation and
entry expiry are both lazy, so the layer never requests an idle wake-up.
-/

namespace Tox.OnionRouter

open Crypto Framework Net Wire

/-- Combined lower interface used by `OnionRouter`. -/
abbrev Below (β : Type) [WireBytes β] : Interface :=
  Overlay.netInterface β ⊞ RelayServer.interface β

/-- Timing and address-policy parameters for `OnionRouter`. -/
structure Config where
  keyLifetime : Duration := .seconds 7200
  announceLifetime : Duration := .seconds 300
  groupLifetime : Duration := .seconds 60
  /-- Allow TCP relay clients to forward onion hops to local/private unicast addresses. -/
  lan : Bool := false
  deriving DecidableEq, Repr

instance : Inhabited Config := ⟨{}⟩

/-- State of the `OnionRouter` layer. -/
structure State (β σ : Type) [WireBytes β] where
  nodeHandle : BoxHandle .node
  forward : Forward σ
  announce : Announce β σ
  /-- Forwarded and handled packets by wire kind. TCP first-hop requests use
  `PacketType.onionSend0`. -/
  counts : PacketCounts := {}

/-- Initialise the `OnionRouter` layer state using `nodeHandle` from the key ring. -/
@[nospecialize] def init {β σ : Type} [WireBytes β] [Primitives β σ] (cfg : Config)
    (nodeHandle : BoxHandle .node) : Handler β σ (Below β) Empty Unit (State β σ) := do
  let forward ← Forward.init cfg.keyLifetime cfg.lan
  let announce ← Announce.init cfg.announceLifetime cfg.groupLifetime
  return { nodeHandle, forward, announce }

/-- Number of identity announce entries currently held in the store. -/
def announceCount {β σ : Type} [WireBytes β] (s : State β σ) : Nat :=
  s.announce.entries.size

private def handleDatagram {β σ : Type} [WireBytes β] [Primitives β σ]
    (type : UInt8) (source : SocketAddr) (data : β) :
    Handler β σ (Below β) Event (State β σ) Unit := do
  if WireBytes.byteAt? data 0 != some type then return
  let len := WireBytes.size data
  if Announce.validRawSize type len then
    let some arrival := (Wire.decode data : Option (OnionArrival β)) | return
    let s ← get
    let (announce, handled) ← s.announce.handle s.nodeHandle source arrival
    let counts := if handled then s.counts.record type len else s.counts
    set { s with announce, counts }
  else if Forward.validRawSize type len then
    let some packet := (Wire.decode data : Option (OnionPacket β)) | return
    let s ← get
    let (forward, sent) ← s.forward.handlePacket s.nodeHandle source packet
    let counts := if sent then s.counts.record type len else s.counts
    set { s with forward, counts }

def wantsEvent {β : Type} [WireBytes β] : (Below β).Event → Bool
  | .inl (.datagram .onionRouter ..) => true
  | .inr _ => true
  | _ => false

@[nospecialize] private def handleEvent {β σ : Type} [WireBytes β] [Primitives β σ] :
    (Below β).Event → Handler β σ (Below β) Event (State β σ) Unit
  | .inl (.datagram .onionRouter kind source _ data) =>
    handleDatagram kind source data
  | .inl _ => pure ()
  | .inr (.onionRequest stream nonce hop) => do
    let s ← get
    let (forward, sent) ← s.forward.fromClient stream nonce hop
    let counts :=
      if sent then s.counts.record PacketType.onionSend0 (24 + WireBytes.size hop)
      else s.counts
    set { s with forward, counts }

@[nospecialize] private def handleCall {β σ : Type} [WireBytes β] :
    {α : Type} → Op β α → Handler β σ (Below β) Empty (State β σ) α
  | _, .setOwnGroup chatId announce =>
    modify fun s => { s with announce := s.announce.setOwnGroup chatId announce }

/-- The `OnionRouter` layer definition. -/
@[inline] def layer (β σ : Type) [WireBytes β] [Primitives β σ] :
    Layer β σ (interface β) (Below β) (State β σ) Unit where
  call := handleCall
  filter := wantsEvent
  handleEvent := handleEvent
  handleTimer := pure ()
  latest _ := none
  save _ _ := ()
  sizes s :=
    let (annCount, annBytes) := s.announce.groupAnnounceStats
    [ { name := "entries", count := s.announce.entries.size, limit := some maxEntries
        bytes := some s.announce.entryBytes }
    , { name := "groups", count := s.announce.groups.size, limit := some maxGroups
        bytes := some (s.announce.groups.size * 32) }
    , { name := "groupAnnounces", count := annCount, limit := some (maxGroups * maxGroupAnnounces)
        bytes := some annBytes }
    , { name := "ownGroups", count := s.announce.ownGroups.size, limit := none
        bytes := some s.announce.ownGroupBytes } ]
  counts s := s.counts
  status s now :=
    s!"entries {s.announce.liveEntryCount now}/{maxEntries}, groups {s.announce.liveGroupCount now}/{maxGroups}"

end Tox.OnionRouter
