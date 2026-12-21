import Tox.Session.Delivery
import Tox.Session.Noise
import Tox.Session.RouteWatch

/-!
Four-state encrypted session state machine (`requesting`, `offered`,
`unconfirmed`, `established`).

Each state holds only the values valid in that state. `Established` drops the
ephemeral session secret key and nonce seed for forward secrecy, and Noise
sessions already drop their ephemeral key on entering `unconfirmed`. Classic
handshake acceptance rejects reflected cookies, matching session public keys,
and matching base nonces.
-/

namespace Tox.Session

open Crypto Framework Net

/-- True when `mode` initiates and accepts Noise IK (`0x1c`) handshakes. -/
@[inline] def usesNoise : HandshakeMode → Bool
  | .classic => false
  | .preferNoise | .noiseOnly => true

/-- True when `mode` accepts classic (`0x1a`) handshakes. -/
@[inline] def allowsClassic : HandshakeMode → Bool
  | .noiseOnly => false
  | .classic | .preferNoise => true

/-- Timing settings used by a `Session`. -/
structure SessionConfig where
  sendInterval : Duration := .seconds 1
  idleKeepalive : Duration := .seconds 2
  udp : Bool := true
  deriving DecidableEq, Repr

/-- Pending setup packet (`0x18`, `0x1a`, or `0x1c`) retried until confirmed or
expired. -/
structure PendingSetup (α : Type) where
  packet : α
  sentAt : Option Time := none
  tries : Nat := 0
  waitingForRoute : Bool := false
  deriving DecidableEq, Repr

namespace PendingSetup

/-- Next retry or timeout deadline. After the final send, this still waits one
full `sendInterval` before timing out. -/
def due (p : PendingSetup α) (sendInterval : Duration) : Option Interval :=
  if p.waitingForRoute then none
  else p.sentAt.map fun t => Interval.at (t + sendInterval.positive)

/-- Record the result of sending the pending setup packet. -/
def markSent (p : PendingSetup α) (now : Time) (accepted : Bool) : PendingSetup α :=
  if accepted then { p with sentAt := some now, tries := p.tries + 1, waitingForRoute := false }
  else { p with waitingForRoute := true }

end PendingSetup

/-- Waiting for a `0x19` cookie response or crossing handshake. -/
structure Requesting (β σ : Type) [WireBytes β] where
  sessionSecret : SecretKey σ .session
  sessionPub : PublicKey β .session
  nonceSeed : NonceSeed β
  cookieEcho : UInt64
  pending : PendingSetup (CookieRequest β)

/-- Sent a classic `0x1a` handshake and waiting for the peer's `0x1a`. -/
structure ClassicOffered (β σ : Type) [WireBytes β] where
  sessionSecret : SecretKey σ .session
  sessionPub : PublicKey β .session
  nonceSeed : NonceSeed β
  pending : PendingSetup (Handshake β)

/-- Sent a Noise `0x1c` initiation and waiting for the peer's `0x1c` response. -/
structure NoiseOffered (β σ : Type) [WireBytes β] where
  initiator : NoiseInitiator β σ
  pending : PendingSetup (NoiseInitiation β)

/-- Outgoing handshake state while we wait for a reply from the peer. -/
inductive Offered (β σ : Type) [WireBytes β] where
  | classic (state : ClassicOffered β σ)
  | noise (state : NoiseOffered β σ)

namespace Offered

variable {β σ : Type} [WireBytes β]

def setupDue (sendInterval : Duration) : Offered β σ → Option Interval
  | .classic o => o.pending.due sendInterval
  | .noise o => o.pending.due sendInterval

def setupPacket : Offered β σ → SessionPacket β × Nat × Bool
  | .classic o => (.handshake o.pending.packet, o.pending.tries, o.pending.waitingForRoute)
  | .noise o => (.noiseInit o.pending.packet, o.pending.tries, o.pending.waitingForRoute)

def markSetupSent (now : Time) (accepted : Bool) : Offered β σ → Offered β σ
  | .classic o => .classic { o with pending := o.pending.markSent now accepted }
  | .noise o => .noise { o with pending := o.pending.markSent now accepted }

end Offered

/-- Classic handshake state retained while `unconfirmed`. Stores only `baseNonce`
(not `NonceSeed`) so a rekey cannot restart the outgoing nonce counter. Keeps
`sessionSecret` so crossing handshakes rekey without livelock. -/
structure ClassicUnconfirmed (β σ : Type) [WireBytes β] where
  sessionSecret : SecretKey σ .session
  sessionPub : PublicKey β .session
  baseNonce : Nonce β
  peerSessionKey : PublicKey β .session
  peerBaseNonce : Nonce β
  pending : PendingSetup (Handshake β)

/-- Protocol-specific state while `unconfirmed`. A Noise responder keeps its
pending `NoiseResponse`; a Noise initiator keeps `none` and never resends the
initiation. -/
inductive UnconfirmedKind (β σ : Type) [WireBytes β] where
  | classic (state : ClassicUnconfirmed β σ)
  | noise (pending : Option (PendingSetup (NoiseResponse β)))

/-- Handshake completed; sending `dataRequest` (and any pending reply) until the
first valid `0x1b` packet arrives. -/
structure Unconfirmed (β σ : Type) [WireBytes β] where
  kind : UnconfirmedKind β σ
  channel : Channel β σ
  lastRequest : Time
  requestTries : Nat := 0
  requestWaitingRoute : Bool := false

/-- Confirmed session. Holds no ephemeral session secret key or nonce seed. -/
structure Established (β σ : Type) [WireBytes β] where
  channel : Channel β σ
  delivery : Delivery β
  pacing : Pacing
  arrivals : ArrivalRate := {}
  watch : RouteWatch β := {}

/-- Four-state session state. -/
inductive Session (β σ : Type) [WireBytes β] where
  | requesting (state : Requesting β σ)
  | offered (state : Offered β σ)
  | unconfirmed (state : Unconfirmed β σ)
  | established (state : Established β σ)

/-- Details produced when a valid `0x1b` packet updates a session. -/
structure DataOutcome (β σ : Type) [WireBytes β] where
  established : Established β σ
  becameEstablished : Bool
  type : UInt8
  innerBytes : Nat
  delivered : Option UInt32 := none
  internal : Option (InternalPacket β) := none
  unreliable : Option (UInt8 × β) := none

/-- Result of passing an incoming `0x1b` packet to a `Session`. -/
inductive DataResult (β σ : Type) [WireBytes β] where
  /-- Wrong state, wrong size, or failed MAC (not authenticated). -/
  | rejected
  /-- Authenticated packet with an invalid body, kind, or sequence number. -/
  | authenticatedInvalid (session : Session β σ)
  /-- Authenticated `PACKET_ID_KILL` with its unpadded inner byte length. -/
  | closed (wasEstablished : Bool) (innerBytes : Nat)
  /-- Authenticated packet accepted (including duplicate reliable packets). -/
  | ok (outcome : DataOutcome β σ)

namespace Established

variable {β σ : Type} [WireBytes β]

@[inline] def pacedWindow (e : Established β σ) : Nat :=
  e.delivery.pacedWindow (e.pacing.room e.delivery.flight)

/-- Save up credit for more packets. -/
def refill (e : Established β σ) (now : Time) (load : Load) : Established β σ :=
  { e with pacing := e.pacing.refill now load e.delivery.flight }

/-- Get the time when the peer has been silent for too long. Without a route, this also counts
packets that wait for one. Then we have to look for a route. -/
def silentAt (e : Established β σ) : Option Time :=
  let flight := e.delivery.flight
  let isWaiting := e.delivery.sendBlocked && e.delivery.hasUnsent
  e.pacing.silentAt (if isWaiting then { flight with packets := flight.packets + 1 } else flight)

/-- Check if the peer has been silent for too long. -/
def isSilent (e : Established β σ) (now : Time) : Bool :=
  e.silentAt.any (· ≤ now)

/-- Save up credit. If the peer is silent, send the oldest and the newest packet again. -/
def wakeUp (e : Established β σ) (now : Time) (load : Load) : Established β σ :=
  let e := e.refill now load
  if e.isSilent now then
    { e with
      pacing := e.pacing.silent now e.delivery.flight, delivery := e.delivery.sendEndsAgain }
  else e

/-- Start again on another relay. Everything on the way got lost. -/
def startAgain (e : Established β σ) (now : Time) : Established β σ :=
  { e with
    pacing := e.pacing.onRouteChanged now, delivery := e.delivery.sendAllAgain
    watch := e.watch.startAgain }

/-- Get the time when we may send more, or when the peer has been silent for too long. -/
def paceDue (e : Established β σ) : Option Time :=
  if e.delivery.sendBlocked then e.silentAt
  else e.pacing.due e.delivery.flight e.delivery.hasUnsent

/-- Let a packet leave if a route accepted it. `flight` doesn't count it yet. -/
private def depart (e : Established β σ) (now : Time) (accepted : Bool) (flight : Flight) :
    Option Departure × Established β σ :=
  if accepted then
    let (departure, pacing) := e.pacing.depart now flight
    (some departure, { e with pacing, watch := e.watch.await now })
  else (none, e)

/-- Append a new packet that we just tried to send. -/
def append (e : Established β σ) (type : UInt8) (payload : β) (now : Time)
    (accepted direct : Bool) : Established β σ :=
  let (departure, e) := e.depart now accepted e.delivery.flight
  { e with delivery := e.delivery.append type payload now departure direct }

/-- Append a new packet behind others that wait. We try to send all of them next. -/
def hold (e : Established β σ) (type : UInt8) (payload : β) (now : Time) : Established β σ :=
  let e := e.append type payload now false false
  { e with delivery := { e.delivery with sendBlocked := false } }

/-- Record whether a route accepted queued packet `number`. -/
def markSendResult (e : Established β σ) (number : UInt32) (now : Time)
    (accepted direct : Bool) : Established β σ :=
  let flight := e.delivery.flight
  let (departure, e) := e.depart now accepted { flight with waiting := flight.waiting - 1 }
  { e with delivery := e.delivery.markSendResult number now departure direct }

/-- Seal a packet with the number of the first one that hasn't left, advancing the outgoing nonce.
The peer would ask for packets that we still hold if an unreliable packet had a later number. -/
def sealNext [Primitives β σ] (e : Established β σ) (type : UInt8) (payload : β) :
    Option (CryptoData β × Established β σ) :=
  (e.channel.seal e.delivery.recv.start e.delivery.sentStop type payload).map
    fun (pkt, channel) => (pkt, { e with channel })

/-- Seal a `dataRequest` packet, returning the packet, unpadded inner byte
length, and updated session with its outgoing nonce advanced. -/
def sealRequest [Primitives β σ] (e : Established β σ) (room : Nat := windowCapacity) :
    Option (CryptoData β × Nat × Established β σ) :=
  let raw := Delivery.requestPayload e.delivery.recv room
  (e.sealNext dataRequest (WireBytes.ofBytes raw)).map fun (pkt, e) => (pkt, 1 + raw.size, e)

/-- Seal a `PACKET_ID_KILL` packet, advancing the outgoing nonce. -/
def sealClose [Primitives β σ] (e : Established β σ) :
    Option (CryptoData β × Established β σ) :=
  e.sealNext dataClose WireBytes.empty

/-- Seal a queued outgoing packet by number, returning the packet, inner kind,
unpadded inner byte length, and updated session. -/
def sealQueued [Primitives β σ] (e : Established β σ) (number : UInt32) :
    Option (CryptoData β × UInt8 × Nat × Established β σ) := do
  let out ← e.delivery.send.get? number
  let (pkt, channel) ← e.channel.seal e.delivery.recv.start number out.type out.payload
  some (pkt, out.type, 1 + WireBytes.size out.payload, { e with channel })

end Established

namespace Unconfirmed

variable {β σ : Type} [WireBytes β]

@[inline] def handshake (u : Unconfirmed β σ) : HandshakeKind :=
  match u.kind with
  | .classic _ => u.channel.handshake
  | .noise _ => .noise

@[inline] def isNoise (u : Unconfirmed β σ) : Bool :=
  u.handshake == .noise

def setupDue (u : Unconfirmed β σ) (sendInterval : Duration) : Option Interval :=
  match u.kind with
  | .classic c => c.pending.due sendInterval
  | .noise (some p) => p.due sendInterval
  | .noise none => none

def setupPacket? (u : Unconfirmed β σ) : Option (SessionPacket β × Nat × Bool) :=
  match u.kind with
  | .classic c => some (.handshake c.pending.packet, c.pending.tries, c.pending.waitingForRoute)
  | .noise (some p) => some (.noiseResponse p.packet, p.tries, p.waitingForRoute)
  | .noise none => none

@[inline] def setupWaitingRoute (u : Unconfirmed β σ) : Bool :=
  u.setupPacket?.any (·.2.2)

def markSetupSent (u : Unconfirmed β σ) (now : Time) (accepted : Bool) : Unconfirmed β σ :=
  match u.kind with
  | .classic c => { u with kind := .classic { c with pending := c.pending.markSent now accepted } }
  | .noise (some p) => { u with kind := .noise (some (p.markSent now accepted)) }
  | .noise none => u

/-- Seal an empty confirmation `dataRequest`, advancing the outgoing nonce. -/
def sealRequest [Primitives β σ] (u : Unconfirmed β σ) :
    Option (CryptoData β × Unconfirmed β σ) :=
  (u.channel.seal 0 0 dataRequest WireBytes.empty).map
    fun (pkt, channel) => (pkt, { u with channel })

def markRequestResult (u : Unconfirmed β σ) (now : Time) (accepted : Bool) : Unconfirmed β σ :=
  if accepted then
    { u with lastRequest := now, requestTries := u.requestTries + 1, requestWaitingRoute := false }
  else { u with requestWaitingRoute := true }

end Unconfirmed

namespace Session

/-- Reject reflected session keys, reflected base nonces, and reflected inner
cookies. -/
def validPeerHandshake {β σ : Type} [WireBytes β] [Primitives β σ]
    (jar : CookieJar σ) (localPub : PublicKey β .session) (localBase : Nonce β)
    (opened : Opened β) : Bool :=
  opened.sessionKey != localPub
    && opened.baseNonce != localBase
    && !jar.isOurs opened.cookie

/-- Get the end of the nonce where the receive window starts. -/
def windowStart {β σ : Type} [WireBytes β] [Primitives β σ] : Session β σ → UInt16
  | .unconfirmed u => u.channel.recvBase.tail
  | .established e => e.channel.recvBase.tail
  | .requesting _ | .offered _ => 0

private def isValidDataType (type : UInt8) : Bool :=
  type == dataClose || type == dataRequest || isReliable type || isUnreliable type

section Pure

variable {β σ : Type} [WireBytes β]

def stateName : Session β σ → String
  | .requesting _ => "requesting"
  | .offered _ => "offered"
  | .unconfirmed _ => "unconfirmed"
  | .established _ => "established"

def isEstablished : Session β σ → Bool
  | .established _ => true
  | _ => false

/-- True once a Noise session has completed its handshake and must reject
classic `0x1a` downgrades. -/
def hasCommittedNoise : Session β σ → Bool
  | .unconfirmed u => u.isNoise
  | .established e => e.channel.handshake == .noise
  | _ => false

/-- True when a setup packet, `dataRequest`, or queued data send is blocked
waiting for a route. -/
def hasBlockedSend : Session β σ → Bool
  | .requesting r => r.pending.waitingForRoute
  | .offered o => o.setupPacket.2.2
  | .unconfirmed u => u.setupWaitingRoute || u.requestWaitingRoute
  | .established e => e.delivery.sendBlocked || e.delivery.requestWaitingRoute

def hasPending : Session β σ → Bool
  | .established e => e.delivery.hasPending
  | _ => false

def setupDue (cfg : SessionConfig) : Session β σ → Option Interval
  | .requesting r => r.pending.due cfg.sendInterval
  | .offered o => o.setupDue cfg.sendInterval
  | .unconfirmed u => u.setupDue cfg.sendInterval
  | .established _ => none

/-- Get the time for the next empty packet that confirms our handshake. -/
def requestDue (cfg : SessionConfig) : Session β σ → Option Interval
  | .unconfirmed u =>
    if u.requestWaitingRoute then none
    else some (Interval.at (u.lastRequest + cfg.sendInterval.positive))
  | _ => none

def setupPacket? : Session β σ → Option (SessionPacket β × Nat × Bool)
  | .requesting r => some (.cookieRequest r.pending.packet, r.pending.tries, r.pending.waitingForRoute)
  | .offered o => some o.setupPacket
  | .unconfirmed u => u.setupPacket?
  | .established _ => none

def markSetupSent (now : Time) (accepted : Bool) : Session β σ → Session β σ
  | .requesting r => .requesting { r with pending := r.pending.markSent now accepted }
  | .offered o => .offered (o.markSetupSent now accepted)
  | .unconfirmed u => .unconfirmed (u.markSetupSent now accepted)
  | s@(.established _) => s

/-- Apply an incoming `0x1b` packet to a session. Validates `kind` and the
acknowledgement header before promoting `unconfirmed` to `established`. -/
def onData [Primitives β σ] (s : Session β σ) (packet : CryptoData β) (now : Time)
    (load : Load := .normal) (room : Nat := windowCapacity) : DataResult β σ :=
  match s with
  | .requesting _ | .offered _ => .rejected
  | .unconfirmed u =>
    match u.channel.open packet with
    | .bad => .rejected
    -- Keep the unconfirmed channel on invalid frames so they cannot shift the
    -- receive nonce base before the session is confirmed.
    | .malformed _ => .authenticatedInvalid (.unconfirmed u)
    | .ok frame ch' =>
      let stay := Session.unconfirmed u
      if !isValidDataType frame.type then .authenticatedInvalid stay
      else if frame.type == dataClose then .closed false (1 + WireBytes.size frame.payload)
      else if frame.received != 0 then .authenticatedInvalid stay
      else
        let established : Established β σ :=
          { channel := ch', delivery := Delivery.init now, pacing := Pacing.init now }
        applyFrame established frame true stay
  | .established e =>
    match e.channel.open packet with
    | .bad => .rejected
    | .malformed ch' => .authenticatedInvalid (.established { e with channel := ch' })
    | .ok frame ch' =>
      let established := { e with channel := ch' }
      if !isValidDataType frame.type then .authenticatedInvalid (.established established)
      else if frame.type == dataClose then .closed true (1 + WireBytes.size frame.payload)
      else applyFrame established frame false (.established established)
where
  hear (e : Established β σ) (report : Report) : Established β σ :=
    { e with
      pacing := e.pacing.onReport now report
      watch := e.watch.confirm (report.once.map Departure.time) }.refill now load
  applyFrame (established : Established β σ) (frame : Frame β) (becameEstablished : Bool)
      (fallback : Session β σ) : DataResult β σ :=
    let type := frame.type
    let innerBytes := 1 + WireBytes.size frame.payload
    let (del, ackStatus) := established.delivery.applyAck frame.received
    match ackStatus with
    | .invalid => .authenticatedInvalid fallback
    | _ =>
      let (delivered, report) : Option UInt32 × Report :=
        match ackStatus with
        | .advanced below report => (some below, report)
        | _ => (none, {})
      let established := { established with delivery := del }
      if frame.type == dataRequest then
        if ackStatus == .stale then
          let del := established.delivery.advanceRecvStop frame.number now
          .ok { established := { established with delivery := del }, becameEstablished, type, innerBytes, delivered }
        else
          let pacing := established.pacing
          match established.delivery.applyRequest frame.payload now (pacing.lostSince now)
              pacing.resendAfter with
          | none =>
            if becameEstablished || delivered.isNone then .authenticatedInvalid fallback
            else
              let established := hear established report
              .ok { established, becameEstablished, type, innerBytes, delivered }
          | some (del, reqOut) =>
            -- Everything that the packet says counts at once.
            let established := hear { established with delivery := del } (report ++ reqOut.report)
            let del := established.delivery.advanceRecvStop frame.number now
            .ok
              { established := { established with delivery := del }
                becameEstablished, type, innerBytes, delivered }
      else if isReliable frame.type then
        let established := hear established report
        let inserted :=
          established.delivery.insertReliable frame.number frame.type frame.payload now room
        match inserted with
        | none =>
          if becameEstablished then .authenticatedInvalid fallback
          else
            let delivery := established.delivery.noteDuplicate now
            .ok
              { established := { established with delivery }
                becameEstablished, type, innerBytes, delivered }
        | some (del, internal) =>
          let arrivals := established.arrivals.add now
          .ok
            { established := { established with delivery := del, arrivals }
              becameEstablished, type, innerBytes, delivered, internal }
      else if isUnreliable frame.type then
        let established := hear established report
        let del := established.delivery.advanceRecvStop frame.number now
        .ok
          { established := { established with delivery := del }
            becameEstablished, type, innerBytes, delivered
            unreliable := some (frame.type, frame.payload) }
      else
        .authenticatedInvalid fallback

/-- Handle a repeated or updated `0x1a` on a classic `unconfirmed` session.
Rejects Noise sessions. Keeps the local session secret and outgoing nonce
counter across peer session key changes to avoid crossing-handshake livelock and
nonce reuse. When the peer session key is unchanged, keeps the existing channel
and receive window intact. Returns whether the channel was rekeyed. -/
def onHandshakeUnconfirmed [Primitives β σ] (u : Unconfirmed β σ) (jar : CookieJar σ)
    (opened : Opened β) : Option (Unconfirmed β σ × Bool) :=
  match u.kind, u.channel with
  | .classic c, .classic _ _ =>
    if !validPeerHandshake jar c.sessionPub c.baseNonce opened then none
    else if opened.sessionKey == c.peerSessionKey then
      some (u, false)
    else
      (c.sessionSecret.shared opened.sessionKey).map fun shared =>
        ({ u with
            kind := .classic
              { c with peerSessionKey := opened.sessionKey, peerBaseNonce := opened.baseNonce }
            channel := u.channel.rekey shared opened.baseNonce }, true)
  | _, _ => none

end Pure

section Setup

variable {β σ : Type} [WireBytes β] [Primitives β σ] {below : Interface} {ε st : Type}

private def finishClassicUnconfirmed (jar : CookieJar σ) (idHandle : BoxHandle .identity)
    (selfId : PublicKey β .identity) (sessionSecret : SecretKey σ .session)
    (sessionPub : PublicKey β .session) (nonceSeed : NonceSeed β)
    (opened : Opened β) (existing : Option (PendingSetup (Handshake β))) (now : Time) :
    Handler β σ below ε st (Option (Unconfirmed β σ × Bool)) := do
  if !validPeerHandshake jar sessionPub nonceSeed.base opened then return none
  let some shared := sessionSecret.shared opened.sessionKey | return none
  let (pending, rebuilt) ←
    match existing with
    | some p => pure (p, false)
    | none =>
      let some hs ← makeHandshake jar idHandle selfId opened.cookie nonceSeed.base
          sessionPub opened.identity opened.nodeId
        | return none
      pure ({ packet := hs }, true)
  let c : ClassicUnconfirmed β σ :=
    { sessionSecret
      sessionPub
      baseNonce := nonceSeed.base
      peerSessionKey := opened.sessionKey
      peerBaseNonce := opened.baseNonce
      pending }
  return some
    ( { kind := .classic c
        channel := Channel.startClassic shared nonceSeed opened.baseNonce
        lastRequest := now }
    , rebuilt )

/-- Make a `0x18` cookie request. -/
def makeCookieRequest (nodeHandle : BoxHandle .node) (selfNode : PublicKey β .node)
    (selfId : PublicKey β .identity) (peerNode : PublicKey β .node) (echo : UInt64) :
    Handler β σ below ε st (Option (CookieRequest β)) := do
  let query : CookieRequestContents β := ⟨selfId, echo⟩
  let some (nonce, payload) ← Handler.keySeal nodeHandle peerNode query | return none
  return some ⟨selfNode, nonce, payload⟩

/-- Start an outgoing session in `requesting`. -/
def startOutgoing (nodeHandle : BoxHandle .node) (selfNode : PublicKey β .node)
    (selfId : PublicKey β .identity) (peerNode : PublicKey β .node) :
    Handler β σ below ε st (Option (Requesting β σ)) := do
  let sessionSecret ← Handler.randSecret .session
  let nonceSeed ← Handler.randNonceSeed
  let echo ← Handler.randU64
  let some req ← makeCookieRequest nodeHandle selfNode selfId peerNode echo | return none
  return some
    { sessionSecret
      sessionPub := sessionSecret.publicKey
      nonceSeed
      cookieEcho := echo
      pending := { packet := req } }

/-- Accept an incoming verified `0x1a` handshake into a fresh classic
`unconfirmed` session. -/
def acceptIncoming (jar : CookieJar σ) (idHandle : BoxHandle .identity)
    (selfId : PublicKey β .identity) (opened : Opened β) (now : Time) :
    Handler β σ below ε st (Option (Unconfirmed β σ)) := do
  let sessionSecret ← Handler.randSecret .session
  let nonceSeed ← Handler.randNonceSeed
  let res ← finishClassicUnconfirmed jar idHandle selfId sessionSecret
    sessionSecret.publicKey nonceSeed opened none now
  return res.map (·.1)

/-- Decrypt a `0x19` cookie response from `peerNode`. -/
def openCookieResponse (nodeHandle : BoxHandle .node) (peerNode : PublicKey β .node)
    (resp : CookieResponse β) : Handler β σ below ε st (Option (CookieResponseContents β)) := do
  if WireBytes.size resp.payload.cipher != cookieResponseCipherSize then return none
  Handler.keyOpen nodeHandle peerNode resp.nonce resp.payload

/-- Turn a decrypted `0x19` cookie answer into an `Offered` handshake under
`mode`. Returns `none` if the echo mismatches or building the handshake fails. -/
def onCookieResponseContents (mode : HandshakeMode) (r : Requesting β σ) (jar : CookieJar σ)
    (idHandle : BoxHandle .identity) (selfId peerId : PublicKey β .identity)
    (peerNode : PublicKey β .node) (answer : CookieResponseContents β) :
    Handler β σ below ε st (Option (Offered β σ)) := do
  if answer.echo != r.cookieEcho then return none
  if usesNoise mode then
    let some (initiator, msg) ←
      NoiseIk.createInitiation jar idHandle selfId answer.cookie peerId peerNode
      | return none
    return some (.noise { initiator, pending := { packet := msg } })
  else
    let some hs ← makeHandshake jar idHandle selfId answer.cookie r.nonceSeed.base
        r.sessionPub peerId peerNode
      | return none
    return some (.classic
      { sessionSecret := r.sessionSecret
        sessionPub := r.sessionPub
        nonceSeed := r.nonceSeed
        pending := { packet := hs } })

/-- Handle a crossing `0x1a` while `requesting`. -/
def onHandshakeRequesting (r : Requesting β σ) (jar : CookieJar σ)
    (idHandle : BoxHandle .identity) (selfId : PublicKey β .identity)
    (opened : Opened β) (now : Time) :
    Handler β σ below ε st (Option (Unconfirmed β σ)) := do
  let res ← finishClassicUnconfirmed jar idHandle selfId r.sessionSecret
    r.sessionPub r.nonceSeed opened none now
  return res.map (·.1)

/-- Handle a `0x1a` while `offered`. Rebuilds the pending classic handshake when
`refresh` is true. On a pending Noise offer, falls back to a fresh classic
handshake and always reports `rebuilt = true`. -/
def onHandshakeOffered (o : Offered β σ) (jar : CookieJar σ)
    (idHandle : BoxHandle .identity) (selfId : PublicKey β .identity)
    (opened : Opened β) (refresh : Bool) (now : Time) :
    Handler β σ below ε st (Option (Unconfirmed β σ × Bool)) :=
  match o with
  | .classic c =>
    let existing := if refresh then none else some c.pending
    finishClassicUnconfirmed jar idHandle selfId c.sessionSecret
      c.sessionPub c.nonceSeed opened existing now
  | .noise _ => do
    let some u ← acceptIncoming jar idHandle selfId opened now | return none
    return some (u, true)

/-- Apply `onHandshakeUnconfirmed` and, when the peer session key changed,
rebuild the pending `0x1a` packet with `opened.cookie` while keeping the
existing outgoing nonce counter. -/
def onHandshakeUnconfirmedReply (u : Unconfirmed β σ) (jar : CookieJar σ)
    (idHandle : BoxHandle .identity) (selfId : PublicKey β .identity)
    (opened : Opened β) : Handler β σ below ε st (Option (Unconfirmed β σ × Bool)) := do
  let some (u', rekeyed) := onHandshakeUnconfirmed u jar opened | return none
  if !rekeyed then return some (u', false)
  let .classic c := u'.kind | return none
  let some hs ← makeHandshake jar idHandle selfId opened.cookie c.baseNonce
      c.sessionPub opened.identity opened.nodeId
    | return none
  return some ({ u' with kind := .classic { c with pending := { packet := hs } } }, true)

/-- Respond to a verified `0x1c` Noise initiation, entering `unconfirmed` with
the `NoiseResponse` queued as the pending setup packet. -/
def acceptNoiseIncoming (jar : CookieJar σ) (opened : OpenedNoise β σ) (now : Time) :
    Handler β σ below ε st (Option (Unconfirmed β σ)) := do
  let some (resp, channel) ← NoiseIk.respond jar opened | return none
  return some { kind := .noise (some { packet := resp }), channel, lastRequest := now }

/-- Accept a `0x1c` Noise response while holding a `NoiseOffered` state. Drops
the initiator ephemeral secret and clears the pending setup packet so the
initiation is not resent. -/
def onNoiseResponse (o : NoiseOffered β σ) (jar : CookieJar σ)
    (idHandle : BoxHandle .identity) (peerId : PublicKey β .identity)
    (peerNode : PublicKey β .node) (msg : NoiseResponse β) (now : Time) :
    Handler β σ below ε st (Option (Unconfirmed β σ)) := do
  let some channel ← NoiseIk.openResponse jar idHandle peerId peerNode o.initiator msg
    | return none
  return some { kind := .noise none, channel, lastRequest := now }

end Setup

end Session

end Tox.Session
