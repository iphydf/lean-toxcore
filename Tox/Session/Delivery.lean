import Tox.Session.Pacing
import Tox.Session.Window
import Tox.Session.Wire

/-!
Ordered, duplicate-free delivery over a `Channel`.

`Delivery` owns the send and receive sequence windows, the run-length encoded
resend request format, priority reservations, and delayed acknowledgement
timing. `Session`-owned packets (`dataAlive` and `dataShareRelays`) are consumed on
first insertion so holding back upper-layer packets never starves liveness.
-/

namespace Tox.Session

open Net

/-- Send-window slots reserved against `paced` packets (matches c-toxcore
`MIN_SLOTS_FREE = 64 / 4`). -/
def pacedReservedSlots : Nat := 16

/-- Send-window slots reserved for `Session`'s own `dataAlive` packets. -/
def aliveReservedSlots : Nat := 2

/-- Delay before sending a standalone ACK when `recv.start` advances without a
piggybacked outgoing packet. -/
def ackDelay : Duration := .millis 100

/-- Receive-rate threshold (4 packets per second) above which `dataRequest`
intervals shorten. -/
def fastRequestMinMilliPps : Nat := 4000

/-- Lower bound on the shortened `dataRequest` interval. -/
def fastRequestFloor : Duration := .millis 50

/-- Maximum payload size of a `dataRequest` packet excluding the type byte. -/
def maxRequestPayload : Nat := maxCryptoData - 1

/-- Internal send class separating `dataAlive` from upper-layer traffic. -/
inductive SendClass where
  | alive
  | unpaced
  | paced
  deriving DecidableEq, Repr

/-- Queued outgoing reliable packet. -/
structure Outgoing (β : Type) where
  type : UInt8
  payload : β
  /-- State of the connection when we last sent it. -/
  departure : Option Departure := none
  /-- Number of times the overlay accepted this packet. -/
  transmissions : Nat := 0
  deriving DecidableEq

/-- Slot stored in the receive window. -/
inductive RecvSlot (β : Type) where
  | pending (type : UInt8) (payload : β)
  | consumed
  deriving DecidableEq

/-- `Session`-owned reliable packet delivered immediately on first arrival. -/
inductive InternalPacket (β : Type) where
  | alive
  | shareRelays (payload : β)
  deriving DecidableEq

/-- Outcome of applying an incoming `received` acknowledgement number. -/
inductive AckStatus where
  | unchanged
  /-- Reordered older acknowledgement in `(start - windowCapacity, start)`. -/
  | stale
  | advanced (below : UInt32) (report : Report)
  | invalid
  deriving DecidableEq, Repr

/-- Outcome of applying a `dataRequest` payload. -/
structure RequestOutcome where
  requested : Nat
  report : Report
  deriving DecidableEq, Repr

/-- Ordered delivery state for one established session. -/
structure Delivery (β : Type) [WireBytes β] where
  send : SeqWindow (Outgoing β) := .empty
  recv : SeqWindow (RecvSlot β) := .empty
  /-- Sequence numbers in `send` currently waiting to be sent or resent. -/
  unsent : BoundedMap windowCapacity UInt32 Unit := .empty
  /-- All packets before this one have left. The others wait in `unsent`, for example for a busy
  relay. -/
  sentStop : UInt32 := 0
  /-- Latest `recv.start` carried by a packet accepted by the overlay. -/
  lastAckedRecv : UInt32 := 0
  /-- When `recv.start` first moved past `lastAckedRecv` without an ACK. -/
  ackPendingSince : Option Time := none
  /-- When `send` first held an unacknowledged packet since last draining. -/
  unackedSince : Option Time := none
  /-- Time when we noticed missing packets. This is `none` once we asked for them. -/
  gapSince : Option Time := none
  /-- Last time a `dataRequest` was accepted (or session establishment time). -/
  lastRequest : Time
  /-- Last time any `0x1b` packet was accepted on a direct UDP route. -/
  lastDirectSent : Option Time := none
  /-- True when the last `dataRequest` could not be routed. -/
  requestWaitingRoute : Bool := false
  /-- True when the last data send was rejected by all routes. -/
  sendBlocked : Bool := false

namespace Delivery

/-- Encode missing slots of `recv` as RLE bytes (excluding the `dataRequest`
type byte). Each byte `1..255` is the offset to the next missing packet, and
`0` skips 255 present packets. Stops early once `maxRequestPayload` is full. We
only ask for packets that we have room for. -/
def requestPayload {α : Type} (recv : SeqWindow α) (room : Nat := windowCapacity) : ByteArray :=
  let sp := min recv.span room
  if sp == 0 then .empty
  else if recv.count == 0 then
    ⟨Array.replicate (min sp maxRequestPayload) 1⟩
  else if !recv.hasGaps then
    ⟨Array.replicate (min (sp / 255) maxRequestPayload) 0⟩
  else
    go sp recv.start 1 .empty
where
  go : Nat → UInt32 → UInt8 → ByteArray → ByteArray
    | 0, _, _, out => out
    | rem + 1, i, n, out =>
      if out.size ≥ maxRequestPayload then out
      else if !recv.contains i then go rem (i + 1) 1 (out.push n)
      else if n == 255 then go rem (i + 1) 1 (out.push 0)
      else go rem (i + 1) (n + 1) out

/-- Compute the shortened resend-request interval when receiving faster than
`fastRequestMinMilliPps`. -/
def fastRequestInterval (recvRate : Rate) (recvSpan : Nat) (sendInterval : Duration) :
    Option Duration :=
  if recvRate.milliPps > fastRequestMinMilliPps then
    let r := recvRate.milliPps
    let aUs := (25 * (r + 1000)) / (2 * (recvSpan + 1))
    let bUs := (fastRequestMinMilliPps * sendInterval.us) / r + fastRequestFloor.us
    let raw := Duration.micros (min aUs bUs)
    let lo := Duration.min fastRequestFloor sendInterval
    some (Duration.max lo (Duration.min sendInterval raw))
  else none

section Ops

variable {β : Type} [WireBytes β]

def init (now : Time) : Delivery β :=
  { lastRequest := now }

@[inline] def hasUnsent (d : Delivery β) : Bool :=
  !d.unsent.isEmpty

/-- Get our packets on the way. The oldest one is missing if we had to send it again. -/
def flight (d : Delivery β) : Flight :=
  { packets := d.send.count - d.unsent.size
    waiting := d.unsent.size
    missing := d.send.peek?.any fun p =>
      p.transmissions > 1 || (p.transmissions == 1 && d.unsent.contains d.send.start) }

/-- Get the numbers of the oldest and the newest packet on the way. -/
def ends (d : Delivery β) : Array UInt32 :=
  let newest := d.send.stop - 1
  (if d.send.start == newest then #[newest] else #[d.send.start, newest]).filter fun number =>
    d.send.contains number && !d.unsent.contains number

private def sendAgain (d : Delivery β) (numbers : Array UInt32) : Delivery β :=
  { d with unsent := numbers.foldl (fun unsent number => (unsent.insert number ()).1) d.unsent }

/-- Send the oldest and the newest packet on the way again. -/
def sendEndsAgain (d : Delivery β) : Delivery β :=
  d.sendAgain d.ends

/-- Send all unconfirmed packets again. -/
def sendAllAgain (d : Delivery β) : Delivery β :=
  d.sendAgain (SeqWindow.takeKeysFrom d.send.slots d.send.start windowCapacity)

/-- Check if a packet waits that has never left. -/
@[inline] def isHeld (d : Delivery β) : Bool :=
  d.sentStop != d.send.stop

/-- True when the slot at `recv.start` is a held-back upper-layer packet. -/
@[inline] def hasPending (d : Delivery β) : Bool :=
  match d.recv.peek? with
  | some (.pending _ _) => true
  | _ => false

/-- True when upper-layer unpaced sends cannot fit in the send window. -/
@[inline] def unpacedFull (d : Delivery β) : Bool :=
  d.send.free ≤ aliveReservedSlots

/-- Number of paced reliable packets that may be enqueued right now. -/
@[inline] def pacedWindow (d : Delivery β) (pacedBudget : Nat) : Nat :=
  if d.sendBlocked then 0
  else min pacedBudget (d.send.free - pacedReservedSlots)

/-- Check if a new reliable packet can't be sent now, under the reservation rules for `cls`. -/
def refusal? (d : Delivery β) (cls : SendClass) (payload : β) (pacedBudget : Nat) :
    Option Refused :=
  if 1 + WireBytes.size payload > maxCryptoData then some .tooLarge
  else
    match cls with
    | .alive => if d.send.free == 0 then some .windowFull else none
    | .unpaced => if d.send.free ≤ aliveReservedSlots then some .windowFull else none
    | .paced =>
      if d.send.free ≤ pacedReservedSlots then some .windowFull
      else if d.sendBlocked || pacedBudget == 0 then some .paced
      else none

/-- Record that an outgoing `0x1b` carrying `recv.start` was accepted. -/
def noteAckSent (d : Delivery β) (now : Time) (direct : Bool) : Delivery β :=
  { d with
    lastAckedRecv := d.recv.start
    ackPendingSince := none
    lastDirectSent := if direct then some now else d.lastDirectSent }

/-- Record whether a route accepted a packet that is in the queue now. -/
private def noteSent (d : Delivery β) (now : Time) (accepted direct : Bool) : Delivery β :=
  let d := { d with unackedSince := d.unackedSince <|> some now, sendBlocked := !accepted }
  if accepted then d.noteAckSent now direct else d

/-- Append a new packet that we just tried to send. `departure` is `none` if no route accepted it,
or if it waits behind others. Nothing changes if the window is full. -/
def append (d : Delivery β) (type : UInt8) (payload : β) (now : Time)
    (departure : Option Departure) (direct : Bool) : Delivery β :=
  let accepted := departure.isSome
  let packet := { type, payload, departure, transmissions := if accepted then 1 else 0 }
  match d.send.push packet (1 + WireBytes.size payload) with
  | none => d
  | some (number, send) =>
    let unsent := if accepted then d.unsent else (d.unsent.insert number ()).1
    let sentStop := if accepted then send.stop else d.sentStop
    ({ d with send, unsent, sentStop }).noteSent now accepted direct

/-- Record the outcome of transmitting queued packet `number`. `departure` is `none` if no route
accepted it. -/
def markSendResult (d : Delivery β) (number : UInt32) (now : Time)
    (departure : Option Departure) (direct : Bool) : Delivery β :=
  let d :=
    if departure.isSome then
      let send := d.send.modify number fun p =>
        { p with departure, transmissions := p.transmissions + 1 }
      let sentStop := if number == d.sentStop then number + 1 else d.sentStop
      { d with send, unsent := d.unsent.erase number, sentStop }
    else d
  d.noteSent now departure.isSome direct

/-- Record the outcome of transmitting a `dataRequest` packet. -/
def markRequestResult (d : Delivery β) (now : Time) (accepted direct : Bool) : Delivery β :=
  if accepted then
    ({ d with lastRequest := now, requestWaitingRoute := false, gapSince := none }).noteAckSent
      now direct
  else
    { d with requestWaitingRoute := true }

/-- Return up to `limit` unsent sequence numbers in modular send order. -/
def nextUnsent (d : Delivery β) (limit : Nat) : Array UInt32 :=
  SeqWindow.takeKeysFrom d.unsent d.send.start limit

/-- Apply a cumulative `received` acknowledgement. Unlike c-toxcore's
`clear_buffer_until`, stale acknowledgements in `(start - windowCapacity, start)`
return `.stale` instead of dropping reordered packets. -/
def applyAck (d : Delivery β) (received : UInt32) : Delivery β × AckStatus :=
  if received == d.send.start then (d, .unchanged)
  else
    let fwd := (received - d.send.start).toNat
    -- The peer can't have packets that never left.
    if fwd ≤ (d.sentStop - d.send.start).toNat then
      match d.send.dropBeforeFold received (({} : Report), d.unsent)
          fun (report, unsent) k p _ =>
            (report.add p.departure (p.transmissions == 1), unsent.erase k) with
      | none => (d, .invalid)
      | some (send, (report, unsent)) =>
        let unackedSince := if send.isEmpty then none else d.unackedSince
        ({ d with send, unsent, unackedSince }, .advanced received report)
    else
      let back := (d.send.start - received).toNat
      if back < windowCapacity then (d, .stale)
      else (d, .invalid)

/-- Apply a `dataRequest` RLE payload relative to `send.start`. Callers must
skip this when `applyAck` returned `.stale` because the offsets are relative to
the packet's `received` field. Sends a packet again if that's longer ago than `wait`, which gets
told whether we already sent it again. A packet that left before `since` doesn't count as lost.
Returns `none` on malformed or symbolic bytes. -/
def applyRequest (d : Delivery β) (payload : β) (now since : Time) (wait : Bool → Duration) :
    Option (Delivery β × RequestOutcome) :=
  let len := WireBytes.size payload
  if len == 0 || d.send.count == 0 then some (d, ⟨0, {}⟩)
  else
    match go len d.send.span d.send.start 0 1 d.send d.unsent 0 {} with
    | none => none
    | some (send, unsent, req, report) =>
      some ({ d with send, unsent }, ⟨req, report⟩)
where
  go (len : Nat) : Nat → UInt32 → Nat → UInt8 → SeqWindow (Outgoing β) →
      BoundedMap windowCapacity UInt32 Unit → Nat → Report →
      Option (SeqWindow (Outgoing β) × BoundedMap windowCapacity UInt32 Unit × Nat × Report)
    | 0, _, _, _, send, unsent, req, report => some (send, unsent, req, report)
    | rem + 1, i, pos, n, send, unsent, req, report =>
      if pos ≥ len || send.count == 0 then some (send, unsent, req, report)
      else
        match WireBytes.byteAt? payload pos with
        | none => none
        | some next =>
          if n == next then
            let departure := (send.get? i).bind fun p =>
              p.departure.filter fun d => d.time + wait (p.transmissions > 1) < now
            let (unsent, report) :=
              match departure with
              | some d =>
                if unsent.contains i then (unsent, report)
                else
                  let lost := if d.time < since then report.lost else report.lost + 1
                  ((unsent.insert i ()).1, { report with lost })
              | none => (unsent, report)
            go len rem (i + 1) (pos + 1) 1 send unsent (req + 1) report
          else
            let (send, unsent, report) :=
              match send.get? i with
              | some p =>
                -- Never SACK-erase a packet that was never transmitted.
                if p.transmissions > 0 then
                  let report := report.add p.departure (p.transmissions == 1)
                  ((send.takeEntry i).2, unsent.erase i, report)
                else (send, unsent, report)
              | none => (send, unsent, report)
            if n == 255 then
              if next != 0 then none
              else go len rem (i + 1) (pos + 1) 1 send unsent req report
            else
              go len rem (i + 1) pos (n + 1) send unsent req report

/-- Replace the receive window. We remember the time if more packets are missing now. -/
private def withRecv (d : Delivery β) (recv : SeqWindow (RecvSlot β)) (now : Time) : Delivery β :=
  let missing (w : SeqWindow (RecvSlot β)) : Nat := w.span - w.count
  { d with
    recv
    gapSince := if missing d.recv < missing recv then d.gapSince <|> some now else d.gapSince }

/-- Advance `recv.stop` to reflect the peer's next sequence number. -/
def advanceRecvStop (d : Delivery β) (number : UInt32) (now : Time) : Delivery β :=
  match d.recv.setStop number with
  | some recv => d.withRecv recv now
  | none => d

private def noteRecvAdvanced (d : Delivery β) (now : Time) : Delivery β :=
  if d.recv.start != d.lastAckedRecv && d.ackPendingSince.isNone then
    { d with ackPendingSince := some now }
  else d

/-- Advance `recv.start` past any leading `.consumed` slots. -/
def skipConsumed (d : Delivery β) (now : Time) : Delivery β :=
  let recv := go d.recv.span d.recv
  ({ d with recv }).noteRecvAdvanced now
where
  go : Nat → SeqWindow (RecvSlot β) → SeqWindow (RecvSlot β)
    | 0, recv => recv
    | rem + 1, recv =>
      match recv.peek? with
      | some .consumed =>
        match recv.pop with
        | some (_, recv') => go rem recv'
        | none => recv
      | _ => recv

/-- Insert a reliable packet into `recv`. `dataAlive` and `dataShareRelays` are
stored as `.consumed` and returned immediately on first arrival. Returns `none`
for duplicates and for packets that we have no room for. -/
def insertReliable (d : Delivery β) (number : UInt32) (type : UInt8) (payload : β)
    (now : Time) (room : Nat := windowCapacity) :
    Option (Delivery β × Option (InternalPacket β)) :=
  if (number - d.recv.start).toNat ≥ room then none
  else if type == dataAlive then
    (d.recv.insert number .consumed 0).map fun recv =>
      ((d.withRecv recv now).skipConsumed now, some .alive)
  else if type == dataShareRelays then
    (d.recv.insert number .consumed 0).map fun recv =>
      ((d.withRecv recv now).skipConsumed now, some (.shareRelays payload))
  else if isUpperReliable type then
    let sz := 1 + WireBytes.size payload
    (d.recv.insert number (.pending type payload) sz).map fun recv =>
      ((d.withRecv recv now).skipConsumed now, none)
  else none

/-- Acknowledge a packet that we already have again. The peer hasn't heard that we have it. -/
def noteDuplicate (d : Delivery β) (now : Time) : Delivery β :=
  { d with ackPendingSince := d.ackPendingSince <|> some now }

/-- Pop one ready upper-layer packet at `recv.start`, skipping any `.consumed`
slots before and after it. -/
def popPending (d : Delivery β) (now : Time) : Option (UInt8 × β × Delivery β) :=
  let d := d.skipConsumed now
  match d.recv.peek? with
  | some (.pending kind payload) =>
    match d.recv.pop with
    | some (_, recv) => some (kind, payload, ({ d with recv }).skipConsumed now)
    | none => none
  | _ => none

/-- Next deadline window for sending a `dataRequest` (delayed ACK, gap repair,
unacknowledged outgoing packets, fast receive rate, or UDP idle keep-alive).
Returns `none` when blocked on a route or idle over TCP. -/
def requestDue (d : Delivery β) (sendInterval idleKeepalive : Duration)
    (route : Option Transport) (udpEnabled : Bool) (recvRate : Rate) : Option Interval :=
  if d.requestWaitingRoute then none
  else
    let ackW := d.ackPendingSince.map fun t => Interval.at (t + ackDelay)
    let fast := fastRequestInterval recvRate d.recv.span sendInterval
    let repairW :=
      if d.recv.hasGaps || fast.isSome then
        let next := d.lastRequest + (fast.getD sendInterval).positive
        -- Ask for new gaps soon, but give reordered packets some time to arrive.
        let first : Option Time :=
          if d.recv.hasGaps then d.gapSince.map fun (t : Time) => t + ackDelay else none
        some (Interval.at (first.elim next (Time.min next)))
      else none
    let unackedW :=
      if !d.send.isEmpty then
        let base := (Time.latest (some d.lastRequest) d.unackedSince).getD d.lastRequest
        some (Interval.at (base + sendInterval.positive))
      else none
    let idleW :=
      if udpEnabled && route == some .udp then
        let base := (Time.latest (some d.lastRequest) d.lastDirectSent).getD d.lastRequest
        let keep := idleKeepalive.positive
        some (Interval.periodic base keep (keep / 4))
      else none
    Interval.mergeOption ackW (Interval.mergeOption repairW (Interval.mergeOption unackedW idleW))

end Ops

end Delivery

end Tox.Session
