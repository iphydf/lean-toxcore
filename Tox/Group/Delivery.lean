import Tox.Base.Time
import Tox.Group.Wire

/-!
Reliable, in-order, duplicate-free delivery to a single group member. Outgoing
packets are numbered and kept until acknowledged. Payloads larger than
`chunkSize` are split into fragments with an empty terminator fragment.
-/

namespace Tox.Group

open Crypto

/-- Maximum sequence-number window size in each direction (peer-enforced). -/
def deliveryWindow : Nat := 2048

/-- Out-of-order buffer cap before `dataHandshakeAck` completes. -/
def unhandshakedAhead : Nat := 4

/-- Out-of-order buffer cap for a handshaked peer before confirmation. -/
def unconfirmedAhead : Nat := 16

/-- Send-window cap for a handshaked peer before confirmation. -/
def unconfirmedUnacked : Nat := 64

/-- Minimum time between NACK resends of the same unacknowledged packet. -/
def nackSlotCooldown : Duration := .millis 200

/-- Maximum burst of NACK resends allowed per peer. -/
def nackBurst : Nat := 8

/-- Refill interval for one NACK resend token per peer. -/
def nackRefillInterval : Duration := .millis 50

/-- Fragment buffer cap for an unconfirmed peer while awaiting sync data. Fits
the largest signed sync packet (30 sanctions, 4247 bytes with type byte). -/
def unconfirmedFragmentLimit : Nat := 8192

/-- Timeout when the oldest outgoing packet stays unacknowledged. -/
def deliveryTimeout : Duration := .seconds 58

/-- Retransmission count after which the next backoff (64 s) exceeds
`deliveryTimeout` (58 s), so no further retry is scheduled. -/
def maxRetryTries : Nat := 5

/-- Byte-bounded fragment reassembly buffer. -/
structure FragmentBuffer (β : Type) [WireBytes β] where
  data : β
  size_le : WireBytes.size data ≤ maxFragmentBuffer

namespace FragmentBuffer

def empty [WireBytes β] : FragmentBuffer β :=
  let z := WireBytes.zeros (β := β) 0
  ⟨z.1, by have h := z.2; simp [maxFragmentBuffer, maxDataSize]; omega⟩

def size [WireBytes β] (f : FragmentBuffer β) : Nat :=
  WireBytes.size f.data

/-- Append `chunk` if the combined buffer stays within `maxFragmentBuffer`. -/
def append? [WireBytes β] (f : FragmentBuffer β) (chunk : β) : Option (FragmentBuffer β) :=
  if WireBytes.size f.data + WireBytes.size chunk > maxFragmentBuffer then none
  else
    let combined := f.data ++ chunk
    if h : WireBytes.size combined ≤ maxFragmentBuffer then some ⟨combined, h⟩
    else none

end FragmentBuffer

/-- An outgoing packet awaiting acknowledgement. `sealKey` overrides the current
session key on retransmission (used for key-rotation responses). -/
structure Unacked (β σ : Type) where
  type : UInt8
  data : β
  added : Time
  tries : Nat := 0
  sealKey : Option (SharedKey σ) := none
  lastNackAt : Option Time := none

/-- Backoff delay after `added` for retry index `tries` (2, 4, 8, 16, 32 s). -/
def retryDelay (tries : Nat) : Duration :=
  Duration.seconds (2 ^ (min tries maxRetryTries + 1))

/-- Next retransmission time, or `none` once backoff passes `deliveryTimeout`. -/
def Unacked.retryAt? (u : Unacked β σ) : Option Time :=
  if u.tries ≥ maxRetryTries then none
  else
    let delay := retryDelay u.tries
    if delay < deliveryTimeout then some (u.added + delay) else none

/-- Advance `tries` past `now` without exceeding `maxRetryTries`, so a clock
jump never leaves a retry deadline eligible at `now` or overflows `2 ^ tries`. -/
private def advanceTries (added now : Time) (tries : Nat) : Nat :=
  go (maxRetryTries - tries) (tries + 1)
where
  go : Nat → Nat → Nat
    | 0, _ => maxRetryTries
    | rem + 1, t =>
      if t ≥ maxRetryTries then maxRetryTries
      else if now < added + retryDelay t then t
      else go rem (t + 1)

/-- A numbered packet ready to be sealed and sent in a datagram. -/
structure Outgoing (β σ : Type) where
  number : UInt64
  type : UInt8
  data : β
  sealKey : Option (SharedKey σ) := none

/-- Per-member delivery state. -/
structure Delivery (β σ : Type) [WireBytes β] where
  sendSequence : UInt64 := 1
  unacked : BoundedMap deliveryWindow UInt64 (Unacked β σ) := .empty
  received : UInt64 := 0
  ahead : BoundedMap deliveryWindow UInt64 (UInt8 × β) := .empty
  fragment : FragmentBuffer β := .empty
  inFragment : Bool := false
  /-- True while discarding the rest of an oversized or malformed fragment run. -/
  fragmentBad : Bool := false
  /-- Rate limit for NACK-triggered resends. -/
  nackBucket : TokenBucket := {}

/-- Result of feeding one incoming numbered packet to `Delivery.receive`. -/
inductive Arrival (β : Type) where
  /-- Next in-order packet (or completed fragmented packet). -/
  | deliver (type : UInt8) (data : β)
  /-- New in-order fragment accepted; acknowledge it. -/
  | fragmentAck
  /-- Already-received sequence number; acknowledge without refreshing liveness. -/
  | duplicate
  /-- Out-of-order packet; request a resend of `number`. -/
  | missing (number : UInt64) (buffered : Bool)
  /-- Out-of-window, oversized, or malformed packet. -/
  | invalid
  deriving DecidableEq

namespace Delivery

variable {β σ : Type} [WireBytes β]

private def maxSeq : Nat := UInt64.size - 1

/-- Number of sequence numbers needed to send a payload of `dataSize` bytes. -/
def chunkCount (dataSize : Nat) : Nat :=
  if dataSize ≤ chunkSize then 1
  else
    let wholeSize := dataSize + 1
    (wholeSize + chunkSize - 1) / chunkSize + 1

/-- Split a payload into chunks using bounded structural recursion. Callers must
check `WireBytes.size data <= maxDataSize` first. -/
private def chunks (type : UInt8) (data : β) : Array (UInt8 × β) :=
  let len := WireBytes.size data
  if len ≤ chunkSize then #[(type, data)]
  else
    let whole := WireBytes.push WireBytes.empty type ++ data
    let wholeLen := WireBytes.size whole
    let count := (wholeLen + chunkSize - 1) / chunkSize
    (go whole wholeLen count 0 #[]).push (dataFragment, WireBytes.empty)
where
  go (whole : β) (wholeLen : Nat) : Nat → Nat → Array (UInt8 × β) → Array (UInt8 × β)
    | 0, _, acc => acc
    | rem + 1, pos, acc =>
      if pos < wholeLen then
        go whole wholeLen rem (pos + chunkSize)
          (acc.push (dataFragment, WireBytes.slice whole pos (pos + chunkSize)))
      else acc

/-- True when `count` new sequence numbers fit within `cap` and keep the
sequence-number span below `deliveryWindow`. -/
def hasRoomFor (l : Delivery β σ) (count : Nat) (cap : Nat := deliveryWindow) : Bool :=
  let limit := min cap deliveryWindow
  let nextNat := l.sendSequence.toNat
  let spanOk := match l.unacked.minEntry? with
    | none => count < deliveryWindow
    | some (oldest, _) =>
      oldest.toNat ≤ nextNat && nextNat + count - oldest.toNat < deliveryWindow
  count > 0
    && l.unacked.size + count ≤ limit
    && l.unacked.size + count < deliveryWindow
    && spanOk
    && nextNat + count ≤ maxSeq

/-- Queue a packet to send. Returns `none` if it is oversized or the window is
full. -/
def send (l : Delivery β σ) (now : Time) (type : UInt8) (data : β)
    (sealKey : Option (SharedKey σ) := none) (cap : Nat := deliveryWindow) :
    Option (Delivery β σ × Array (Outgoing β σ)) :=
  let len := WireBytes.size data
  if len > maxDataSize then none
  else if !l.hasRoomFor (chunkCount len) cap then none
  else
    let parts := chunks type data
    if !l.hasRoomFor parts.size cap then none
    else
      parts.foldlM (init := (l, #[])) fun (cur, out) (partType, partData) =>
        let entry : Unacked β σ := { type := partType, data := partData, added := now, sealKey }
        match cur.unacked.insert cur.sendSequence entry with
        | (unacked, none) =>
          some
            ( { cur with sendSequence := cur.sendSequence + 1, unacked }
            , out.push ⟨cur.sendSequence, partType, partData, sealKey⟩ )
        | (_, some _) => none

/-- Mark a sequence number as acknowledged by the peer. -/
def acknowledged (l : Delivery β σ) (number : UInt64) : Delivery β σ :=
  { l with unacked := l.unacked.erase number }

/-- Look up one unacknowledged packet for retransmission. -/
def unacked? (l : Delivery β σ) (number : UInt64) : Option (Outgoing β σ) :=
  (l.unacked.get? number).map fun u => ⟨number, u.type, u.data, u.sealKey⟩

/-- Look up one unacknowledged packet for a NACK resend and apply the per-slot
cooldown and per-peer token bucket. -/
def takeNack? (l : Delivery β σ) (now : Time) (number : UInt64) :
    Option (Delivery β σ × Outgoing β σ) := do
  let u ← l.unacked.get? number
  guard (u.lastNackAt.all fun t => t + nackSlotCooldown ≤ now)
  let nackBucket ← l.nackBucket.take nackBurst nackRefillInterval now
  let unacked := l.unacked.modify number fun cur => { cur with lastNackAt := some now }
  let l' := { l with unacked, nackBucket }
  some (l', ⟨number, u.type, u.data, u.sealKey⟩)

/-- Return up to `limit` oldest unacknowledged packets without changing retry
counters (used when a blocked relay stream regains room). -/
def oldestUnacked (l : Delivery β σ) (limit : Nat) : Array (Outgoing β σ) :=
  l.unacked.foldl (init := #[]) fun out number u =>
    if out.size < limit then out.push ⟨number, u.type, u.data, u.sealKey⟩ else out

def allAcknowledged (l : Delivery β σ) : Bool :=
  l.unacked.isEmpty

/-- Advance `received` to `target` and discard any buffered entries at or below
`target` (used for the simultaneous-open lost handshake response). -/
def advanceReceived (l : Delivery β σ) (target : UInt64) : Delivery β σ :=
  if target ≤ l.received then l
  else { l with received := target, ahead := l.ahead.filter fun k _ => target < k }

/-- Reassemble a buffered fragment sequence into an inner kind and payload.
Rejects empty payloads, zero kinds, nested fragments, and handshake acks. -/
private def assemble (whole : β) : Option (UInt8 × β) := do
  let len := WireBytes.size whole
  guard (0 < len && len ≤ maxFragmentBuffer)
  let kind ← WireBytes.byteAt? whole 0
  guard (kind != 0 && kind != dataFragment && kind != dataHandshakeAck)
  some (kind, WireBytes.slice whole 1 len)

/-- Process one incoming numbered packet purely. Callers holding a packet back
for the client's window can discard the returned `Delivery` to keep `received` and `fragment`
unchanged. `aheadLimit` and `fragLimit` tighten buffering for unconfirmed
peers. -/
def receive (l : Delivery β σ) (type : UInt8) (number : UInt64) (data : β)
    (aheadLimit : Nat := deliveryWindow) (fragLimit : Nat := maxFragmentBuffer) :
    Delivery β σ × Arrival β :=
  if number ≤ l.received then (l, .duplicate)
  else if l.received.toNat ≥ maxSeq then (l, .invalid)
  else
    let next := l.received + 1
    if type == dataFragment then
      let fCap := min fragLimit maxFragmentBuffer
      if number != next then
        if fCap > 0 && (number - next).toNat < deliveryWindow then (l, .missing next false)
        else (l, .invalid)
      else
        let ahead := l.ahead.erase next
        if WireBytes.isEmpty data then
          let cleared := { l with fragment := .empty, inFragment := false, fragmentBad := false
                                  received := next, ahead }
          if !l.inFragment || l.fragmentBad || fCap == 0 then (cleared, .invalid)
          else
            match assemble l.fragment.data with
            | some (innerKind, innerData) => (cleared, .deliver innerKind innerData)
            | none => (cleared, .invalid)
        else if l.fragmentBad || WireBytes.size data > maxIncomingChunk
            || l.fragment.size + WireBytes.size data > fCap then
          ( { l with fragment := .empty, inFragment := true, fragmentBad := true, received := next, ahead }
          , .invalid )
        else
          match l.fragment.append? data with
          | some fragment =>
            ({ l with fragment, inFragment := true, received := next, ahead }, .fragmentAck)
          | none =>
            ( { l with fragment := .empty, inFragment := true, fragmentBad := true, received := next, ahead }
            , .invalid )
    else if number > next then
      let aCap := min aheadLimit deliveryWindow
      if (number - next).toNat < deliveryWindow && WireBytes.size data ≤ maxCustom then
        if l.ahead.contains number || l.ahead.size ≥ aCap || (number - next).toNat > aCap then
          (l, .missing next false)
        else
          match l.ahead.insert number (type, data) with
          | (ahead, none) => ({ l with ahead }, .missing next true)
          | (_, some _) => (l, .missing next false)
      else (l, .invalid)
    else if WireBytes.size data > maxCustom then
      ( { l with received := next, ahead := l.ahead.erase next
                 fragment := .empty, inFragment := false, fragmentBad := false }
      , .invalid )
    else
      ( { l with received := next, ahead := l.ahead.erase next
                 fragment := .empty, inFragment := false, fragmentBad := false }
      , .deliver type data )

/-- True when a buffered out-of-order packet is immediately ready to deliver. -/
def hasReadyAhead (l : Delivery β σ) : Bool :=
  !l.inFragment && l.received.toNat < maxSeq && l.ahead.contains (l.received + 1)

/-- Pop the next buffered out-of-order packet when it is now in sequence. -/
def nextAhead (l : Delivery β σ) : Option (Delivery β σ × UInt64 × UInt8 × β) :=
  if l.inFragment || l.received.toNat ≥ maxSeq then none
  else
    let next := l.received + 1
    (l.ahead.get? next).map fun (kind, data) =>
      ({ l with received := next, ahead := l.ahead.erase next }, next, kind, data)

/-- Deadline when the oldest unacknowledged packet times out. -/
def timeoutDue (l : Delivery β σ) : Option Time :=
  l.unacked.minEntry?.map fun (_, u) => u.added + deliveryTimeout

/-- Soonest retransmission deadline across all unacknowledged packets. -/
def resendDue (l : Delivery β σ) : Option Time :=
  l.unacked.foldl (init := none) fun acc _ u => Time.earliest acc u.retryAt?

/-- Check if we are about to send a packet for the third time or more. -/
def isLate (l : Delivery β σ) (now : Time) : Bool :=
  l.unacked.foldl (init := false) fun late _ u =>
    late || (u.tries > 0 && u.retryAt?.any (· ≤ now))

/-- Return all unacknowledged packets due for retransmission at `now`, advancing
each retry counter so the next `resendDue` is strictly after `now` or `none`. -/
def resend (l : Delivery β σ) (now : Time) : Delivery β σ × Array (Outgoing β σ) :=
  l.unacked.foldl (init := (l, #[])) fun (cur, out) number u =>
    if u.retryAt?.any (· ≤ now) then
      let u' := { u with tries := advanceTries u.added now u.tries }
      ( { cur with unacked := cur.unacked.modify number (fun _ => u') }
      , out.push ⟨number, u.type, u.data, u.sealKey⟩ )
    else (cur, out)

def unackedBytes (l : Delivery β σ) : Nat :=
  l.unacked.foldl (init := 0) fun n _ u => n + WireBytes.size u.data

def aheadBytes (l : Delivery β σ) : Nat :=
  l.ahead.foldl (init := 0) fun n _ (_, d) => n + WireBytes.size d

def fragmentBytes (l : Delivery β σ) : Nat :=
  l.fragment.size

end Delivery

end Tox.Group
