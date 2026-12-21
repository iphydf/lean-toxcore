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

/-- Number of early packets for all members of a group together. Each member can have as many as
there is room left, but at least as many as an unconfirmed one. -/
def groupAhead : Nat := 8192

/-- Send-window cap for a handshaked peer before confirmation. -/
def unconfirmedUnacked : Nat := 64

/-- How long a member may take for an answer, on top of two round trips. If it asks for the same
packet again and again, we only send that this often. -/
def answerDelay : Duration := .millis 500

/-- Number of packets that we send at once if a member asks for them. Somebody could fake an
address and flood another one that way. -/
def repeatBurst : Nat := 64

/-- Time that each further packet takes. -/
def repeatInterval : Duration := .millis 10

/-- Number of missing packets that we ask a member for at once. -/
def maxRequests : Nat := 32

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
  /-- Time when we last sent it. -/
  lastSent : Time := added
  tries : Nat := 0
  sealKey : Option (SharedKey σ) := none

/-- Check if we have sent it more than once. -/
def Unacked.isRepeated (u : Unacked β σ) : Bool :=
  u.lastSent != u.added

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
  /-- Time when we last asked for all packets that we miss. -/
  askedAt : Option Time := none
  /-- We have asked for the ones before this since then. -/
  askedTo : UInt64 := 0
  /-- Number of packets that we asked for and don't have yet. -/
  waiting : Nat := 0
  /-- We don't have to send all packets again before this. It takes too long to check all packets
  each time. -/
  resendAt : Option Time := none
  /-- Time of the last acknowledgement. -/
  ackedAt : Option Time := none
  /-- The newest packet that the member acknowledged. -/
  ackedTo : UInt64 := 0
  /-- The shortest time that the member needed for an acknowledgement. -/
  trip : Option Duration := none
  /-- Rate limit for the packets that the member asks for. -/
  repeats : TokenBucket := {}

/-- Result of feeding one incoming numbered packet to `Delivery.receive`. -/
inductive Arrival (β : Type) where
  /-- Next in-order packet (or completed fragmented packet). -/
  | deliver (type : UInt8) (data : β)
  /-- New in-order fragment accepted; acknowledge it. -/
  | fragmentAck
  /-- Already-received sequence number; acknowledge without refreshing liveness. -/
  | duplicate
  /-- A packet that comes too early. If we keep it, acknowledge it. -/
  | early (isKept : Bool)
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
        let resendAt := if cur.unacked.isEmpty then none else cur.resendAt
        match cur.unacked.insert cur.sendSequence entry with
        | (unacked, none) =>
          some
            ( { cur with
                sendSequence := cur.sendSequence + 1, unacked
                resendAt := Time.earliest resendAt entry.retryAt? }
            , out.push ⟨cur.sendSequence, partType, partData, sealKey⟩ )
        | (_, some _) => none

/-- Mark a sequence number as acknowledged by the peer. -/
def acknowledged (l : Delivery β σ) (now : Time) (number : UInt64) : Delivery β σ :=
  match l.unacked.get? number with
  | none => l
  | some u =>
    let time := now.since u.added
    { l with
      unacked := l.unacked.erase number
      ackedAt := some now
      ackedTo := max l.ackedTo number
      trip := if u.isRepeated then l.trip else some (l.trip.elim time (min time)) }

/-- Get the unacknowledged fragments right after a packet. If that gets lost, toxcore drops them. -/
private def fragmentsAfter (l : Delivery β σ) (number : UInt64) : Array UInt64 :=
  go (maxRequests - 1) (number + 1) #[]
where
  go : Nat → UInt64 → Array UInt64 → Array UInt64
    | 0, _, out => out
    | rem + 1, n, out =>
      match l.unacked.get? n with
      | none => go rem (n + 1) out
      | some u => if u.type == dataFragment then go rem (n + 1) (out.push n) else out

/-- Get the packets to send if the member asks for this one. If it already acknowledged a later one,
it keeps early packets. -/
def answerRequest? (l : Delivery β σ) (now : Time) (number : UInt64) :
    Option (Delivery β σ × Array (Outgoing β σ)) := do
  let u ← l.unacked.get? number
  guard (!u.isRepeated || u.lastSent + answerDelay ≤ now)
  let after := if number < l.ackedTo then #[] else l.fragmentsAfter number
  some <| (#[number] ++ after).foldl (init := (l, #[])) fun (l, out) n =>
    match l.unacked.get? n, l.repeats.take repeatBurst repeatInterval now with
    | some u, some repeats =>
      ( { l with repeats, unacked := l.unacked.modify n ({ · with lastSent := now }) }
      , out.push ⟨n, u.type, u.data, u.sealKey⟩ )
    | _, _ => (l, out)

/-- How long we wait for an answer of the member. -/
def answerTime (l : Delivery β σ) : Duration :=
  l.trip.elim (.seconds 1) fun trip => answerDelay + trip * 2

/-- Get up to `count` numbers from this one to the newest that we don't have. -/
private def missingFrom (l : Delivery β σ) (number newest : UInt64) (count : Nat) : Array UInt64 :=
  go (newest.toNat - number.toNat) number #[]
where
  go : Nat → UInt64 → Array UInt64 → Array UInt64
    | 0, _, out => out
    | rem + 1, n, out =>
      if out.size ≥ count then out
      else go rem (n + 1) (if l.ahead.contains n then out else out.push n)

/-- Ask for the packets that we miss if later ones are here. When one of them arrives, we ask for
the next. If they take too long, we ask for all of them again. Returns their numbers. -/
def requestMissing (l : Delivery β σ) (now : Time) : Delivery β σ × Array UInt64 :=
  match l.ahead.maxEntry? with
  | none => (l, #[])
  | some (newest, _) =>
    let isDue := l.askedAt.all (· + l.answerTime ≤ now)
    let next := l.received + 1
    let start := if isDue then next else max next l.askedTo
    let waiting := if isDue then 0 else l.waiting
    let missing := l.missingFrom start newest (maxRequests - waiting)
    match missing.back? with
    -- The client can be slow. Then we miss nothing.
    | none => (if isDue then { l with askedAt := none, askedTo := 0, waiting := 0 } else l, #[])
    | some last =>
      ( { l with
          askedAt := if isDue then some now else l.askedAt
          askedTo := last + 1
          waiting := waiting + missing.size }
      , missing )

/-- Get the time when we ask for the missing packets again. -/
def requestDue (l : Delivery β σ) : Option Time :=
  if l.ahead.isEmpty then none else l.askedAt.map (· + l.answerTime)

/-- Send all packets with the newest key from now on. -/
def forgetSealKeys (l : Delivery β σ) : Delivery β σ :=
  let sealed := l.unacked.filter fun _ u => u.sealKey.isSome
  { l with unacked := sealed.foldl (init := l.unacked) fun unacked number _ =>
      unacked.modify number ({ · with sealKey := none }) }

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
    let isNew := !l.ahead.contains number
    let waiting := if isNew && number < l.askedTo then l.waiting - 1 else l.waiting
    if number > next then
      let isFragment := type == dataFragment
      let limit := if isFragment then maxIncomingChunk else maxCustom
      if (number - next).toNat ≥ deliveryWindow || WireBytes.size data > limit
          || (isFragment && fragLimit == 0) then (l, .invalid)
      else if !isNew then (l, .duplicate)
      else if (number - next).toNat > aheadLimit then (l, .early false)
      else
        match l.ahead.insert number (type, data) with
        | (ahead, none) => ({ l with ahead, waiting }, .early true)
        | (_, some _) => (l, .early false)
    else
      let taken :=
        { l with received := next, ahead := l.ahead.erase next, waiting
                 fragment := .empty, inFragment := false, fragmentBad := false }
      if type != dataFragment then
        (taken, if WireBytes.size data > maxCustom then .invalid else .deliver type data)
      else if WireBytes.isEmpty data then
        if !l.inFragment || l.fragmentBad || fragLimit == 0 then (taken, .invalid)
        else
          match assemble l.fragment.data with
          | some (innerKind, innerData) => (taken, .deliver innerKind innerData)
          | none => (taken, .invalid)
      else
        let tooLong := l.fragmentBad || WireBytes.size data > maxIncomingChunk
          || l.fragment.size + WireBytes.size data > min fragLimit maxFragmentBuffer
        match if tooLong then none else l.fragment.append? data with
        | some fragment => ({ taken with fragment, inFragment := true }, .fragmentAck)
        | none => ({ taken with inFragment := true, fragmentBad := true }, .invalid)

/-- True when a buffered out-of-order packet is immediately ready to deliver. -/
def hasReadyAhead (l : Delivery β σ) : Bool :=
  l.received.toNat < maxSeq && l.ahead.contains (l.received + 1)

/-- Get the early packet that is next now. Pass it to `receive` to take it. -/
def nextAhead (l : Delivery β σ) : Option (UInt64 × UInt8 × β) :=
  if l.received.toNat ≥ maxSeq then none
  else (l.ahead.get? (l.received + 1)).map fun (type, data) => (l.received + 1, type, data)

/-- Deadline when the oldest unacknowledged packet times out. -/
def timeoutDue (l : Delivery β σ) : Option Time :=
  l.unacked.minEntry?.map fun (_, u) => u.added + deliveryTimeout

/-- Get the time when the member should have acknowledged the oldest packet. If it takes longer, the
packet got lost. toxcore only asks for one packet a second, and only when a later one arrives. We
wait twice as long each time that we send it again. -/
def answerDue (l : Delivery β σ) : Option Time :=
  l.unacked.minEntry?.map fun (_, u) =>
    let since := l.ackedAt.elim u.added (max u.added)
    let first := since + l.answerTime
    if u.lastSent < first then first else u.lastSent + u.lastSent.since since

/-- Soonest retransmission deadline across all unacknowledged packets. -/
def resendDue (l : Delivery β σ) : Option Time :=
  l.answerDue.map fun due => l.resendAt.elim due (min due)

/-- Check if we are about to send a packet for the third time or more. -/
def isLate (l : Delivery β σ) (now : Time) : Bool :=
  l.unacked.foldl (init := false) fun late _ u =>
    late || (u.tries > 0 && u.retryAt?.any (· ≤ now))

/-- Return all unacknowledged packets due for retransmission at `now`, advancing
each retry counter so the next `resendDue` is strictly after `now` or `none`. -/
def resend (l : Delivery β σ) (now : Time) : Delivery β σ × Array (Outgoing β σ) :=
  if !l.resendDue.any (· ≤ now) then (l, #[])
  else
    let oldest := match l.unacked.minEntry?, l.answerDue with
      | some (number, _), some due =>
        if due ≤ now then #[number] ++ l.fragmentsAfter number else #[]
      | _, _ => #[]
    l.unacked.foldl (init := ({ l with resendAt := none }, #[])) fun (cur, out) number u =>
      let isDue := u.retryAt?.any (· ≤ now)
      if isDue || oldest.contains number then
        let tries := if isDue then advanceTries u.added now u.tries else u.tries
        let u' := { u with tries, lastSent := now }
        ( { cur with
            unacked := cur.unacked.modify number (fun _ => u')
            resendAt := Time.earliest cur.resendAt u'.retryAt? }
        , out.push ⟨number, u.type, u.data, u.sealKey⟩ )
      else ({ cur with resendAt := Time.earliest cur.resendAt u.retryAt? }, out)

def unackedBytes (l : Delivery β σ) : Nat :=
  l.unacked.foldl (init := 0) fun n _ u => n + WireBytes.size u.data

def aheadBytes (l : Delivery β σ) : Nat :=
  l.ahead.foldl (init := 0) fun n _ (_, d) => n + WireBytes.size d

def fragmentBytes (l : Delivery β σ) : Nat :=
  l.fragment.size

end Delivery

end Tox.Group
