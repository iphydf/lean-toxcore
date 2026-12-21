import Tox.Base.BoundedArray
import Tox.Base.WireBytes

/-!
Two-kind binary format combinators over `WireBytes`.

A `Codec β .bounded α` knows where it ends and may be followed by another
format. A `Codec β .toEnd α` reads to the end of the current `[pos, stop)`
window and cannot appear on the left of `pair`, as a tag, or as an element of
`array` or `untilEnd`.

Decoding carries a `(pos, stop)` cursor into `data : β`, so integer readers,
`const`, `dispatch`, and `trailed` perform no buffer copies on `ByteArray`.
-/

namespace Tox

/-- Whether a format is self-delimiting or reads to the end of the window. -/
inductive Span where
  | bounded
  | toEnd
  deriving DecidableEq, Repr

/-- A binary format for `α` over wire bytes `β`. -/
structure Codec (β : Type) (span : Span) (α : Type) where
  put : α → β → β
  get : β → Nat → Nat → Option (α × Nat)

/-- Shorthand for a self-delimiting format. -/
abbrev BoundedCodec (β α : Type) := Codec β .bounded α

/-- Shorthand for a format that reads to the end of the current window. -/
abbrev EndCodec (β α : Type) := Codec β .toEnd α

/-- Types with a canonical wire format over `β`. -/
class Wire (β : Type) (α : Type) (span : outParam Span) where
  codec : Codec β span α

namespace Codec

variable {β : Type}

/-- Encode a value starting from `WireBytes.empty`. -/
@[inline] def encode [WireBytes β] (c : Codec β s α) (a : α) : β :=
  c.put a WireBytes.empty

/-- Decode a value from all of `data`, failing if any bytes remain. -/
@[inline] def decode [WireBytes β] (c : Codec β s α) (data : β) : Option α :=
  let len := WireBytes.size data
  match c.get data 0 len with
  | some (a, pos) => if pos = len then some a else none
  | none => none

/-- Decode a value starting at `pos` up to `WireBytes.size data`. -/
@[inline] def getFrom [WireBytes β] (c : Codec β s α) (data : β) (pos : Nat) : Option (α × Nat) :=
  c.get data pos (WireBytes.size data)

/-- Lift a bounded format to an end-reading format that rejects trailing bytes. -/
@[inline] def toEnd (c : Codec β .bounded α) : Codec β .toEnd α where
  put := c.put
  get data pos stop :=
    match c.get data pos stop with
    | some (a, pos') => if pos' = stop then some (a, pos') else none
    | none => none

/-- Zero-byte format returning `a`. -/
@[inline] def unit (a : α) : Codec β .bounded α where
  put _ acc := acc
  get _ pos stop := if pos ≤ stop then some (a, pos) else none

/-- Format that always fails to decode and writes nothing. -/
@[inline] def fail : Codec β s α where
  put _ acc := acc
  get _ _ _ := none

@[inline] def u8 [WireBytes β] : Codec β .bounded UInt8 where
  put x acc := WireBytes.push acc x
  get data pos stop :=
    if pos < stop then
      (WireBytes.byteAt? data pos).map (·, pos + 1)
    else none

/-- Big-endian `UInt16`. -/
@[inline] def u16 [WireBytes β] : Codec β .bounded UInt16 where
  put x acc := WireBytes.push (WireBytes.push acc (x >>> 8).toUInt8) x.toUInt8
  get data pos stop :=
    if pos + 2 ≤ stop then do
      let b0 ← WireBytes.byteAt? data pos
      let b1 ← WireBytes.byteAt? data (pos + 1)
      some (b0.toUInt16 <<< 8 ||| b1.toUInt16, pos + 2)
    else none

/-- Big-endian `UInt32`. -/
@[inline] def u32 [WireBytes β] : Codec β .bounded UInt32 where
  put x acc :=
    let acc := WireBytes.push acc (x >>> 24).toUInt8
    let acc := WireBytes.push acc (x >>> 16).toUInt8
    let acc := WireBytes.push acc (x >>> 8).toUInt8
    WireBytes.push acc x.toUInt8
  get data pos stop :=
    if pos + 4 ≤ stop then do
      let b0 ← WireBytes.byteAt? data pos
      let b1 ← WireBytes.byteAt? data (pos + 1)
      let b2 ← WireBytes.byteAt? data (pos + 2)
      let b3 ← WireBytes.byteAt? data (pos + 3)
      some
        ( b0.toUInt32 <<< 24 ||| b1.toUInt32 <<< 16
            ||| b2.toUInt32 <<< 8 ||| b3.toUInt32
        , pos + 4 )
    else none

/-- Big-endian `UInt64`. -/
@[inline] def u64 [WireBytes β] : Codec β .bounded UInt64 where
  put x acc := u32.put x.toUInt32 (u32.put (x >>> 32).toUInt32 acc)
  get data pos stop := do
    let (hi, pos) ← u32.get data pos stop
    let (lo, pos) ← u32.get data pos stop
    some (hi.toUInt64 <<< 32 ||| lo.toUInt64, pos)

/-- Little-endian `UInt16`. -/
@[inline] def u16le [WireBytes β] : Codec β .bounded UInt16 where
  put x acc := WireBytes.push (WireBytes.push acc x.toUInt8) (x >>> 8).toUInt8
  get data pos stop :=
    if pos + 2 ≤ stop then do
      let b0 ← WireBytes.byteAt? data pos
      let b1 ← WireBytes.byteAt? data (pos + 1)
      some (b0.toUInt16 ||| b1.toUInt16 <<< 8, pos + 2)
    else none

/-- Little-endian `UInt32`. -/
@[inline] def u32le [WireBytes β] : Codec β .bounded UInt32 where
  put x acc := u16le.put (x >>> 16).toUInt16 (u16le.put x.toUInt16 acc)
  get data pos stop := do
    let (lo, pos) ← u16le.get data pos stop
    let (hi, pos) ← u16le.get data pos stop
    some (lo.toUInt32 ||| hi.toUInt32 <<< 16, pos)

/-- Little-endian `UInt64`. -/
@[inline] def u64le [WireBytes β] : Codec β .bounded UInt64 where
  put x acc := u32le.put (x >>> 32).toUInt32 (u32le.put x.toUInt32 acc)
  get data pos stop := do
    let (lo, pos) ← u32le.get data pos stop
    let (hi, pos) ← u32le.get data pos stop
    some (lo.toUInt64 ||| hi.toUInt64 <<< 32, pos)

/-- Exactly `n` wire bytes (literal or symbolic). -/
@[inline] def fixed [WireBytes β] (n : Nat) : Codec β .bounded (Fixed β n) where
  put x acc := WireBytes.append acc x.data
  get data pos stop :=
    if pos + n ≤ stop then
      (Fixed.slice? data pos n).map (·, pos + n)
    else none

/-- Exactly `n` concrete literal bytes. -/
@[inline] def bytes [WireBytes β] (n : Nat) : Codec β .bounded (Bytes n) where
  put x acc := WireBytes.append acc (WireBytes.ofBytes x.data)
  get data pos stop :=
    if pos + n ≤ stop && pos + n ≤ WireBytes.size data then do
      let raw ← WireBytes.toBytes? (WireBytes.slice data pos (pos + n))
      let b ← Bytes.ofByteArray? raw
      some (b, pos + n)
    else none

/-- All remaining wire bytes up to `stop`. -/
@[inline] def rest [WireBytes β] : Codec β .toEnd β where
  put x acc := WireBytes.append acc x
  get data pos stop :=
    if pos ≤ stop && stop ≤ WireBytes.size data then
      some (WireBytes.slice data pos stop, stop)
    else none

/-- All remaining bytes as concrete literal bytes. -/
@[inline] def litRest [WireBytes β] : Codec β .toEnd ByteArray where
  put x acc := WireBytes.append acc (WireBytes.ofBytes x)
  get data pos stop :=
    if pos ≤ stop && stop ≤ WireBytes.size data then
      (WireBytes.toBytes? (WireBytes.slice data pos stop)).map (·, stop)
    else none

/-- A length-prefixed slice of at most `maxLen` wire bytes. -/
def lenPrefixed [WireBytes β] (len : Codec β .bounded Nat) (maxLen : Nat) :
    Codec β .bounded β where
  put x acc := WireBytes.append (len.put (WireBytes.size x) acc) x
  get data pos stop := do
    let (n, pos') ← len.get data pos stop
    guard (n ≤ maxLen && pos' + n ≤ stop && pos' + n ≤ WireBytes.size data)
    some (WireBytes.slice data pos' (pos' + n), pos' + n)

/-- A fixed literal byte. -/
@[inline] def const [WireBytes β] (byte : UInt8) : Codec β .bounded Unit where
  put _ acc := WireBytes.push acc byte
  get data pos stop :=
    if pos < stop then
      match WireBytes.byteAt? data pos with
      | some b => if b = byte then some ((), pos + 1) else none
      | none => none
    else none

/-- Sequence two formats. Only a bounded format may come first. -/
@[inline] def pair (a : Codec β .bounded α) (b : Codec β s γ) : Codec β s (α × γ) where
  put x acc := b.put x.2 (a.put x.1 acc)
  get data pos stop :=
    match a.get data pos stop with
    | some (x, pos') =>
      match b.get data pos' stop with
      | some (y, pos'') => some ((x, y), pos'')
      | none => none
    | none => none

@[inherit_doc] infixr:35 " ×ᶜ " => pair

/-- Convert the decoded value to another type, preserving `span`. -/
@[inline] def map (c : Codec β s α) (to : α → γ) (back : γ → α) : Codec β s γ where
  put x acc := c.put (back x) acc
  get data pos stop :=
    (c.get data pos stop).map fun (x, pos') => (to x, pos')

/-- Same as `map`, except `to` may reject decoded values. -/
@[inline] def filterMap (c : Codec β s α) (to : α → Option γ) (back : γ → α) : Codec β s γ where
  put x acc := c.put (back x) acc
  get data pos stop :=
    match c.get data pos stop with
    | some (x, pos') => (to x).map (·, pos')
    | none => none

/-- Decode `c` and also return the exact wire slice consumed (for signature
verification over non-canonical encodings). Encoding writes the supplied raw
slice. -/
@[inline] def withRaw [WireBytes β] (c : Codec β s α) : Codec β s (α × β) where
  put x acc := WireBytes.append acc x.2
  get data pos stop :=
    match c.get data pos stop with
    | some (x, pos') => some ((x, WireBytes.slice data pos pos'), pos')
    | none => none

/-- Encode or decode one constructor of a sum type. -/
@[inline] def case (c : Codec β s γ) (wrap : γ → α) (unwrap? : α → Option γ) : Codec β s α where
  put x acc :=
    match unwrap? x with
    | some y => c.put y acc
    | none => acc
  get data pos stop :=
    (c.get data pos stop).map fun (y, pos') => (wrap y, pos')

/-- A bounded tag followed by the format chosen by that tag. -/
@[inline] def tagged (tag : Codec β .bounded τ) (of : α → τ) (body : τ → Codec β s α) :
    Codec β s α where
  put x acc := (body (of x)).put x (tag.put (of x) acc)
  get data pos stop :=
    match tag.get data pos stop with
    | some (t, pos') => (body t).get data pos' stop
    | none => none

/-- Peek the next literal byte without consuming it and select a format. -/
@[inline] def dispatch [WireBytes β] (of : α → UInt8) (body : UInt8 → Codec β s α) :
    Codec β s α where
  put x acc := (body (of x)).put x acc
  get data pos stop :=
    if pos < stop then
      match WireBytes.byteAt? data pos with
      | some b => (body b).get data pos stop
      | none => none
    else none

/-- `body` in `[pos, stop - n)`, then `trailer` in `[stop - n, stop)`. Narrows
`stop` without copying `data`. -/
def trailed (n : Nat) (body : Codec β s₁ α) (trailer : Codec β s₂ γ) :
    Codec β .toEnd (α × γ) where
  put x acc := trailer.put x.2 (body.put x.1 acc)
  get data pos stop :=
    if pos + n ≤ stop then
      let split := stop - n
      match body.get data pos split with
      | some (x, pos') =>
        if pos' = split then
          match trailer.get data split stop with
          | some (y, pos'') =>
            if pos'' = stop then some ((x, y), pos'') else none
          | none => none
        else none
      | none => none
    else none

/-- Repeated bounded elements up to `stop` (at most `max` elements). -/
def untilEnd (max : Nat) (elem : Codec β .bounded α) : Codec β .toEnd (Array α) where
  put xs acc := xs.foldl (fun acc x => elem.put x acc) acc
  get data pos stop := go data stop max pos #[]
where
  go (data : β) (stop : Nat) : Nat → Nat → Array α → Option (Array α × Nat)
    | 0, pos, acc => if pos = stop then some (acc, pos) else none
    | n + 1, pos, acc =>
      if pos = stop then some (acc, pos)
      else
        match elem.get data pos stop with
        | some (x, pos') => go data stop n pos' (acc.push x)
        | none => none

/-- Repeated bounded elements up to `stop`, stored in a `BoundedArray cap`. -/
def untilEndBounded (cap : Nat) (elem : Codec β .bounded α) : Codec β .toEnd (BoundedArray cap α) :=
  (untilEnd cap elem).filterMap BoundedArray.ofArray? (·.items)

/-- Decode up to `cap` bounded elements, stopping early on `cap` or end of data.
Used for save sections that truncate excess entries instead of dropping all. -/
def decodePrefix [WireBytes β] (cap : Nat) (elem : Codec β .bounded α) (data : β) :
    BoundedArray cap α :=
  BoundedArray.truncate (go (WireBytes.size data) cap 0 #[])
where
  go (stop : Nat) : Nat → Nat → Array α → Array α
    | 0, _, acc => acc
    | n + 1, pos, acc =>
      if pos ≥ stop then acc
      else
        match elem.get data pos stop with
        | some (x, pos') =>
          if pos' > pos then go stop n pos' (acc.push x) else acc
        | none => acc

/-- Exactly `n` bounded elements. -/
def replicate (n : Nat) (elem : Codec β .bounded α) : Codec β .bounded (Array α) where
  put xs acc := (xs.extract 0 n).foldl (fun acc x => elem.put x acc) acc
  get data pos stop :=
    go data stop n pos (Array.emptyWithCapacity (min n (stop - pos)))
where
  go (data : β) (stop : Nat) : Nat → Nat → Array α → Option (Array α × Nat)
    | 0, pos, acc => some (acc, pos)
    | k + 1, pos, acc =>
      match elem.get data pos stop with
      | some (x, pos') => go data stop k pos' (acc.push x)
      | none => none

/-- A bounded element count followed by that many bounded elements. Preallocates
at most `stop - pos` slots to avoid untrusted-count allocations. -/
def array (count : Codec β .bounded Nat) (elem : Codec β .bounded α) :
    Codec β .bounded (Array α) where
  put xs acc := xs.foldl (fun acc x => elem.put x acc) (count.put xs.size acc)
  get data pos stop :=
    match count.get data pos stop with
    | some (n, pos') =>
      if n ≤ stop - pos' then (replicate n elem).get data pos' stop
      else none
    | none => none

/-- A bounded element count followed by at most `cap` bounded elements. -/
def bounded (cap : Nat) (count : Codec β .bounded Nat) (elem : Codec β .bounded α) :
    Codec β .bounded (BoundedArray cap α) :=
  let checked := count.filterMap (fun n => if n ≤ cap then some n else none) id
  (array checked elem).filterMap BoundedArray.ofArray? (·.items)

end Codec

instance [WireBytes β] : Wire β UInt8 .bounded := ⟨Codec.u8⟩
instance [WireBytes β] : Wire β UInt16 .bounded := ⟨Codec.u16⟩
instance [WireBytes β] : Wire β UInt32 .bounded := ⟨Codec.u32⟩
instance [WireBytes β] : Wire β UInt64 .bounded := ⟨Codec.u64⟩
instance [WireBytes β] : Wire β (Fixed β n) .bounded := ⟨Codec.fixed n⟩
instance [WireBytes β] : Wire β (Bytes n) .bounded := ⟨Codec.bytes n⟩
instance [Wire β α .bounded] [Wire β γ s] : Wire β (α × γ) s := ⟨Wire.codec ×ᶜ Wire.codec⟩

/-- Encode a value using its canonical `Wire` instance. -/
@[inline] def Wire.encode [WireBytes β] [Wire β α s] (a : α) : β :=
  (Wire.codec (β := β) (α := α)).encode a

/-- Decode a value using its canonical `Wire` instance. -/
@[inline] def Wire.decode [WireBytes β] [Wire β α s] (data : β) : Option α :=
  (Wire.codec (β := β) (α := α)).decode data

end Tox
