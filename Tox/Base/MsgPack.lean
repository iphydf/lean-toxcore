/-!
Minimal MessagePack encoder and decoder. The engine uses MessagePack for inputs
and outputs across the C boundary, and save files use it to store groups.

Writers append to a byte array. Readers take a byte array and a position,
returning the value and the next position.
-/

namespace Tox.MsgPack

/-- Append `n` as `size` bytes, big endian. -/
private def be (b : ByteArray) : Nat → Nat → ByteArray
  | 0, _ => b
  | k + 1, n => be (b.push (n >>> (8 * k)).toUInt8) k n

def nil (b : ByteArray) : ByteArray :=
  b.push 0xc0

def bool (b : ByteArray) (x : Bool) : ByteArray :=
  b.push (if x then 0xc3 else 0xc2)

/-- Pack an unsigned integer in the shortest MessagePack form. Values of 2^64 or
more wrap. -/
def uint (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then b.push n.toUInt8
  else if n < 256 then be (b.push 0xcc) 1 n
  else if n < 65536 then be (b.push 0xcd) 2 n
  else if n < 4294967296 then be (b.push 0xce) 4 n
  else be (b.push 0xcf) 8 n

/-- Pack a byte array. If `data` exceeds 2^32 - 1 bytes, emit nil instead. -/
def bin (b : ByteArray) (data : ByteArray) : ByteArray :=
  if data.size < 256 then be (b.push 0xc4) 1 data.size ++ data
  else if data.size < 65536 then be (b.push 0xc5) 2 data.size ++ data
  else if data.size < 4294967296 then be (b.push 0xc6) 4 data.size ++ data
  else nil b

/-- Pack an array header for `n` elements (values of 2^32 or more wrap). -/
def array (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 16 then b.push (0x90 + n.toUInt8)
  else if n < 65536 then be (b.push 0xdc) 2 n
  else be (b.push 0xdd) 4 n

/-- Read `size` bytes as a big-endian unsigned integer. -/
private def readBe (data : ByteArray) (pos size : Nat) : Option (Nat × Nat) :=
  go size pos 0
where
  go : Nat → Nat → Nat → Option (Nat × Nat)
    | 0, p, acc => some (acc, p)
    | k + 1, p, acc =>
      match data[p]? with
      | some byte => go k (p + 1) (acc <<< 8 ||| byte.toNat)
      | none => none

/-- Read an unsigned integer of any width (including non-negative signed tags). -/
def uint? (data : ByteArray) (pos : Nat) : Option (Nat × Nat) := do
  let tag ← data[pos]?
  if tag < 128 then some (tag.toNat, pos + 1)
  else if tag == 0xcc then readBe data (pos + 1) 1
  else if tag == 0xcd then readBe data (pos + 1) 2
  else if tag == 0xce then readBe data (pos + 1) 4
  else if tag == 0xcf then readBe data (pos + 1) 8
  else if tag == 0xd0 then
    let (n, p) ← readBe data (pos + 1) 1
    if n < 0x80 then some (n, p) else none
  else if tag == 0xd1 then
    let (n, p) ← readBe data (pos + 1) 2
    if n < 0x8000 then some (n, p) else none
  else if tag == 0xd2 then
    let (n, p) ← readBe data (pos + 1) 4
    if n < 0x8000_0000 then some (n, p) else none
  else if tag == 0xd3 then
    let (n, p) ← readBe data (pos + 1) 8
    if n < 0x8000_0000_0000_0000 then some (n, p) else none
  else none

def u8? (data : ByteArray) (pos : Nat) : Option (UInt8 × Nat) := do
  let (n, p) ← uint? data pos
  if n < 256 then some (n.toUInt8, p) else none

def u16? (data : ByteArray) (pos : Nat) : Option (UInt16 × Nat) := do
  let (n, p) ← uint? data pos
  if n < 65536 then some (n.toUInt16, p) else none

def u32? (data : ByteArray) (pos : Nat) : Option (UInt32 × Nat) := do
  let (n, p) ← uint? data pos
  if n < 4294967296 then some (n.toUInt32, p) else none

def u64? (data : ByteArray) (pos : Nat) : Option (UInt64 × Nat) := do
  let (n, p) ← uint? data pos
  if n < 18446744073709551616 then some (n.toUInt64, p) else none

def bool? (data : ByteArray) (pos : Nat) : Option (Bool × Nat) := do
  let tag ← data[pos]?
  if tag == 0xc2 then some (false, pos + 1)
  else if tag == 0xc3 then some (true, pos + 1)
  else none

def nil? (data : ByteArray) (pos : Nat) : Option Nat := do
  if (← data[pos]?) == 0xc0 then some (pos + 1) else none

private def binHeader? (data : ByteArray) (pos : Nat) : Option (Nat × Nat) := do
  let tag ← data[pos]?
  let (size, p) ←
    if tag == 0xc4 then readBe data (pos + 1) 1
    else if tag == 0xc5 then readBe data (pos + 1) 2
    else if tag == 0xc6 then readBe data (pos + 1) 4
    else none
  if size ≤ data.size - p then some (size, p) else none

def bin? (data : ByteArray) (pos : Nat) : Option (ByteArray × Nat) := do
  let (size, p) ← binHeader? data pos
  some (data.extract p (p + size), p + size)

/-- Read an array header and return the element count. Fails if fewer bytes
remain than elements, because every MessagePack value takes at least one byte. -/
def array? (data : ByteArray) (pos : Nat) : Option (Nat × Nat) := do
  let tag ← data[pos]?
  let (count, p) ←
    if 0x90 ≤ tag && tag < 0xa0 then some ((tag - 0x90).toNat, pos + 1)
    else if tag == 0xdc then readBe data (pos + 1) 2
    else if tag == 0xdd then readBe data (pos + 1) 4
    else none
  if count ≤ data.size - p then some (count, p) else none

private def advance (data : ByteArray) (pos n : Nat) : Option Nat :=
  if n ≤ data.size - pos then some (pos + n) else none

private def skipMany (step : Nat → Option Nat) : Nat → Nat → Option Nat
  | 0, pos => some pos
  | k + 1, pos =>
    match step pos with
    | some next => skipMany step k next
    | none => none

/-- Skip one MessagePack value at `pos` without copying payloads. Returns `none`
on malformed data or when nesting exceeds `depth`. -/
def skip? (data : ByteArray) (pos : Nat) : (depth : Nat) → Option Nat
  | 0 => none
  | depth + 1 => do
    let tag ← data[pos]?
    let p := pos + 1
    if tag < 0x80 || tag ≥ 0xe0 || tag == 0xc0 || tag == 0xc2 || tag == 0xc3 then
      some p
    else if tag < 0x90 then
      let items := (tag - 0x80).toNat * 2
      if items ≤ data.size - p then skipMany (fun q => skip? data q depth) items p else none
    else if tag < 0xa0 then
      let items := (tag - 0x90).toNat
      if items ≤ data.size - p then skipMany (fun q => skip? data q depth) items p else none
    else if tag < 0xc0 then
      advance data p (tag - 0xa0).toNat
    else if tag == 0xc4 || tag == 0xd9 then
      let (n, q) ← readBe data p 1; advance data q n
    else if tag == 0xc5 || tag == 0xda then
      let (n, q) ← readBe data p 2; advance data q n
    else if tag == 0xc6 || tag == 0xdb then
      let (n, q) ← readBe data p 4; advance data q n
    else if tag == 0xc7 then
      let (n, q) ← readBe data p 1; advance data q (n + 1)
    else if tag == 0xc8 then
      let (n, q) ← readBe data p 2; advance data q (n + 1)
    else if tag == 0xc9 then
      let (n, q) ← readBe data p 4; advance data q (n + 1)
    else if tag == 0xcc || tag == 0xd0 then advance data p 1
    else if tag == 0xcd || tag == 0xd1 || tag == 0xd4 then advance data p 2
    else if tag == 0xd5 then advance data p 3
    else if tag == 0xca || tag == 0xce || tag == 0xd2 then advance data p 4
    else if tag == 0xd6 then advance data p 5
    else if tag == 0xcb || tag == 0xcf || tag == 0xd3 then advance data p 8
    else if tag == 0xd7 then advance data p 9
    else if tag == 0xd8 then advance data p 17
    else if tag == 0xdc then
      let (n, q) ← readBe data p 2
      if n ≤ data.size - q then skipMany (fun r => skip? data r depth) n q else none
    else if tag == 0xdd then
      let (n, q) ← readBe data p 4
      if n ≤ data.size - q then skipMany (fun r => skip? data r depth) n q else none
    else if tag == 0xde then
      let (n, q) ← readBe data p 2
      if n * 2 ≤ data.size - q then skipMany (fun r => skip? data r depth) (n * 2) q else none
    else if tag == 0xdf then
      let (n, q) ← readBe data p 4
      if n * 2 ≤ data.size - q then skipMany (fun r => skip? data r depth) (n * 2) q else none
    else none

/-- Read an array header of exactly `size` elements. -/
def arrayOf? (data : ByteArray) (pos size : Nat) : Option Nat := do
  let (n, p) ← array? data pos
  if n == size then some p else none

end Tox.MsgPack
