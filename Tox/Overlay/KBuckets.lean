import Tox.Overlay.ClientList

/-!
K-buckets storing DHT nodes close to a base key.

The bucket index is the number of leading bits shared with the base key (0 to
255). All 256 buckets are kept, matching `doc/differences.md`.
-/

namespace Tox.Overlay

open Crypto

/-- Number of buckets in a DHT routing table (one per possible shared-prefix length). -/
def bucketCount : Nat := 256

/-- Array of 256 K-buckets, each bounded at `bucketSize` nodes. -/
structure KBuckets (β : Type) [WireBytes β] (α : Type) where
  base : PublicKey β .node
  bucketSize : Nat
  buckets : Array (ClientList β α)
  size_eq : buckets.size = bucketCount

namespace KBuckets

section Basic

variable {β α : Type} [WireBytes β]

def empty (base : PublicKey β .node) (bucketSize : Nat) : KBuckets β α :=
  ⟨base, bucketSize, Array.replicate bucketCount (.empty base bucketSize), by simp⟩

def size (b : KBuckets β α) : Nat :=
  b.buckets.foldl (· + ·.size) 0

/-- Apply `f` to every stored value. -/
def map (b : KBuckets β α) (f : PublicKey β .node → α → α) : KBuckets β α :=
  { b with
    buckets := b.buckets.map (·.map f)
    size_eq := by simp [b.size_eq] }

/-- All stored nodes, nearest bucket first and nearest-first within each bucket. -/
def entries (b : KBuckets β α) : Array (PublicKey β .node × α) :=
  b.buckets.foldr (fun l acc => if l.entries.isEmpty then acc else acc ++ l.entries) #[]

/-- True when `p` holds for a stored node. -/
def any (b : KBuckets β α) (p : PublicKey β .node × α → Bool) : Bool :=
  b.buckets.any (·.entries.any p)

/-- Nodes of the two buckets that are furthest from the base key. -/
def farEntries (b : KBuckets β α) : Array (PublicKey β .node × α) :=
  ((b.buckets.filter (·.size != 0)).extract 0 2).flatMap (·.entries)

end Basic

section Distance

variable {β σ α : Type} [WireBytes β] [Primitives β σ]

private def bucket? (b : KBuckets β α) (key : PublicKey β .node) : Option (ClientList β α) :=
  PublicKey.bucketIndex? b.base key >>= (b.buckets[·]?)

/-- Update the bucket for `key` (no-op for the base key or out-of-range index). -/
def update (b : KBuckets β α) (key : PublicKey β .node)
    (f : ClientList β α → ClientList β α) : KBuckets β α :=
  match PublicKey.bucketIndex? b.base key with
  | some i =>
    if h : i < b.buckets.size then
      { b with
        buckets := b.buckets.set i (f b.buckets[i]) h
        size_eq := by simp [b.size_eq] }
    else b
  | none => b

def find? (b : KBuckets β α) (key : PublicKey β .node) : Option α :=
  b.bucket? key >>= (·.find? key)

def modify (b : KBuckets β α) (key : PublicKey β .node) (f : α → α) : KBuckets β α :=
  b.update key (·.modify key f)

/-- True when the bucket for `key` is full (false for the base key). -/
def bucketFull (b : KBuckets β α) (key : PublicKey β .node) : Bool :=
  (b.bucket? key).any (·.isFull)

/-- All entries in the bucket for `key`. -/
def bucketEntries (b : KBuckets β α) (key : PublicKey β .node) : Array (PublicKey β .node × α) :=
  ((b.bucket? key).map (·.entries)).getD #[]

def remove (b : KBuckets β α) (key : PublicKey β .node) : KBuckets β α :=
  b.update key (·.remove key)

end Distance

end KBuckets

end Tox.Overlay
