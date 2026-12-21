import Tox.Base.Time

/-!
Fixed-size ring buffer of pending requests waiting for a response. Each new
request takes the next slot and overwrites the oldest entry when full. Callers
should call `peek?` before decrypting an untrusted response and `erase` only
after authentication succeeds.
-/

namespace Tox

/-- Opaque 64-bit identifier matching a request to its response. -/
structure RequestId where
  value : UInt64
  deriving DecidableEq, Ord, Hashable, Repr, Inhabited

/-- One occupied entry in a pending request table. -/
structure PendingSlot (α : Type) where
  id : RequestId
  sent : Time
  value : α
  deriving Repr

/-- Pending request table holding at most `cap` values of type `α`. -/
structure Pending (cap : Nat) (α : Type) where
  private mk ::
  timeout : Duration
  private slots : Array (Option (PendingSlot α))
  private size_eq : slots.size = cap
  private cursor : Nat

namespace Pending

def empty (timeout : Duration) : Pending cap α :=
  ⟨timeout, Array.replicate cap none, by simp, 0⟩

/-- Number of currently occupied slots (including expired ones not yet reused). -/
def occupied (p : Pending cap α) : Nat :=
  p.slots.foldl (fun n s => if s.isSome then n + 1 else n) 0

/-- Insert a pending request and return the assigned non-zero ID. The slot index
is encoded modulo `cap` without wrapping past `UInt64.max`. When `cap` is 0, the
table stays empty and returns ID 0. -/
def add (p : Pending cap α) (now : Time) (random : UInt64) (value : α) :
    RequestId × Pending cap α :=
  if h : 0 < cap then
    let index := p.cursor % cap
    let hi : index < p.slots.size := by
      rw [p.size_eq]
      exact Nat.mod_lt _ h
    let maxU64 : Nat := 18446744073709551615
    let base := (random.toNat / cap) * cap
    let raw := if base + index ≤ maxU64 then base + index else index
    let chosen := if raw == 0 then (if cap ≤ maxU64 then cap else 0) else raw
    let id : RequestId := ⟨chosen.toUInt64⟩
    let slots := p.slots.set index (some ⟨id, now, value⟩) hi
    let nextCursor := (index + 1) % cap
    (id, ⟨p.timeout, slots, by simp [slots, p.size_eq], nextCursor⟩)
  else
    (⟨0⟩, p)

/-- Look up a live pending request without removing it. -/
def peek? (p : Pending cap α) (now : Time) (id : RequestId) : Option α :=
  if 0 < cap then
    let index := id.value.toNat % cap
    match p.slots[index]? with
    | some (some slot) =>
      if slot.id == id && now.since slot.sent < p.timeout then some slot.value
      else none
    | _ => none
  else none

/-- Forget the requests with this value. -/
def remove (p : Pending cap α) (isUnwanted : α → Bool) : Pending cap α :=
  let slots := p.slots.map (·.filter (!isUnwanted ·.value))
  ⟨p.timeout, slots, by simp [slots, p.size_eq], p.cursor⟩

/-- Remove a pending request if the slot still holds `id`. -/
def erase (p : Pending cap α) (id : RequestId) : Pending cap α :=
  if h : 0 < cap then
    let index := id.value.toNat % cap
    let hi : index < p.slots.size := by
      rw [p.size_eq]
      exact Nat.mod_lt _ h
    match p.slots[index] with
    | some slot =>
      if slot.id == id then
        let slots := p.slots.set index none hi
        ⟨p.timeout, slots, by simp [slots, p.size_eq], p.cursor⟩
      else p
    | none => p
  else p

end Pending

end Tox
