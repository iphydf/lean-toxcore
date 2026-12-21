import Test.Check
import Tox.Base.Pending

/-! Unit tests for `Tox.Pending`. -/

open Tox Test

def maxU64 : UInt64 := 0xffff_ffff_ffff_ffff

def table : Pending 4 String :=
  .empty (.seconds 5)

def at_ (seconds : Nat) : Time :=
  .ofSeconds seconds

/-- Look up a request and remove it. -/
def _root_.Tox.Pending.take (p : Pending cap String) (now : Time) (id : RequestId) :
    Option (String × Pending cap String) :=
  (p.peek? now id).map fun v => (v, p.erase id)

def value (r : Option (String × Pending cap String)) : Option String :=
  r.map (·.1)

def main : IO UInt32 :=
  let (a, p) := table.add (at_ 0) 0x1234567890abcdef "a"
  let (b, p) := p.add (at_ 1) 0x1234567890abcdef "b"
  let peek1 := p.peek? (at_ 2) a
  let peek2 := p.peek? (at_ 2) a
  let wrongErase := p.erase ⟨a.value + 4⟩
  let emptyErase := p.erase ⟨a.value + 2⟩
  let erasedA := p.erase a
  let afterA := (p.take (at_ 2) a).map (·.2) |>.getD p
  let (_, p3) := p.add (at_ 3) 99 "c"
  let (_, p4) := p3.add (at_ 3) 99 "d"
  let (eId, p5) := p4.add (at_ 3) 99 "e"
  let (_, p6) := p5.add (at_ 3) 99 "f"
  let staleErase := p5.erase a
  let (z0, pz) := table.add (at_ 0) 0 "z0"
  let (z1, _) := pz.add (at_ 0) 0 "z1"
  let (zRound, _) := table.add (at_ 0) 3 "zr"
  let empty0 : Pending 0 String := .empty (.seconds 5)
  let (id0, p0) := empty0.add (at_ 0) 5 "a"
  -- Test non-power-of-two cap 6 at UInt64.max (2^64 - 1 = 3 mod 6). The guard
  -- keeps slots 4 and 5 from wrapping into slots 0 and 1.
  let (ids6, pCap6) := (List.range 6).foldl
    (init := (#[], (Pending.empty (cap := 6) (.seconds 5) : Pending 6 String)))
    fun (ids, acc) i =>
      let (id, acc') := acc.add (at_ 0) maxU64 s!"s{i}"
      (ids.push id, acc')
  let cap6Checks := (List.range 6).flatMap fun i =>
    let id := ids6[i]!
    [ holds s!"cap 6 slot {i} non-zero" (id.value != 0)
    , equal s!"cap 6 slot {i} residue" (id.value.toNat % 6) i
    , equal s!"cap 6 slot {i} peek" (pCap6.peek? (at_ 1) id) (some s!"s{i}") ]
  let (z6, _) := (Pending.empty (cap := 6) (.seconds 5) : Pending 6 String).add (at_ 0) 0 "x"
  let (z1Cap, _) := (Pending.empty (cap := 1) (.seconds 5) : Pending 1 String).add (at_ 0) 0 "x"
  let (m1Cap, p1Cap) :=
    (Pending.empty (cap := 1) (.seconds 5) : Pending 1 String).add (at_ 0) maxU64 "m"
  run <|
    [ holds "IDs differ with the same random number" (a != b)
    , holds "IDs are non-zero" (a.value != 0 && b.value != 0)
    , equal "occupied after two adds" p.occupied 2
    , equal "peek? finds entry" peek1 (some "a")
    , equal "peek? does not remove" peek2 (some "a")
    , equal "erase wrong ID in same slot keeps entry" (wrongErase.peek? (at_ 2) a) (some "a")
    , equal "erase empty slot keeps occupied" emptyErase.occupied 2
    , equal "erase after peek? removes entry" (erasedA.peek? (at_ 2) a) none
    , equal "erase decrements occupied" erasedA.occupied 1
    , equal "erase keeps other entry" (erasedA.peek? (at_ 2) b) (some "b")
    , equal "take found" (value (p.take (at_ 2) a)) (some "a")
    , equal "other request found" (value (p.take (at_ 2) b)) (some "b")
    , equal "second take fails" (value (afterA.take (at_ 2) a)) none
    , equal "other request still there" (value (afterA.take (at_ 2) b)) (some "b")
    , equal "just in time peek" (p.peek? (.ofMicros 4_999_999) a) (some "a")
    , equal "just in time take" (value (p.take (.ofMicros 4_999_999) a)) (some "a")
    , equal "too late peek" (p.peek? (at_ 5) a) none
    , equal "too late take" (value (p.take (at_ 5) a)) none
    , equal "erase clears expired slot" (p.erase a).occupied 1
    , equal "unknown ID" (value (p.take (at_ 2) ⟨a.value + 4⟩)) none
    , equal "ID of an empty slot" (value (p.take (at_ 2) ⟨a.value + 2⟩)) none
    , equal "full table still holds oldest" (p4.peek? (at_ 3) a, p4.occupied) (some "a", 4)
    , equal "fifth add evicts oldest" (p5.peek? (at_ 3) a, p5.peek? (at_ 3) b) (none, some "b")
    , equal "sixth add evicts second" (p6.peek? (at_ 3) b, p6.occupied) (none, 4)
    , equal "stale erase keeps replacement" (staleErase.peek? (at_ 3) eId) (some "e")
    , equal "zero is never an ID" z0 ⟨4⟩
    , equal "slot 1 with zero random" z1 ⟨1⟩
    , equal "rounded-down zero becomes cap" zRound ⟨4⟩
    , equal "cap 0 returns ID 0" id0 ⟨0⟩
    , equal "cap 0 occupied" p0.occupied 0
    , equal "cap 0 peek" (p0.peek? (at_ 0) ⟨0⟩) none
    , equal "cap 0 take" (value (p0.take (at_ 0) ⟨0⟩)) none
    , equal "cap 0 erase" (p0.erase ⟨0⟩).occupied 0
    , equal "cap 6 slot 4 avoids wrap" ids6[4]? (some ⟨4⟩)
    , equal "cap 6 slot 5 avoids wrap" ids6[5]? (some ⟨5⟩)
    , equal "cap 6 occupied" pCap6.occupied 6
    , equal "cap 6 zero random" z6 ⟨6⟩
    , equal "cap 1 zero random" z1Cap ⟨1⟩
    , equal "cap 1 maxU64" (m1Cap, p1Cap.peek? (at_ 0) m1Cap) (⟨maxU64⟩, some "m") ]
    ++ cap6Checks
