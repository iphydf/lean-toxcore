/-! Checks for test binaries. -/

/-- Show bytes as hex in failed checks. -/
instance : Repr ByteArray where
  reprPrec bytes _ :=
    let digit (n : UInt8) : Char := Char.ofNat (if n < 10 then 48 + n.toNat else 87 + n.toNat)
    .text (bytes.foldl (fun s x => (s.push (digit (x >>> 4))).push (digit (x &&& 15))) "")

namespace Test

/-- A test result: true on success. Failures are printed. -/
abbrev Check := IO Bool

/-- Check that two values are equal. -/
def equal [BEq α] [Repr α] (name : String) (got want : α) : Check := do
  if got == want then
    return true
  IO.eprintln s!"FAIL {name}\n  got:  {repr got}\n  want: {repr want}"
  return false

/-- Check that `ok` is true. -/
def holds (name : String) (ok : Bool) : Check := do
  unless ok do
    IO.eprintln s!"FAIL {name}"
  return ok

/-- Run all checks. Return the exit code. -/
def run (checks : List Check) : IO UInt32 := do
  let mut failed := 0
  for check in checks do
    unless ← check do
      failed := failed + 1
  IO.println s!"{checks.length - failed} of {checks.length} checks passed"
  return if failed = 0 then 0 else 1

end Test
