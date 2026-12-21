import Test.Check
import Tox.Session.Window

/-! Unit tests for `SeqWindow`. -/

open Tox Tox.Session Test

private def filled (start : UInt32) (numbers : List UInt32) : Option (SeqWindow String) :=
  numbers.foldlM (fun w n =>
    let s := s!"p{n}"
    w.insert n s s.utf8ByteSize) (SeqWindow.empty start)

private def drain (w : SeqWindow String) : List String × SeqWindow String :=
  (List.range 10).foldl (init := ([], w)) fun (out, w) _ =>
    match w.pop with
    | some (value, w) => (out ++ [value], w)
    | none => (out, w)

/-- Drop all slots before a number. -/
def dropBefore (w : SeqWindow String) (number : UInt32) : Option (SeqWindow String) :=
  (w.dropBeforeFold number () fun _ _ _ _ => ()).map (·.1)

def main : IO UInt32 :=
  let w := filled 0 [3, 2, 0]
  let pushed := ((SeqWindow.empty : SeqWindow String).push "a" 10).bind fun (_, w) =>
    w.push "b" 25
  let full := SeqWindow.ofRange? (α := String) 0 32768
  let sparse := (SeqWindow.empty (α := String) 0).insert 5 "x" 7
    |>.bind (·.insert 1000 "y" 11)
    |>.bind (·.insert 2000 "z" 13)
  let wrapped := filled 0xfffffffe [0, 0xffffffff, 0xfffffffe, 2]
  run
    [ equal "out of order" (w.map fun w => (w.start, w.stop, (drain w).1)) (some (0, 4, ["p0"]))
    , equal "delivered up to the gap" (w.map fun w => (drain w).2.start) (some 1)
    , equal "has gaps" (w.map (·.hasGaps)) (some true)
    , equal "no gaps when filled" (w.bind (·.insert 1 "p1" 2) |>.map (·.hasGaps)) (some false)
    , equal "the gap closes" (w.bind (·.insert 1 "p1" 2) |>.map fun w => (drain w).1)
        (some ["p0", "p1", "p2", "p3"])
    , equal "bytes tracked on insert and pop"
        (w.map fun w => (w.bytes, (drain w).2.bytes)) (some (6, 4))
    , equal "taken number" (w.bind (·.insert 2 "again" 5) |>.isSome) false
    , equal "number behind the window" ((filled 5 [5]).bind (·.insert 4 "old" 3) |>.isSome) false
    , equal "number too far ahead" (filled 0 [32768] |>.isSome) false
    , equal "last number in reach" (filled 0 [32767] |>.map (·.stop)) (some 32768)
    , equal "numbers wrap around" ((filled 0xfffffffe [0xffffffff, 0xfffffffe, 0]).map fun w =>
        (w.span, (drain w).1)) (some (3, ["p4294967294", "p4294967295", "p0"]))
    , equal "push numbers" (pushed.map (·.1)) (some 1)
    , equal "push extends and counts bytes"
        (pushed.map fun (_, w) => (w.stop, w.bytes, w.free)) (some (2, 35, 32766))
    , equal "full window" (full.bind (·.push "x" 1) |>.isSome) false
    , equal "ofRange rejects over capacity"
        ((SeqWindow.ofRange? (α := String) 0 32769).isSome) false
    , equal "drop before"
        (w.bind (dropBefore · 3) |>.map fun w => (w.start, w.count, w.bytes)) (some (3, 1, 2))
    , equal "drop before sparse"
        (sparse.bind (dropBefore · 1500) |>.map fun w => (w.start, w.count, w.bytes))
        (some (1500, 1, 13))
    , equal "drop everything"
        (w.bind (dropBefore · 4) |>.map fun w => (w.start, w.span, w.count, w.bytes))
        (some (4, 0, 0, 0))
    , equal "drop nothing" (w.bind (dropBefore · 0) |>.isSome) false
    , equal "drop past the end" (w.bind (dropBefore · 5) |>.isSome) false
    , equal "set stop" (w.bind (·.setStop 10) |>.map (·.span)) (some 10)
    , equal "set stop backwards rejected" (w.bind (·.setStop 2) |>.isSome) false
    , equal "set stop too far" (w.bind (·.setStop 40000) |>.isSome) false
    , equal "erase keeps the span and drops bytes"
        (w.map fun w => let w' := (w.takeEntry 2).2; (w'.span, w'.get? 2, w'.bytes)) (some (4, none, 4))
    , equal "modify keeps bytes"
        (w.map fun w => let w' := w.modify 2 (· ++ "!"); (w'.get? 2, w'.bytes))
        (some (some "p2!", 6))
    , equal "peek at start" (w.bind (·.peek?)) (some "p0")
    , equal "takeKeysFrom wraps in order"
        (wrapped.map fun w => (SeqWindow.takeKeysFrom w.slots w.start 3).toList)
        (some [0xfffffffe, 0xffffffff, 0])
    , equal "takeKeysFrom all"
        (wrapped.map fun w => (SeqWindow.takeKeysFrom w.slots w.start 10).toList)
        (some [0xfffffffe, 0xffffffff, 0, 2]) ]
