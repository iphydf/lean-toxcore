import Test.Check
import Test.FakeCrypto
import Tox.Framework.Delivery
import Tox.Framework.Timed

/-! Unit tests for `Time`, `Schedule`, `Timed`, `Program`, `Metrics`, and `Delivery`. -/

open Tox Tox.Crypto Tox.Framework Test
open scoped Test.FakeCrypto

abbrev Sec := FakeCrypto.Secret
abbrev Ctx := StepCtx ByteArray Sec

def mkCtx (now : Time := .ofSeconds 0) (unix : UnixTime := .ofSeconds 1000)
    (seed : Nat := 1) (room : Nat := 1_000_000) (layer : Option LayerId := none) : Ctx where
  clock := ⟨now, unix⟩
  entropy := FakeCrypto.entropyOfNat seed
  keys := .empty
  clientWindow := room
  currentLayer := layer

def timeChecks : List Check :=
  let wAt := Interval.at (.ofMillis 10)
  let wClamp := Interval.within (.ofMillis 20) (.ofMillis 5)
  let wBefore := Interval.before (.ofMillis 50) (.millis 15)
  let wSat := Interval.before (.ofMillis 10) (.millis 25)
  let wFloor := Interval.before (.ofMillis 50) (.millis 15) (some (.ofMillis 40))
  let wFloorPast := Interval.before (.ofMillis 50) (.millis 15) (some (.ofMillis 90))
  let wMerged := Interval.merge (Interval.within (.ofMillis 10) (.ofMillis 50))
    (Interval.within (.ofMillis 20) (.ofMillis 30))
  [ equal "Duration units"
      (Duration.hours 1, Duration.minutes 2, Duration.seconds 3, Duration.millis 4)
      (.minutes 60, .seconds 120, .millis 3000, .micros 4000)
  , equal "Duration conversions"
      ((Duration.micros 2_500_999).toMillis, (Duration.micros 2_500_999).toSeconds) (2500, 2)
  , equal "Duration arithmetic"
      (Duration.millis 5 + .millis 3, Duration.millis 3 - .millis 5,
        Duration.millis 4 * 3, Duration.millis 9 / 2)
      (.millis 8, .zero, .millis 12, .micros 4500)
  , equal "Duration min/max"
      (min (Duration.millis 2) (.millis 5), max (Duration.millis 2) (.millis 5))
      (.millis 2, .millis 5)
  , equal "Time adds" (Time.ofMillis 1000 + Duration.seconds 2) (.ofMillis 3000)
  , equal "Time sub saturates" (Time.ofMillis 1 - Duration.millis 5) (.ofMicros 0)
  , equal "Time since" ((Time.ofMillis 3000).since (.ofMillis 1000)) (.seconds 2)
  , equal "Time since later" ((Time.ofMillis 1000).since (.ofMillis 3000)) .zero
  , holds "Time order"
      (Time.ofMicros 1 < .ofMicros 2 ∧ Time.ofMicros 2 ≤ .ofMicros 2
        ∧ ¬(Time.ofMicros 2 < .ofMicros 2))
  , equal "Time toMillis" (Time.ofMicros 1999).toMillis 1
  , equal "Time toSeconds" (Time.ofMicros 3_999_999).toSeconds 3
  , equal "toMillisCeil 0" (Time.ofMicros 0).toMillisCeil 0
  , equal "toMillisCeil 1" (Time.ofMicros 1).toMillisCeil 1
  , equal "toMillisCeil 999" (Time.ofMicros 999).toMillisCeil 1
  , equal "toMillisCeil 1000" (Time.ofMicros 1000).toMillisCeil 1
  , equal "toMillisCeil 1001" (Time.ofMicros 1001).toMillisCeil 2
  , equal "toMillisCeil 1999" (Time.ofMicros 1999).toMillisCeil 2
  , equal "toMillisCeil 2000" (Time.ofMicros 2000).toMillisCeil 2
  , equal "Time earliest"
      (Time.earliest (some (.ofMillis 5)) (some (.ofMillis 2)),
        Time.earliest (some (.ofMillis 5)) none,
        Time.earliest none (some (.ofMillis 2)),
        Time.earliest none none)
      (some (.ofMillis 2), some (.ofMillis 5), some (.ofMillis 2), none)
  , equal "UnixTime conversions"
      (UnixTime.ofMillis 4999, (UnixTime.ofSeconds 42).toUInt64, UnixTime.ofSeconds 10 + 5)
      (.ofSeconds 4, 42, .ofSeconds 15)
  , holds "UnixTime order" (UnixTime.ofSeconds 1 < .ofSeconds 2 ∧ UnixTime.ofSeconds 2 ≤ .ofSeconds 2)
  , equal "Interval at" (wAt.earliest, wAt.latest) (.ofMillis 10, .ofMillis 10)
  , equal "Interval within clamps" (wClamp.earliest, wClamp.latest) (.ofMillis 20, .ofMillis 20)
  , equal "Interval before" (wBefore.earliest, wBefore.latest) (.ofMillis 35, .ofMillis 50)
  , equal "Interval before saturates" (wSat.earliest, wSat.latest) (.ofMicros 0, .ofMillis 10)
  , equal "Interval before floor" (wFloor.earliest, wFloor.latest) (.ofMillis 40, .ofMillis 50)
  , equal "Interval before floor past latest"
      (wFloorPast.earliest, wFloorPast.latest) (.ofMillis 50, .ofMillis 50)
  , equal "Interval merge" (wMerged.earliest, wMerged.latest) (.ofMillis 10, .ofMillis 30)
  , equal "Interval mergeOption" (Interval.mergeOption none (some wAt), Interval.mergeOption (some wAt) none)
      (some wAt, some wAt)
  , equal "Interval eligible"
      (wBefore.eligible (.ofMillis 34), wBefore.eligible (.ofMillis 35)) (false, true) ]

def scheduleChecks : List Check :=
  let s0 : Schedule String := .empty
  let s := s0
    |>.within "a" (.ofMillis 10) (.ofMillis 50)
    |>.within "b" (.ofMillis 20) (.ofMillis 30)
    |>.within "c" (.ofMillis 35) (.ofMillis 40)
  let sAssign := s.at "a0" (.ofMillis 10)
  let sRouteChanged := s.within "a" (.ofMillis 25) (.ofMillis 60)
  let sSame := sRouteChanged.within "a" (.ofMillis 25) (.ofMillis 60)
  let sDrop := (sRouteChanged.update "b" none).cancel "missing"
  [ equal "Schedule empty" (s0.size, s0.next, s0.nextEarliest) (0, none, none)
  , equal "Schedule next is min latest" s.next (some (.ofMillis 30))
  , equal "Schedule nextEarliest is min earliest" s.nextEarliest (some (.ofMillis 10))
  , equal "Schedule eligible before all" (s.eligible (.ofMillis 9)) #[]
  , equal "Schedule eligible at 10" (s.eligible (.ofMillis 10)) #["a"]
  , equal "Schedule coalesces at next" (s.eligible (.ofMillis 30)) #["a", "b"]
  , equal "Schedule eligible at 35" (s.eligible (.ofMillis 35)) #["a", "b", "c"]
  , equal "Schedule tie breaks by key" (sAssign.eligible (.ofMillis 10)) #["a", "a0"]
  , equal "Schedule replace updates index"
      (sRouteChanged.nextEarliest, sRouteChanged.next, sRouteChanged.eligible (.ofMillis 20))
      (some (.ofMillis 20), some (.ofMillis 30), #["b"])
  , equal "Schedule identical set keeps window"
      (sSame.interval? "a") (some (Interval.within (.ofMillis 25) (.ofMillis 60)))
  , equal "Schedule cancel updates next"
      (sDrop.size, sDrop.nextEarliest, sDrop.next)
      (2, some (.ofMillis 25), some (.ofMillis 40)) ]

inductive Kind where
  | expire
  | ping
  deriving DecidableEq, Repr

inductive Mode where
  | normal
  | stepSmall
  | spawn
  | removeSelf
  | deferPing
  | removePeer (target : Nat)
  | setNow
  | stuck
  deriving DecidableEq, Repr

structure Member where
  expireAt : Option Interval := none
  pingAt : Option Interval := none
  mode : Mode := .normal
  deriving DecidableEq, Repr

def memberDeadlines : Deadlines Member Kind where
  kinds := [.expire, .ping]
  due
    | .expire, m => m.expireAt
    | .ping, m => m.pingAt

abbrev MemberFam := TimerQueue Nat Member memberDeadlines

def memberTimed : Timed ByteArray Sec Interface.empty (Nat × Kind) MemberFam Nat Member Kind where
  deadlines := memberDeadlines
  fire key kind := do
    let now ← Handler.now
    Handler.tell (key, kind)
    let some m := (← get).get? key | return ()
    match kind, m.mode with
    | .expire, .removeSelf => modify (·.erase key)
    | .expire, .deferPing =>
      modify fun f => f.modify key fun x =>
        { x with expireAt := none, pingAt := some (.at (now + Duration.seconds 10)) }
    | .expire, .removePeer target =>
      modify fun f => (f.erase target).modify key fun x => { x with expireAt := none }
    | .expire, _ =>
      modify fun f => f.modify key fun x => { x with expireAt := none }
    | .ping, .stepSmall =>
      modify fun f => f.modify key fun x =>
        { x with pingAt := x.pingAt.map fun w => .at (w.latest + Duration.seconds 5) }
    | .ping, .spawn =>
      modify fun f =>
        let f := f.modify key fun x => { x with pingAt := some (.at (now + Duration.seconds 10)) }
        f.insert 99 { pingAt := some (.at (.ofSeconds 0)) }
    | .ping, .removeSelf => modify (·.erase key)
    | .ping, .setNow =>
      modify fun f => f.modify key fun x => { x with pingAt := some (.at now) }
    | .ping, .stuck => pure ()
    | .ping, _ =>
      modify fun f => f.modify key fun x => { x with pingAt := some (.at (now + Duration.seconds 10)) }

def runPureHandler (p : Handler ByteArray Sec Interface.empty ε st α) (s : st) (ctx : Ctx) :
    α × st × Ctx × Array ε :=
  let (a, s', _, ctx', evs) := Handler.run (fun op _ _ => Empty.elim op) p s () ctx
  (a, s', ctx', evs)

def familyAndTimedChecks : List Check :=
  let f0 : MemberFam := .empty
  let m1 : Member :=
    { expireAt := some (.within (.ofSeconds 20) (.ofSeconds 30))
      pingAt := some (.within (.ofSeconds 10) (.ofSeconds 50)) }
  let mIdle : Member := {}
  let m3 : Member := { pingAt := some (.at (.ofSeconds 25)) }
  let f1 := f0 |>.insert 1 m1 |>.insert 2 mIdle |>.insert 3 m3
  let f2 := f1.modify 1 (fun m => { m with expireAt := none, pingAt := none })
    |>.modify 999 id
  let f3 := f2.erase 3
  let f4 := f1.filter fun k _ => k != 1
  -- BoundedFamily checks.
  let cf0 : BoundedTimerQueue 2 Nat Member memberDeadlines := .empty
  let (cf1, co1) := cf0.insert 1 m1
  let (cf2, co2) := cf1.insert 2 mIdle
  let (cf3, co3) := cf2.insert 3 m3
  let (cf4, co4) := cf2.insert 2 m3
  let cf5 := (cf4.modify 1 fun _ => mIdle).filter fun k _ => k == 2
  let cf6 := cf5.erase 2
  -- Clock jump and snapshot semantics.
  let jumpFam : MemberFam := TimerQueue.empty
    |>.insert 1 { pingAt := some (.at (.ofSeconds 10)), mode := .stepSmall }
    |>.insert 2 { pingAt := some (.at (.ofSeconds 10)), mode := .spawn }
  let (_, jumpAfter, _, jumpEvs) :=
    runPureHandler (memberTimed.handleTimer id) jumpFam (mkCtx (.ofSeconds 100))
  -- Re-reading state when an earlier kind removes or alters members.
  let rereadFam : MemberFam := TimerQueue.empty
    |>.insert 1 { expireAt := some (.at (.ofSeconds 5)), pingAt := some (.at (.ofSeconds 5)), mode := .removeSelf }
    |>.insert 2 { expireAt := some (.at (.ofSeconds 6)), pingAt := some (.at (.ofSeconds 6)), mode := .deferPing }
    |>.insert 3 { expireAt := some (.at (.ofSeconds 7)), mode := .removePeer 4 }
    |>.insert 4 { pingAt := some (.at (.ofSeconds 8)), mode := .normal }
  let (_, rereadAfter, _, rereadEvs) :=
    runPureHandler (memberTimed.handleTimer id) rereadFam (mkCtx (.ofSeconds 10))
  -- A timer that stays eligible after it fired violates the fire law.
  let checkFam : MemberFam := TimerQueue.empty
    |>.insert 1 { pingAt := some (.at (.ofSeconds 1)), mode := .normal }
    |>.insert 2 { pingAt := some (.at (.ofSeconds 2)), mode := .removeSelf }
    |>.insert 3 { pingAt := some (.at (.ofSeconds 3)), mode := .setNow }
    |>.insert 4 { pingAt := some (.at (.ofSeconds 4)), mode := .stuck }
  let (_, checkAfter, badCtx, _) :=
    runPureHandler (memberTimed.handleTimer id) checkFam (mkCtx (.ofSeconds 10))
  let okFam : MemberFam := TimerQueue.empty
    |>.insert 1 { pingAt := some (.at (.ofSeconds 1)), mode := .normal }
    |>.insert 2 { pingAt := some (.at (.ofSeconds 2)), mode := .removeSelf }
  let (_, _, okCtx, _) :=
    runPureHandler (memberTimed.handleTimer id) okFam (mkCtx (.ofSeconds 10))
  -- SoloTimed checks.
  let solo : SoloTimed ByteArray Sec Interface.empty Kind Member Kind :=
    { deadlines := memberDeadlines
      fire := fun kind => do
        let now ← Handler.now
        Handler.tell kind
        let m ← get
        match kind, m.mode with
        | .expire, .deferPing => set { m with expireAt := none, pingAt := none }
        | .expire, _ => set { m with expireAt := none }
        | .ping, .stuck => pure ()
        | .ping, _ => set { m with pingAt := some (.at (now + Duration.seconds 5)) } }
  let soloInit : Member :=
    { expireAt := some (.within (.ofSeconds 2) (.ofSeconds 8))
      pingAt := some (.at (.ofSeconds 5))
      mode := .deferPing }
  let (_, soloAfter, soloOkCtx, soloEvs) :=
    runPureHandler solo.handleTimer soloInit (mkCtx (.ofSeconds 6))
  let (_, _, soloBadCtx, _) :=
    runPureHandler solo.handleTimer
      { pingAt := some (.at (.ofSeconds 1)), mode := .stuck } (mkCtx (.ofSeconds 6))
  [ holds "TimerQueue empty indexValid" f0.indexValid
  , holds "TimerQueue insert indexValid" f1.indexValid
  , equal "TimerQueue earliest/latest/keys"
      (f1.earliest, f1.latest, f1.keys) (some (.ofSeconds 10), some (.ofSeconds 25), #[1, 2, 3])
  , holds "TimerQueue modify indexValid" f2.indexValid
  , equal "TimerQueue modify updates wake" (f2.earliest, f2.latest) (some (.ofSeconds 25), some (.ofSeconds 25))
  , holds "TimerQueue erase indexValid" f3.indexValid
  , equal "TimerQueue erase clears wake" (f3.size, f3.latest) (2, none)
  , holds "TimerQueue filter indexValid" f4.indexValid
  , equal "TimerQueue filter keys" f4.keys #[2, 3]
  , holds "BoundedFamily inserts fit" (co1.isNone && co2.isNone && cf2.isFull && cf2.queue.indexValid)
  , equal "BoundedFamily overflow" co3 (some (3, m3))
  , holds "BoundedFamily overflow unchanged" (cf3.size == 2 && cf3.queue.indexValid)
  , holds "BoundedFamily replace when full"
      (co4.isNone && cf4.latest == some (.ofSeconds 25) && cf4.queue.indexValid)
  , holds "BoundedFamily modify/filter indexValid" (cf5.keys == #[2] && cf5.queue.indexValid)
  , holds "BoundedFamily erase indexValid" (cf6.isEmpty && cf6.latest.isNone && cf6.queue.indexValid)
  , equal "Timed.handleTimer fires once on clock jump" jumpEvs #[(1, .ping), (2, .ping)]
  , equal "Timed.handleTimer stepSmall new deadline"
      ((jumpAfter.get? 1).bind (·.pingAt)) (some (.at (.ofSeconds 15)))
  , holds "Timed.handleTimer spawned member kept" (jumpAfter.contains 99 && jumpAfter.indexValid)
  , equal "Timed.handleTimer re-reads state" rereadEvs #[(1, .expire), (2, .expire), (3, .expire)]
  , holds "Timed.handleTimer post-state valid"
      (!rereadAfter.contains 1 && !rereadAfter.contains 4 && rereadAfter.indexValid)
  , equal "Timed.handleTimer logs timers that violate the fire law" (errors badCtx).size 2
  , holds "Timed.handleTimer indexValid" checkAfter.indexValid
  , equal "Timed.handleTimer logs nothing when clean" (errors okCtx) #[]
  , equal "SoloTimed earliest/latest"
      (solo.earliest soloInit, solo.latest soloInit) (some (.ofSeconds 2), some (.ofSeconds 5))
  , equal "SoloTimed.handleTimer skips cleared kind"
      (errors soloOkCtx, soloEvs, solo.latest soloAfter) (#[], #[.expire], none)
  , equal "SoloTimed.handleTimer logs a violation" (errors soloBadCtx).size 1 ]

inductive OpA : Type → Type where
  | add (n : Nat) : OpA Nat

inductive OpB : Type → Type where
  | randomNonce : OpB (Nonce ByteArray)
  | spend (n : Nat) : OpB Unit

inductive OpC : Type → Type where
  | tag (s : String) : OpC String

abbrev interfaceA : Interface := ⟨OpA, Empty⟩
abbrev interfaceB : Interface := ⟨OpB, Empty⟩
abbrev interfaceC : Interface := ⟨OpC, Empty⟩
abbrev threeFaces : Interface := interfaceA ⊞ interfaceB ⊞ interfaceC

def lowerThree (sk : SharedKey Sec) :
    {γ : Type} → threeFaces.Op γ → Nat → Ctx → γ × Nat × Ctx
  | _, .inl (.add n), w, ctx => (w + n, w + n, ctx)
  | _, .inr (.inl .randomNonce), w, ctx =>
    let callee : Handler ByteArray Sec Interface.empty Empty Unit (Nonce ByteArray) := do
      let (n, _) ← Handler.sealSharedRaw sk "callee".toUTF8
      Handler.log .debug "callee drew"
      return n
    let ((n, _), _, ctx') := Program.runQuiet (fun op _ _ => Empty.elim op) (callee ()) () ctx
    (n, w, ctx')
  | _, .inr (.inl (.spend n)), w, ctx =>
    ((), w, { ctx with clientWindow := ctx.clientWindow - n })
  | _, .inr (.inr (.tag s)), w, ctx => (s!"c:{s}", w, ctx)

def buildLeftBinds (n : Nat) : Program ByteArray Sec Interface.empty Nat Nat :=
  let step (x : Nat) : Program ByteArray Sec Interface.empty Nat Nat := do
    let ((), _) ← (Handler.tell x : Handler ByteArray Sec Interface.empty Nat Unit Unit) ()
    return x
  (List.range n).foldl (init := step 0) fun acc _ => acc >>= fun x => step (x + 1)

def programChecks : List Check :=
  let (sk, _) := (FakeCrypto.entropyOfNat 99).sharedKey
  let caller : Handler ByteArray Sec threeFaces String Nat
      (Nat × String × Nonce ByteArray × Nonce ByteArray × Nonce ByteArray × Nonce ByteArray × Nat) := do
    let (n0, _) ← Handler.sealSharedRaw sk "c0".toUTF8
    let a ← Handler.ask (OpA.add 7)
    let n1 ← Handler.ask OpB.randomNonce
    let (n2, _) ← Handler.sealSharedRaw sk "c2".toUTF8
    let n3 ← Handler.ask OpB.randomNonce
    let c ← Handler.ask (OpC.tag "ok")
    Handler.tell s!"at {(← Handler.now).toMillis} unix {(← Handler.unix).seconds}"
    Handler.mapEvent (fun (x : Nat) => s!"inner {x}") (Handler.tell 7)
    Handler.quiet (modify (· + 3))
    Handler.log .info "caller done"
    let r ← Handler.randBelow 10
    return (a, c, n0, n1, n2, n3, r)
  let ctx0 := mkCtx (.ofMillis 1500) (.ofSeconds 50) 7 10 (some .session)
  let ((a, c, n0, n1, n2, n3, r), st', w', ctx', evs) :=
    Handler.run (lowerThree sk) caller 10 5 ctx0
  -- Compare against four direct sequential nonce draws from the same seed.
  let e0 := FakeCrypto.entropyOfNat 7
  let (d0, e0) := e0.nonce
  let (d1, e0) := e0.nonce
  let (d2, e0) := e0.nonce
  let (d3, _) := e0.nonce
  let (belowZero, _, _, _) :=
    runPureHandler (Handler.randBelow 0 : Handler ByteArray Sec Interface.empty Empty Unit Nat) () ctx0
  -- Linear left-associated bind chain.
  let chain := buildLeftBinds 2000
  let (chainVal, _, chainEvs) := Program.runPure chain (mkCtx)
  -- A loop must not use more stack with each turn. Phones only have a small one.
  let longLoop : Handler ByteArray Sec threeFaces Empty Nat Unit := do
    for i in [0 : 1_000_000] do
      if (← Handler.clientWindow) == 0 then break
      if i % 1000 == 0 then discard <| Handler.ask (OpA.add 1)
      modify (· + 1)
  let ((), turns, asked, _, _) := Handler.run (lowerThree sk) longLoop 0 0 (mkCtx)
  -- clientWindow / takeWindow / spendWindow, including threading across ask.
  let windowProgram : Handler ByteArray Sec threeFaces Empty Unit
      (Nat × Bool × Nat × Bool × Nat × Bool × Bool × Bool × Nat) := do
    let r0 ← Handler.clientWindow
    let ok1 ← Handler.takeWindow 3
    let r1 ← Handler.clientWindow
    let ok2 ← Handler.takeWindow 3
    let r2 ← Handler.clientWindow
    let ok3 ← Handler.takeWindow 2
    let ok4 ← Handler.takeWindow 0
    let ok5 ← Handler.takeWindow 1
    let r3 ← Handler.clientWindow
    return (r0, ok1, r1, ok2, r2, ok3, ok4, ok5, r3)
  let (windowRes, _, _, _, _) :=
    Handler.run (lowerThree sk) windowProgram () 0 (mkCtx (room := 5))
  let spendProgram : Handler ByteArray Sec threeFaces Empty Unit (Nat × Nat × Nat) := do
    Handler.spendWindow 2
    let r1 ← Handler.clientWindow
    Handler.ask (OpB.spend 1)
    let r2 ← Handler.clientWindow
    Handler.spendWindow 10
    let r3 ← Handler.clientWindow
    return (r1, r2, r3)
  let (spendRes, _, _, _, _) :=
    Handler.run (lowerThree sk) spendProgram () 0 (mkCtx (room := 5))
  [ equal "HasOp 3-interface results" (a, c, st', w') (12, "c:ok", 13, 12)
  , equal "events in order" evs #["at 1500 unix 50", "inner 7"]
  , equal "nonces match sequential entropy" [n0, n1, n2, n3] [d0, d1, d2, d3]
  , holds "nonces pairwise distinct"
      (n0 != n1 && n0 != n2 && n0 != n3 && n1 != n2 && n1 != n3 && n2 != n3)
  , equal "entropy index after 4 nonces and 1 u64" ctx'.entropy.index 5
  , equal "logs threaded across ask" ctx'.logs
      #[⟨.debug, some .session, "callee drew"⟩,
        ⟨.debug, some .session, "callee drew"⟩,
        ⟨.info, some .session, "caller done"⟩]
  , holds "randBelow limit" (r < 10)
  , equal "randBelow zero" belowZero 0
  , equal "left-associated bind result" chainVal 2000
  , equal "left-associated bind events"
      (chainEvs.size, chainEvs[0]?, chainEvs[2000]?) (2001, some 0, some 2000)
  , equal "long loop" (turns, asked) (1_000_000, 1000)
  , equal "clientWindow and takeWindow" windowRes (5, true, 2, false, 2, true, true, false, 0)
  , equal "spendWindow and cross-ask threading" spendRes (3, 2, 0) ]

def metricsAndDeliveryChecks : List Check :=
  let m := ({} : Metrics)
    |>.recordCall .session .io
    |>.recordCall .session .io
    |>.recordEvent .io .session
    |>.recordEvent .io .session 3
    |>.recordEvent .group .client 0
    |>.recordWakeup .overlay
    |>.recordWakeup .overlay
    |>.recordDatagramIn 0x00 64
    |>.recordDatagramIn 0x00 36
    |>.recordDatagramOut 0x1b 120
  [ equal "callCount" (m.callCount .session .io, m.callCount .io .session) (2, 0)
  , equal "eventCount" (m.eventCount .io .session, m.eventCount .group .client) (4, 0)
  , equal "pairs with a count" m.events.toList [(.io, .session, 4)]
  , equal "wakeupCount" (m.wakeupCount .overlay, m.wakeupCount .session) (2, 0)
  , equal "datagramsIn" m.datagramsIn[(0x00 : UInt8)]? (some ⟨2, 100⟩)
  , equal "datagramsOut"
      (m.datagramsOut[(0x1b : UInt8)]?, m.datagramsOut[(0x00 : UInt8)]?) (some ⟨1, 120⟩, none)
  , holds "delivers empty/empty" (deliversBool ([] : List Nat) [])
  , holds "delivers empty/non-empty" (deliversBool [1, 2, 3] [])
  , holds "delivers strict prefix" (deliversBool [1, 2, 3] [1, 2])
  , holds "delivers exact" (deliversBool [1, 2, 3] [1, 2, 3])
  , holds "delivers rejects extra" (!deliversBool [1, 2] [1, 2, 3])
  , holds "delivers rejects reorder" (!deliversBool [1, 2] [2, 1])
  , holds "delivers rejects duplicate" (!deliversBool [1, 2] [1, 1])
  , holds "delivers rejects gap" (!deliversBool [1, 2, 3] [1, 3]) ]

def main : IO UInt32 :=
  run (timeChecks ++ scheduleChecks ++ familyAndTimedChecks ++ programChecks ++ metricsAndDeliveryChecks)
