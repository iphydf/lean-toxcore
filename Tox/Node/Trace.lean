import Tox.Node.Node

/-!
Pure input and output traces for recording and replaying `Tox.Node` runs.

A trace stores startup arguments, each `Node.step` input with its clock and
entropy stream, an optional `Node.stop`, and the outputs observed at each point.
Traces are only for tests and simulated networks. They hold secret keys and
plaintext messages, so they must never be collected from users.
-/

namespace Tox.Node

open Crypto

/-- Startup arguments passed to `Node.start`. -/
structure Trace.Start (β σ : Type) [WireBytes β] where
  options : Options := {}
  clock : Clock
  entropy : Entropy β σ
  identityKey : Option (SecretKey σ .identity) := none
  nospam : Option Messaging.Nospam := none
  nodeId : Option (SecretKey σ .node) := none
  saved : Saved β := {}
  keys : KeyRing β σ := .empty

/-- One recorded `Node.step` call and its observed output. -/
structure Trace.Entry (β σ : Type) [WireBytes β] where
  clock : Clock
  entropy : Entropy β σ
  input : Input β
  output : StepOut β

/-- Recorded `Node.stop` arguments and its observed output. -/
structure Trace.Stop (β σ : Type) [WireBytes β] where
  clock : Clock
  entropy : Entropy β σ
  output : StepOut β

/-- Recorded run of a `Node` for deterministic replay. Contains secret keys and
plaintext inputs and outputs, so it intentionally has no `Repr` instance. -/
structure Trace (β σ : Type) [WireBytes β] where
  init : Trace.Start β σ
  startOut : StepOut β
  steps : Array (Trace.Entry β σ) := #[]
  stopped : Option (Trace.Stop β σ) := none

namespace Trace

/-- Outputs collected across a start, a sequence of steps, and an optional stop. -/
structure Outputs (β : Type) [WireBytes β] where
  startOut : StepOut β
  steps : Array (StepOut β) := #[]
  stopOut : Option (StepOut β) := none
  deriving DecidableEq

/-- First point where a replay produced a different output from the trace. -/
inductive Mismatch where
  | start
  | step (index : Nat)
  | stop
  deriving DecidableEq, Repr

/-- A live node paired with the trace recorded so far. -/
structure Recorder (β σ : Type) [WireBytes β] where
  node : Node β σ
  trace : Trace β σ

/-- Extract the recorded outputs from `t`. -/
def expectedOutputs {β σ : Type} [WireBytes β] (t : Trace β σ) : Outputs β where
  startOut := t.startOut
  steps := t.steps.map (·.output)
  stopOut := t.stopped.map (·.output)

section Ops

variable {β σ : Type} [WireBytes β] [Primitives β σ]

private def runStart (init : Start β σ) : Node β σ × StepOut β :=
  let (node, io, logs) :=
    Node.start init.options init.clock init.entropy
      init.identityKey init.nospam init.nodeId init.saved init.keys
  (node, { io, logs })

/-- Start a node from `init` and return a recorder holding its initial trace. -/
def start (init : Start β σ) : Recorder β σ × StepOut β :=
  let (node, out) := runStart init
  (⟨node, { init, startOut := out }⟩, out)

/-- Advance the node by one input and append the entry to the trace. -/
def Recorder.step (r : Recorder β σ) (clock : Clock) (entropy : Entropy β σ)
    (input : Input β) : Recorder β σ × StepOut β :=
  let ⟨node, trace⟩ := r
  let (node, out) := node.step clock entropy input
  let trace := { trace with steps := trace.steps.push ⟨clock, entropy, input, out⟩ }
  (⟨node, trace⟩, out)

/-- Stop the node and record the shutdown entry in the trace. -/
def Recorder.stop (r : Recorder β σ) (clock : Clock) (entropy : Entropy β σ) :
    Recorder β σ × StepOut β :=
  let ⟨node, trace⟩ := r
  let (node, out) := node.stop clock entropy
  let trace := { trace with stopped := some ⟨clock, entropy, out⟩ }
  (⟨node, trace⟩, out)

/-- Replay `t` from `t.init` and return the final node and all produced outputs. -/
def replay (t : Trace β σ) : Node β σ × Outputs β :=
  let (node, startOut) := runStart t.init
  let (node, steps) := t.steps.foldl (init := (node, #[])) fun (n, acc) entry =>
    let (n, out) := n.step entry.clock entry.entropy entry.input
    (n, acc.push out)
  let (node, stopOut) := match t.stopped with
    | none => (node, none)
    | some s =>
      let (n, out) := node.stop s.clock s.entropy
      (n, some out)
  (node, { startOut, steps, stopOut })

/-- Replay `t` and compare every output against the recorded trace. Returns the
first mismatch when any output differs. -/
def verify (t : Trace β σ) : Except Mismatch (Node β σ × Outputs β) :=
  let (node, got) := t.replay
  if got.startOut != t.startOut then .error .start
  else
    let badStep := Id.run do
      for h : i in [:t.steps.size] do
        if got.steps[i]? != some t.steps[i].output then
          return some i
      return none
    match badStep with
    | some i => .error (.step i)
    | none =>
      if got.stopOut != t.stopped.map (·.output) then .error .stop
      else .ok (node, got)

end Ops

end Trace

end Tox.Node
