import Test.Check
import Test.Network

/-!
Random file transfers between two nodes.

Each run plays a random script on two clients. They offer files, seek, accept,
pause and resume from either side, cancel, and answer chunk requests late, while
the network loses, repeats, delays, and reorders datagrams. Then every pause
ends, and each file that nobody cancelled must arrive whole.
-/

open Tox Tox.Framework Tox.Messaging Test

/-- The state of a file on both clients. -/
private structure File where
  /-- Peer number of the sending client, 1 or 2. -/
  sender : Nat
  size : Nat
  /-- False if we don't know the file size (for streams). -/
  sized : Bool
  outgoing : FileId
  /-- The file ID on the receiving client. We get it with the offer. -/
  incoming : Option FileId := none
  accepted : Bool := false
  pausedBySender : Bool := false
  pausedByReceiver : Bool := false
  cancelled : Bool := false
  /-- Chunk requests that the sending client has not answered yet. -/
  requests : Array (UInt64 × Nat) := #[]
  /-- True once the node took the last chunk from the sending client. -/
  sent : Bool := false
  /-- Position of the next byte that the receiving client expects. -/
  received : Nat := 0
  /-- True once the receiving client heard that the file is complete. -/
  arrived : Bool := false
  /-- True once the sending client heard that the file is complete. -/
  delivered : Bool := false

private def File.receiver (f : File) : Nat := 3 - f.sender

private def File.finished (f : File) : Bool := f.cancelled || (f.arrived && f.delivered)

private structure Run where
  net : Network
  files : Array File := #[]
  /-- Number of events in `net` that the clients have handled. -/
  handled : Nat := 0
  /-- Events that peers 1 and 2 have not taken yet. -/
  untaken : Nat × Nat := (0, 0)
  random : UInt64
  /-- Number of chunks that both clients exchanged. -/
  chunks : Nat := 0
  errors : Array String := #[]

private abbrev Script := StateM Run

private def fail (message : String) : Script Unit :=
  modify fun r => { r with errors := r.errors.push message }

/-- Return a random number below `n`. -/
private def pick (n : Nat) : Script Nat := do
  let r ← get
  let x := r.random * 6364136223846793005 + 1442695040888963407
  set { r with random := x }
  return (x >>> 33).toNat % max n 1

/-- Content of file number `file` between two positions. -/
private def content (file start stop : Nat) : ByteArray :=
  .mk <| (Array.range (stop - start)).map fun i =>
    let p := start + i
    (p * 31 + p / 256 * 7 + file * 13).toUInt8

/-- The 32-byte file identifier carries the number of the file. -/
private def hashOf (file : Nat) : Bytes 32 :=
  ⟨⟨Array.replicate 32 file.toUInt8⟩, by simp [ByteArray.size]⟩

private def keyOf (r : Run) (peer : Nat) : IdKey := (address r.net peer).key

private def update (file : Nat) (f : File → File) : Script Unit :=
  modify fun r => { r with files := r.files.modify file f }

/-- Handle one event as the client of `peer`. -/
private def handle (peer : Nat) : Messaging.ClientEvent ByteArray → Script Unit
  | .fileOffer _ id _ size hash _ => do
    let file := ((hash.data[0]?).getD 0).toNat
    let some f := (← get).files[file]? | fail s!"offer of an unknown file {file}"
    let wanted := if f.sized then some f.size.toUInt64 else none
    if f.receiver != peer || f.incoming.isSome || size != wanted then
      fail s!"wrong offer of file {file}"
    update file fun f => { f with incoming := some id }
  | .fileControl _ id control => do
    let r ← get
    let mine (f : File) := if id.incoming then f.receiver == peer && f.incoming == some id
      else f.sender == peer && f.outgoing == id
    let some file := r.files.findIdx? mine | fail s!"control of an unknown file"
    if control == .cancel then
      if (r.files[file]?.map (·.cancelled)) != some true then fail s!"file {file} cancelled by nobody"
  | .fileData _ id position data => do
    let some file := (← get).files.findIdx? fun f => f.receiver == peer && f.incoming == some id
      | fail "data of an unknown file"
    let some f := (← get).files[file]? | return
    if f.arrived then fail s!"file {file}: data after its end"
    if position.toNat != f.received then
      fail s!"file {file}: data at {position} instead of {f.received}"
    if data != content file f.received (f.received + data.size) then
      fail s!"file {file}: wrong data at {position}"
    if data.isEmpty && f.received != f.size then
      fail s!"file {file} ended at {f.received} of {f.size}"
    update file fun f =>
      { f with received := f.received + data.size, arrived := f.arrived || data.isEmpty }
  | .fileChunkRequest _ id position length => do
    let some file := (← get).files.findIdx? fun f => f.sender == peer && f.outgoing == id
      | fail "request for an unknown file"
    let some f := (← get).files[file]? | return
    if f.delivered then fail s!"file {file}: request after its end"
    if length == 0 then
      if position.toNat != f.size then fail s!"file {file}: delivered {position} of {f.size}"
      update file fun f => { f with delivered := true }
    else if position.toNat ≤ f.size then
      update file fun f => { f with requests := f.requests.push (position, length) }
  | .contactConnection _ none => fail s!"peer {peer} lost the contact"
  | _ => return

/-- Handle all new events on both clients. -/
private def handleEvents : Script Unit := do
  let r ← get
  let news := r.net.events.extract r.handled r.net.events.size
  set { r with handled := r.net.events.size }
  for (peer, event) in news do
    modify fun r => { r with
      untaken := if peer == 1 then (r.untaken.1 + 1, r.untaken.2) else (r.untaken.1, r.untaken.2 + 1) }
    if let .messaging event := event then handle peer event

private def call (peer : Nat) (op : ClientOp ByteArray (Except ε α)) : Script (Option (Except ε α)) := do
  let r ← get
  let (result, net) := r.net.callMessaging peer op
  set { r with net }
  return result

/-- Run the network for some time and handle all events. -/
private def wait (ms : Nat) : Script Unit := do
  modify fun r => { r with net := r.net.run ms }
  handleEvents

/-- Tell the node of `peer` that its client took up to `n` events. -/
private def take (peer n : Nat) : Script Unit := do
  let r ← get
  let n := min n (if peer == 1 then r.untaken.1 else r.untaken.2)
  let untaken := if peer == 1 then (r.untaken.1 - n, r.untaken.2) else (r.untaken.1, r.untaken.2 - n)
  set { r with untaken, net := r.net.stepUser peer (.clientTook n) }
  handleEvents

private def offer : Script Unit := do
  let r ← get
  let file := r.files.size
  let sender := 1 + (← pick 2)
  let chunk := maxFileChunk
  let size ← match ← pick 8 with
    | 0 => pure 0
    | 1 => pure 1
    | 2 => pure (chunk * (1 + (← pick 4)))
    | 3 => pure (chunk * (1 + (← pick 4)) + 1)
    | 4 => pure (chunk * (1 + (← pick 4)) - 1)
    | _ => pick 60000
  let sized := (← pick 5) != 0
  let sent ← call sender (.sendFile (keyOf r (3 - sender)) 0 (if sized then some size.toUInt64 else none)
    (hashOf file) (text s!"file {file}"))
  match sent with
  | some (.ok outgoing) =>
    modify fun r => { r with files := r.files.push { sender, size, sized, outgoing } }
  | some (.error .full) => return
  | _ => fail s!"offer of file {file} failed"

/-- Send a file control from one of the clients. Returns true if it worked. -/
private def controlFile (file : Nat) (asSender : Bool) (c : FileControl) : Script Bool := do
  let r ← get
  let some f := r.files[file]? | return false
  let peer := if asSender then f.sender else f.receiver
  let some id := if asSender then some f.outgoing else f.incoming | return false
  match ← call peer (.controlFile (keyOf r (3 - peer)) id c) with
  | some (.ok ()) => return true
  | some (.error .full) => return false
  | some (.error e) =>
    -- This can fail if the other client already finished the file.
    unless f.sent || f.received == f.size do
      fail s!"file {file}: {repr c} failed with {repr e}"
    return false
  | none => return false

private def accept (file : Nat) : Script Unit := do
  let some f := (← get).files[file]? | return
  if f.incoming.isNone || f.accepted || f.cancelled then return
  if f.size > 1 && (← pick 3) == 0 then
    let position ← pick f.size
    if ← controlFile file false (.seek position.toUInt64) then
      update file fun f => { f with received := position }
  if ← controlFile file false .accept then
    update file fun f => { f with accepted := true }

private def pause (file : Nat) (asSender paused : Bool) : Script Unit := do
  let some f := (← get).files[file]? | return
  if !f.accepted || f.finished then return
  if (if asSender then f.pausedBySender else f.pausedByReceiver) == paused then return
  -- The sender must wait for the accept control before pausing the file.
  if asSender && f.requests.isEmpty && !f.pausedBySender then return
  if ← controlFile file asSender (if paused then .pause else .accept) then
    update file fun f =>
      if asSender then { f with pausedBySender := paused } else { f with pausedByReceiver := paused }

private def cancel (file : Nat) (asSender : Bool) : Script Unit := do
  let some f := (← get).files[file]? | return
  if f.arrived || f.delivered || f.cancelled || (!asSender && f.incoming.isNone) then return
  if ← controlFile file asSender .cancel then
    update file fun f => { f with cancelled := true, requests := #[] }

/-- Answer up to `n` chunk requests of a file. The node must accept all requested chunks
unless the send window is full. -/
private def answer (file n : Nat) : Script Unit := do
  for _ in [0:n] do
    let r ← get
    let some f := r.files[file]? | return
    let some (position, length) := f.requests[0]? | return
    let start := position.toNat
    let stop := min f.size (start + length)
    let sent ← call f.sender (.sendFileChunk (keyOf r f.receiver) f.outgoing position
      (content file start stop))
    match sent with
    | some (.ok ()) =>
      modify fun r => { r with chunks := r.chunks + 1 }
      -- A short chunk ends the stream. Ignore later requests.
      let short := stop - start < maxFileChunk
      update file fun f => { f with
        requests := if short then #[] else f.requests.extract 1 f.requests.size
        sent := short || (f.sized && stop == f.size) }
    | some (.error .later) => return
    | some (.error e) =>
      if f.cancelled then return
      fail s!"file {file}: requested chunk at {start} of {f.size} refused with {repr e}"
      update file fun f => { f with requests := f.requests.extract 1 f.requests.size }
    | none => return

private def anyStep : Script Unit := do
  let file ← pick (← get).files.size
  let asSender := (← pick 2) == 0
  match ← pick 20 with
  | 0 | 1 => if (← get).files.size < 12 then offer
  | 2 | 3 | 4 => accept file
  | 5 | 6 => pause file asSender true
  | 7 | 8 => pause file asSender false
  | 9 => if (← pick 4) == 0 then cancel file asSender
  | 10 | 11 | 12 | 13 => answer file (1 + (← pick 6))
  | 14 | 15 => take (1 + (← pick 2)) (← pick 40)
  | _ => wait (← pick 300)
  handleEvents

/-- Resume all files and answer all requests until the files end. -/
private def finish : Nat → Script Unit
  | 0 => return
  | fuel + 1 => do
    let count := (← get).files.size
    for file in [0:count] do
      accept file
      pause file true false
      pause file false false
      answer file 1000
    take 1 1_000_000
    take 2 1_000_000
    if (← get).files.all (·.finished) then return
    wait 50
    finish fuel

private def script (steps : Nat) : Script Unit := do
  offer
  for _ in [0:steps] do anyStep
  modify fun r => { r with net := { r.net with faults := { latency := r.net.faults.latency } } }
  finish 1500
  for file in [0:(← get).files.size] do
    let some f := (← get).files[file]? | return
    unless f.finished do
      fail s!"file {file} from {f.sender} of {f.size}: received {f.received}, arrived {f.arrived}, \
        delivered {f.delivered}, {f.requests.size} requests open"

/-- Connect two contacts. We also keep peer 0 running, because we may need a relay. -/
private def pair (noUdp : Array Nat) : Network :=
  let settled := (networkWith noUdp (fun _ => 200) (count := 8)).run 30000
  let one := settled.msg_ 1 (.addContactNoRequest (address settled 2).key)
  let both := (one.msg_ 2 (.addContactNoRequest (address settled 1).key)).run 30000
  { both with asleep := (Array.range 8).filter (· > 2) }

private def runScript (net : Network) (seed steps : Nat) : Run :=
  let random (salt k : Nat) : Nat := (k * 2654435761 + seed * 40503 + salt * 97) / 7 % 100
  let faulty (salt rate k : Nat) : Bool := random salt k < rate
  let faults : Faults :=
    { lose := faulty 1 (seed % 4 * 5), repeated := faulty 2 5, reversed := faulty 3 20
      latency := if seed % 8 < 4 then none else some fun k => .millis (10 + random 4 k) }
  let untaken i := (net.events.filter (·.1 == i)).size
  let start : Run :=
    { net := { net with faults }
      handled := net.events.size
      untaken := (untaken 1, untaken 2)
      random := (seed * 7919 + 17).toUInt64 }
  (script steps start).2

/-- Send two files at once. The client answers the requests of the first one with a chunk every
`delay` milliseconds, or never. Returns the number of milliseconds until the second one is there. -/
private def besideSlow (net : Network) (delay : Option Nat) (size : Nat := 700 * maxFileChunk) :
    Option Nat := Id.run do
  let r : Run := { net, handled := net.events.size, untaken := (0, 0), random := 1 }
  let (keyOf1, keyOf2) := (keyOf r 1, keyOf r 2)
  let data (n : Nat) : ByteArray := ⟨Array.replicate n 7⟩
  let send (net : Network) (size : Nat) (name : String) :=
    net.callMessaging 1 (.sendFile keyOf2 0 (some size.toUInt64) (hashOf size) name.toUTF8)
  let (some (.ok slow), net) := send net 50_000_000 "slow" | return none
  let (some (.ok fast), net) := send net size "fast" | return none
  let mut net := net
  let mut handled := r.handled
  let mut waiting : Array (UInt64 × Nat) := #[]
  let mut slowWaiting : Array (UInt64 × Nat) := #[]
  for i in [1:600] do
    net := net.run 50
    let events := net.events.extract handled net.events.size
    handled := net.events.size
    for (peer, event) in events do
      net := net.stepUser peer (.clientTook 1)
      match event with
      | .messaging (.fileOffer _ id ..) => net := (net.callMessaging 2 (.controlFile keyOf1 id .accept)).2
      | .messaging (.fileChunkRequest _ id position length) =>
        if id == slow then slowWaiting := slowWaiting.push (position, length)
        else if length == 0 then return some (i * 50)
        else waiting := waiting.push (position, length)
      | _ => pure ()
    if delay.any (i * 50 % · == 0) then
      if let some (position, length) := slowWaiting[0]? then
        let (res, next) := net.callMessaging 1 (.sendFileChunk keyOf2 slow position (data length))
        net := next
        if res matches some (.ok ()) then slowWaiting := slowWaiting.eraseIdx! 0
    let mut later := #[]
    for (position, length) in waiting do
      let (res, next) := net.callMessaging 1 (.sendFileChunk keyOf2 fast position (data length))
      net := next
      if !(res matches some (.ok ())) then later := later.push (position, length)
    waiting := later
  return none

private def slowFileChecks (net : Network) : List Check :=
  let within (seconds : Nat) (time : Option Nat) : Bool := time.any (· ≤ seconds * 1000)
  let never := besideSlow net none
  let slowly := besideSlow net (some 100)
  let long := besideSlow net (some 100) (3000 * maxFileChunk)
  [ holds s!"a file arrives beside one that the client never answers (got {never})" (within 5 never)
  , holds s!"or answers slowly (got {slowly})" (within 5 slowly)
  , holds s!"also a longer one (got {long})" (within 15 long) ]

def main (args : List String) : IO UInt32 := do
  let runs := ((args[0]?).bind (·.toNat?)).getD 8
  let first := ((args[1]?).bind (·.toNat?)).getD 0
  let mut checks : List Check := []
  let mut chunks := 0
  for (name, net) in [("UDP", pair #[]), ("relay", pair #[1, 2])] do
    for seed in [first : first + runs] do
      let r := runScript net seed 80
      checks := checks ++
        [ equal s!"{name} script {seed}: {r.files.size} files, {r.chunks} chunks" r.errors.toList []
        , holds s!"{name} script {seed} never runs out of fuel" (!r.net.exhausted) ]
      chunks := chunks + r.chunks
  run (checks ++ slowFileChecks (pair #[]) ++ [holds "the scripts move chunks" (chunks > 0)])
