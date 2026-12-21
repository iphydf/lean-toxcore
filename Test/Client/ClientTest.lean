import Test.Check
import Tox.Client.Client

/-! Test how a client starts, saves the profile, and stops. This uses real sockets. -/

open Tox Std.Async Test
open scoped Tox.Crypto.Sodium

private def isStopped (action : Async α) : Async Bool := do
  try
    discard action
    return false
  catch _ => return true

/-- Wait up to ten seconds until `done` holds. -/
private def eventually (done : IO Bool) : Async Bool := do
  for _ in [0:500] do
    if ← done then return true
    Std.Async.sleep 20
  return false

/-- Check if something ends within ten seconds. -/
private def ends (action : Async α) : Async Bool :=
  EAsync.race (do discard action; return true) (do Std.Async.sleep 10_000; return false)

private def nameOf (client : Client) : Async String :=
  return (String.fromUTF8? (← client.name)).getD "?"

/-- Check if only the owner can read and write a file. This is always true on Windows. -/
@[extern "test_is_private"]
private opaque isPrivate (path : @& String) : IO Bool

private def checks (dir : System.FilePath) : Async (List Check) := do
  let profile := dir / "client.tox"
  let errors ← IO.mkRef 0
  let options : Options :=
    { profile := some profile, localDiscovery := false
      onLog := some fun log => do if log.level == .error then errors.modify (· + 1) }
  -- This isn't our file.
  IO.FS.writeFile (dir / "client.new") "mine"
  let first ← Tox.start options
  let address ← first.address
  discard <| first.setName "one".toUTF8
  let saved ← eventually profile.pathExists
  let ownerOnly ← isPrivate profile.toString
  let other ← try IO.FS.readFile (dir / "client.new") catch _ => pure "gone"

  -- Remove the directory to make saving fail. This also happens on a full disk.
  IO.FS.removeDirAll dir
  discard <| first.setName "two".toUTF8
  let reported ← eventually (return (← errors.get) > 0)
  let nameWhileFailing ← nameOf first
  IO.FS.createDirAll dir
  let savedAgain ← eventually profile.pathExists

  first.stop
  first.stop
  let refused ← isStopped first.address
  let second ← Tox.start options
  let sameAddress := (← second.address).toBytes == address.toBytes
  let reloadedName ← nameOf second
  let waiting ← async second.next
  second.stop
  let nextEnds ← ends (await waiting)
  -- Stop the client in its own handler.
  let third ← Tox.start options
  let handled ← IO.mkRef 0
  let handling ← async <| third.handleEvents fun client _ => do
    handled.modify (· + 1)
    client.stop
  if let some group := ← third.groupNew "group".toUTF8 "nick".toUTF8 then
    discard <| third.groupSetClosed group false
  let handlingEnds ← ends (await handling)

  IO.FS.writeFile (dir / "broken.tox") "not a save file"
  let broken ← isStopped (Tox.start { options with profile := some (dir / "broken.tox") })
  return [
      equal "profile is saved for the owner only" (saved, ownerOnly) (true, true)
    , equal "client reports a failed save and keeps running" (reported, nameWhileFailing) (true, "two")
    , holds "client saves the profile once it can" savedAgain
    , holds "calls fail after stop" refused
    , equal "saving doesn't touch other files" other "mine"
    , holds "next ends when the client stops" nextEnds
    , equal "a handler can stop the client" (handlingEnds, ← handled.get) (true, 1)
    , equal "restarted client has the same address and the last name"
        (sameAddress, reloadedName) (true, "two")
    , holds "start rejects a broken profile" broken ]

/-- Check that an offline client keeps trying to join the network. The bootstrap node and
the relay are plain sockets here, and we never reply. -/
private def offlineChecks : Async (List Check) := do
  let node ← Io.Udp.open 0 false
  let relay ← Io.Tcp.new none false
  let some relayPort ← relay.listenPort 0 false | return [holds "listen" false]
  let localhost : Net.Ip := .v4 ⟨⟨#[127, 0, 0, 1]⟩, rfl⟩
  let (nodeKey, entropy) := (← Crypto.Sodium.freshEntropy).secretKey (role := .node)
  let (relayKey, _) := entropy.secretKey (role := .node)
  let client ← Tox.start
    { localDiscovery := false, joinInterval := .millis 100
      bootstrap := #[⟨⟨localhost, ← node.port⟩, nodeKey.publicKey⟩]
      relays := #[⟨⟨localhost, relayPort⟩, relayKey.publicKey⟩] }
  let mut requests := 0
  let mut connects := 0
  let deadline := (← IO.monoMsNow) + 2000
  while (requests < 3 || connects < 3) && (← IO.monoMsNow) < deadline do
    match ← Selectable.one #[
      .case node.recvSelector fun _ => pure (some none),
      .case relay.events.recvSelector fun event => pure (some (some event)),
      .case (← Selector.sleep 100) fun _ => pure none ] with
    | some none => requests := requests + 1
    | some (some (.accepted stream)) =>
      connects := connects + 1
      relay.close stream
    | _ => pure ()
  client.stop
  relay.closeAll
  return [equal "an offline client keeps trying its bootstrap node and its relay"
    (decide (requests ≥ 3), decide (connects ≥ 3)) (true, true)]

def main : IO UInt32 := do
  let base := (← IO.getEnv "TEST_TMPDIR").getD "/tmp"
  let dir : System.FilePath := base / "client_test"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  run ((← (checks dir).block) ++ (← offlineChecks.block))
