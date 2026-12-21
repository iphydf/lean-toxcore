import Tox.Api.Interface
import Tox.Base.Bytes
import Tox.Base.Codec
import Tox.Base.MsgPack
import Tox.Base.Time
import Tox.Conference.Interface
import Tox.Crypto.Key
import Tox.Crypto.Sodium
import Tox.Engine.Encode
import Tox.Group.Interface
import Tox.Io.Interface
import Tox.Messaging.Interface
import Tox.Net.Address
import Tox.Node.Node
import Tox.Node.Save
import Tox.Session.Interface
import Tox.Save.Conference
import Tox.Save.Group
import Tox.Wire.Common

/-!
Versioned single-step MessagePack engine boundary for `tox_engine.h`.

This module binds `Tox.Node` to libsodium, decodes strict MessagePack inputs,
dispatches commands to `Tox.Node`, and exports the four pure C entry points:
`lean_tox_version`, `lean_tox_start`, `lean_tox_step`, and `lean_tox_stop`.
Reply and output encoding lives in `Tox.Engine.Encode`.

Inputs are parsed and validated in full before touching the node. That leaves
the state unchanged on malformed input and keeps the node at reference count 1
during each step.
-/

namespace Tox.Engine

open Crypto Framework Net Wire
open scoped Tox.Crypto.Sodium

/-- Default event budget used when `clientWindow` is nil (auto-refill mode). -/
def defaultClientWindow : Nat := 1_000_000

/-- Maximum byte length accepted in one op 5 `streamData` chunk (L5). -/
def maxStreamDataChunk : Nat := 65536

/-- Edge converter between libsodium secrets and raw 32-byte values. -/
def secretCodec : Save.SecretCodec Sodium.Secret :=
  ⟨Sodium.Secret.ofBytes, Sodium.Secret.toBytes⟩

/-- Concrete node type driven by the engine. -/
abbrev EngineNode := Node ByteArray Sodium.Secret

/-- Engine state held by the C wrapper between steps. -/
structure State where
  node : EngineNode
  autoRefill : Bool

/-- Parsed startup options from the 12-element MessagePack array. -/
structure StartOptions where
  node : Node.Options
  save : Option ByteArray
  secretKey : Option (Bytes 32)
  autoRefill : Bool

private def mkClock (nowUs unixS : UInt64) : Clock :=
  { now := Time.ofMicros nowUs.toNat, unix := UnixTime.ofSeconds unixS.toNat }

/-- Build a socket address from a 4-byte IPv4 or 16-byte IPv6 address. -/
def address? (ip : ByteArray) (port : UInt16) : Option SocketAddr :=
  if let some a := Bytes.ofByteArray? (n := 4) ip then some ⟨.v4 a, port⟩
  else if let some a := Bytes.ofByteArray? (n := 16) ip then some ⟨.v6 a, port⟩
  else none

private def handshakeMode? : UInt8 → Option Session.HandshakeMode
  | 0 => some .classic
  | 1 => some .preferNoise
  | 2 => some .noiseOnly
  | _ => none

private def fileControl? (ctl : UInt8) (pos : UInt64) : Option Messaging.FileControl :=
  match ctl with
  | 0 => some .accept
  | 1 => some .pause
  | 2 => some .cancel
  | 3 => some (.seek pos)
  | _ => none

/-- Positional MessagePack argument reader tracking `(byteOffset, itemsRead)`. -/
private abbrev Args := StateT (Nat × Nat) (ReaderT ByteArray Option)

namespace Args

private def liftOption (x : Option α) : Args α :=
  fun st _ => x.map (·, st)

private def take (read : ByteArray → Nat → Option (α × Nat)) : Args α :=
  fun (pos, count) data =>
    (read data pos).map fun (val, next) => (val, (next, count + 1))

private def takeOption (read : ByteArray → Nat → Option (α × Nat)) : Args (Option α) :=
  fun (pos, count) data =>
    match MsgPack.nil? data pos with
    | some next => some (none, (next, count + 1))
    | none => (read data pos).map fun (val, next) => (some val, (next, count + 1))

private def uint : Args Nat := take MsgPack.uint?
private def u8 : Args UInt8 := take MsgPack.u8?
private def u16 : Args UInt16 := take MsgPack.u16?
private def u32 : Args UInt32 := take MsgPack.u32?
private def u64 : Args UInt64 := take MsgPack.u64?
private def bool : Args Bool := take MsgPack.bool?
private def bin : Args ByteArray := take MsgPack.bin?
private def optionalBin : Args (Option ByteArray) := takeOption MsgPack.bin?
private def optionalU64 : Args (Option UInt64) := takeOption MsgPack.u64?

private def bytes32 : Args (Bytes 32) := do
  liftOption (Bytes.ofByteArray? (← bin))

private def pubKey (role : KeyRole) : Args (PublicKey ByteArray role) := do
  liftOption (PublicKey.ofBytes? (role := role) (← bin))

private def user : Args (PublicKey ByteArray .identity) := pubKey .identity
private def member : Args (PublicKey ByteArray .member) := pubKey .member

private def groupId : Args (Group.GroupId ByteArray) := do
  liftOption (SignPublicKey.ofBytes? (role := .group) (← bin))

private def conferenceId : Args Conference.Id := do
  liftOption (Conference.Id.ofBytes? (← bin))

private def addr : Args SocketAddr := do
  let ip ← bin
  let port ← u16
  liftOption (address? ip port)

private def nodeInfo : Args (NodeInfo ByteArray) := do
  let a ← addr
  let k ← pubKey .node
  pure ⟨a, k⟩

private def streamId : Args StreamId := do
  let accepted ← bool
  let num ← u64
  pure ⟨accepted, num⟩

private def runExact (data : ByteArray) (startPos expected : Nat) (p : Args α) : Option α := do
  let (val, (pos, count)) ← p (startPos, 0) data
  guard (count == expected && pos == data.size)
  some val

end Args

/-- Parse and validate the 12-element startup options MessagePack array. -/
def parseOptions (data : ByteArray) : Option StartOptions := do
  let startPos ← MsgPack.arrayOf? data 0 12
  Args.runExact data startPos 12 do
    let ver ← Args.uint
    Args.liftOption (guard (ver == Api.interfaceVersion.toNat))
    let udp ← Args.bool
    let ipv6 ← Args.bool
    let lan ← Args.bool
    let relayServer ← Args.bool
    let onionRouter ← Args.bool
    let conferences ← Args.bool
    let groups ← Args.bool
    let handshakeMode ← Args.liftOption (handshakeMode? (← Args.u8))
    let save ← Args.optionalBin
    let rawSecret ← Args.optionalBin
    let secretKey ← match rawSecret with
      | none => pure none
      | some raw => some <$> Args.liftOption (Bytes.ofByteArray? (n := 32) raw)
    Args.liftOption (guard !(save.isSome && secretKey.isSome))
    let clientWindow ← Args.optionalU64
    let (initialClientWindow, autoRefill) := match clientWindow with
      | some n => (n.toNat, false)
      | none => (defaultClientWindow, true)
    let node : Node.Options :=
      { udp, ipv6, lan, relayServer, onionRouter, conferences, groups
        handshakeMode, initialClientWindow }
    pure { node, save, secretKey, autoRefill }

/-- Return the credits that raise `clientWindow` to `defaultClientWindow`. A
negative window needs more credits. -/
private def refillNeeded (node : EngineNode) : Nat :=
  ((defaultClientWindow : Int) - node.clientWindow).toNat

private abbrev RunOut := Writer × EngineNode × Node.StepOut ByteArray
private abbrev Runner := EngineNode → Clock → Entropy ByteArray Sodium.Secret → RunOut

private def runConst (w : Writer) : Runner :=
  fun node _ _ => (w, node, {})

private def runInput (input : Node.Input ByteArray) : Runner :=
  fun node clock entropy =>
    let (node, out) := node.step clock entropy input
    (MsgPack.nil, node, out)

private def runClientTook (autoRefill : Bool) (count : Nat) : Runner :=
  fun node clock entropy =>
    -- In auto-refill mode, cap the credit so `clientWindow` stays at or below
    -- `defaultClientWindow` while still running a drain pass and clamping time.
    let taken := if autoRefill then min count (refillNeeded node) else count
    runInput (.clientTook taken) node clock entropy

private def runMessaging (op : Messaging.ClientOp ByteArray α) (encode : α → Writer) : Runner :=
  fun node clock entropy =>
    let (res, node, out) := node.callMessaging clock entropy op
    (encode res, node, out)

private def runMessagingResult (errCode : ε → Nat)
    (op : Messaging.ClientOp ByteArray (Except ε α)) (putVal : α → Writer) : Runner :=
  runMessaging op fun res b => putResult errCode putVal b res

private def runMessagingUnit (errCode : ε → Nat)
    (op : Messaging.ClientOp ByteArray (Except ε α)) : Runner :=
  runMessaging op fun res b => putUnitResult errCode b res

private def runConference (op : Conference.ClientOp ByteArray α) (encode : α → Writer) : Runner :=
  fun node clock entropy =>
    let (res, node, out) := node.callConference clock entropy op
    (encode res, node, out)

private def runConferenceResult
    (op : Conference.ClientOp ByteArray (Except Conference.ConferenceError α))
    (putVal : α → Writer) : Runner :=
  runConference op fun res b => putResult conferenceErrorCode putVal b res

private def runConferenceUnit
    (op : Conference.ClientOp ByteArray (Except Conference.ConferenceError α)) : Runner :=
  runConference op fun res b => putUnitResult conferenceErrorCode b res

private def runGroup (op : Group.Op ByteArray α) (encode : α → Writer) : Runner :=
  fun node clock entropy =>
    let (res, node, out) := node.callGroup clock entropy op
    (encode res, node, out)

private def runGroupResult (op : Group.Op ByteArray (Except Group.GroupError α))
    (putVal : α → Writer) : Runner :=
  runGroup op fun res b => putResult groupErrorCode putVal b res

private def runGroupUnit (op : Group.Op ByteArray (Except Group.GroupError α)) : Runner :=
  runGroup op fun res b => putUnitResult groupErrorCode b res

/-- Run a group call and append events built from its return value. These events
come from `Node.call`, so they are not charged against `clientWindow`. -/
private def runGroupUnitEvents (op : Group.Op ByteArray (Except Group.GroupError α))
    (events : α → Array (Api.Event ByteArray)) : Runner :=
  fun node clock entropy =>
    let (res, node, out) := node.callGroup clock entropy op
    match res with
    | .ok val =>
      let extra := events val
      let out := if extra.isEmpty then out else { out with events := out.events ++ extra }
      (fun b => putOk b MsgPack.nil, node, out)
    | .error err => (fun b => putErr b (groupErrorCode err), node, out)

private def runSave : Runner :=
  fun node clock _ =>
    let bytes := Node.Save.encodeNode secretCodec node clock.unix
    (fun b => MsgPack.bin b bytes, node, {})

private def runGroupSaveOne (grp : Group.GroupId ByteArray) : Runner :=
  fun node clock entropy =>
    let (res, node, out) := node.callGroup clock entropy (.saveOne grp)
    let encoded := res.bind (Node.Save.encodeGroup? secretCodec node.keys)
    (fun b => putOptionalBin b encoded, node, out)

private def parseOp (autoRefill : Bool) : Nat → Args Runner
  -- System and I/O inputs (0..8).
  | 0 => pure (runInput .wakeUp)
  | 1 => do
    let a ← Args.addr
    let data ← Args.bin
    pure (runInput (.io (.datagram a data)))
  | 2 => do pure (runInput (.io (.bootstrap (← Args.nodeInfo))))
  | 3 => do pure (runInput (.io (.addRelay (← Args.nodeInfo))))
  | 4 => do pure (runInput (.io (.accepted ⟨true, ← Args.u64⟩)))
  | 5 => do
    let s ← Args.streamId
    let data ← Args.bin
    Args.liftOption (if data.size ≤ maxStreamDataChunk then some () else none)
    pure (runInput (.io (.streamData s data)))
  | 6 => do pure (runInput (.io (.streamClosed (← Args.streamId))))
  | 7 => do
    let s ← Args.streamId
    let writable ← Args.bool
    pure (runInput (.io (.streamWritable s writable)))
  | 8 => do pure (runClientTook autoRefill (← Args.u64).toNat)
  -- Conferences (10..20).
  | 10 => do
    let audio ← Args.bool
    let kind : Conference.ConferenceType := if audio then .av else .text
    pure <| runConferenceResult (.create kind) fun id b => MsgPack.bin b id.toBytes
  | 11 => do
    let id ← Args.conferenceId
    let peer ← Args.user
    pure (runConferenceUnit (.invite id peer))
  | 12 => do
    let peer ← Args.user
    let cookie ← Args.bin
    pure <| runConferenceResult (.join peer cookie) fun id b => MsgPack.bin b id.toBytes
  | 13 => do
    let id ← Args.conferenceId
    let permanent ← Args.bool
    pure (runConferenceUnit (.leave id permanent))
  | 14 => do
    let id ← Args.conferenceId
    let action ← Args.bool
    let text ← Args.bin
    pure (runConferenceUnit (.sendMessage id action text))
  | 15 => do
    let id ← Args.conferenceId
    let title ← Args.bin
    pure (runConferenceUnit (.setTitle id title))
  | 16 => do
    let id ← Args.conferenceId
    let data ← Args.bin
    pure (runConferenceUnit (.sendUnreliable id data))
  | 17 => do
    let id ← Args.conferenceId
    pure <| runConference (.peers id) fun members b =>
      putArray b members encodeConferenceMember
  | 18 => do
    let id ← Args.conferenceId
    pure <| runConference (.title id) fun title b => putOptionalBin b title
  | 19 =>
    pure <| runConference .list fun ids b =>
      putArray b ids fun acc id => MsgPack.bin acc id.toBytes
  | 20 => do
    let id ← Args.conferenceId
    pure <| runConference (.saveOne id) fun saved b =>
      putOptionalBin b (saved.map Save.Conference.encodeOne)
  -- Groups (30..55).
  | 30 => do
    let closed ← Args.bool
    let name ← Args.bin
    let nick ← Args.bin
    let privacy : Group.Privacy := if closed then .closed else .open_
    pure <| runGroupResult (.create privacy name nick) fun id b => MsgPack.bin b id.bytes.data
  | 31 => do
    let rawGrp ← Args.bin
    let nick ← Args.bin
    let password ← Args.bin
    match SignPublicKey.ofBytes? (role := .group) rawGrp with
    | none => pure (runConst fun b => putErr b (groupErrorCode .badInvite))
    | some grp => pure (runGroupUnit (.join grp nick password))
  | 32 => do
    let peer ← Args.user
    let rawInvite ← Args.bin
    let nick ← Args.bin
    let password ← Args.bin
    match Wire.decode (α := Group.InviteData ByteArray) rawInvite with
    | none => pure (runConst fun b => putErr b (groupErrorCode .badInvite))
    | some invite =>
      pure <| runGroupResult (.accept peer invite nick password) fun id b =>
        MsgPack.bin b id.bytes.data
  | 33 => do
    let grp ← Args.groupId
    let peer ← Args.user
    pure (runGroupUnit (.invite grp peer))
  | 34 => do
    let grp ← Args.groupId
    let part ← Args.bin
    pure (runGroupUnitEvents (.leave grp part) (Api.groupLeaveEvents grp))
  | 35 => do
    let grp ← Args.groupId
    pure (runGroupUnitEvents (.disconnect grp) (Api.groupExitedEvents grp))
  | 36 => do
    let grp ← Args.groupId
    let action ← Args.bool
    let text ← Args.bin
    pure <| runGroupResult (.sendMessage grp action text) fun sent b => putUint b sent.id.toNat
  | 37 => do
    let grp ← Args.groupId
    let mem ← Args.member
    let action ← Args.bool
    let text ← Args.bin
    pure <| runGroupResult (.sendPrivate grp mem action text) fun id b => putUint b id.toNat
  | 38 => do
    let grp ← Args.groupId
    let reliable ← Args.bool
    let data ← Args.bin
    pure (runGroupUnit (.sendCustom grp reliable data))
  | 39 => do
    let grp ← Args.groupId
    let mem ← Args.member
    let reliable ← Args.bool
    let data ← Args.bin
    pure (runGroupUnit (.sendCustomPrivate grp mem reliable data))
  | 40 => do
    let grp ← Args.groupId
    let nick ← Args.bin
    pure (runGroupUnit (.setNick grp nick))
  | 41 => do
    let grp ← Args.groupId
    let status ← Args.liftOption (Group.Status.ofUInt8? (← Args.u8))
    pure (runGroupUnit (.setStatus grp status))
  | 42 => do
    let grp ← Args.groupId
    let topic ← Args.bin
    pure (runGroupUnit (.setTopic grp topic))
  | 43 => do
    let grp ← Args.groupId
    let mem ← Args.member
    let ignored ← Args.bool
    pure (runGroupUnit (.setIgnored grp mem ignored))
  | 44 => do
    let grp ← Args.groupId
    let mem ← Args.member
    let role ← Args.liftOption (Group.Role.ofUInt8? (← Args.u8))
    pure (runGroupUnit (.setRole grp mem role))
  | 45 => do
    let grp ← Args.groupId
    let mem ← Args.member
    pure <| runGroupUnitEvents (.kick grp mem) fun
      | some p => Api.groupExitedEvents grp #[p]
      | none => #[]
  | 46 => do
    let grp ← Args.groupId
    let limit ← Args.u16
    pure (runGroupUnit (.setPeerLimit grp limit))
  | 47 => do
    let grp ← Args.groupId
    let closed ← Args.bool
    let privacy : Group.Privacy := if closed then .closed else .open_
    pure (runGroupUnitEvents (.setPrivacy grp privacy) (Api.groupPrivacyEvents grp privacy))
  | 48 => do
    let grp ← Args.groupId
    let password ← Args.bin
    pure (runGroupUnit (.setPassword grp password))
  | 49 => do
    let grp ← Args.groupId
    let voice ← Args.liftOption (Group.Voice.ofUInt8? (← Args.u8))
    pure (runGroupUnit (.setVoice grp voice))
  | 50 => do
    let grp ← Args.groupId
    let locked ← Args.bool
    pure (runGroupUnit (.setTopicLock grp locked))
  | 51 =>
    pure <| runGroup .list fun ids b =>
      putArray b ids fun acc id => MsgPack.bin acc id.bytes.data
  | 52 => do
    let grp ← Args.groupId
    pure <| runGroup (.info grp) fun info b =>
      match info with
      | some i => encodeGroupInfo b i
      | none => MsgPack.nil b
  | 53 => do
    let grp ← Args.groupId
    pure <| runGroup (.members grp) fun members b =>
      putArray b members encodeGroupMember
  | 54 => do pure (runGroupSaveOne (← Args.groupId))
  | 55 => do
    let grp ← Args.groupId
    let nick ← Args.bin
    let password ← Args.bin
    pure (runGroupUnitEvents (.rejoin grp nick password) (Api.groupExitedEvents grp))
  -- Self and profile (60..69).
  | 60 => pure <| runMessaging .address fun a b => MsgPack.bin b a.toBytes
  | 61 => pure <| runMessaging .nospam fun ns b => MsgPack.bin b ns.data
  | 62 => do
    match Bytes.ofByteArray? (n := 4) (← Args.bin) with
    | some ns => pure <| runMessaging (.setNospam ns) fun () b => MsgPack.bool b true
    | none => pure (runConst fun b => MsgPack.bool b false)
  | 63 => pure <| runMessaging .selfConnection fun r b => MsgPack.uint b (routeCode r)
  | 64 => do pure (runMessagingUnit profileErrorCode (.setName (← Args.bin)))
  | 65 => do pure (runMessagingUnit profileErrorCode (.setStatusMessage (← Args.bin)))
  | 66 => do
    match Messaging.UserStatus.ofUInt8? (← Args.u8) with
    | some st => pure <| runMessaging (.setUserStatus st) fun () b => MsgPack.bool b true
    | none => pure (runConst fun b => MsgPack.bool b false)
  | 67 => pure <| runMessaging .name fun name b => MsgPack.bin b name
  | 68 => pure <| runMessaging .statusMessage fun msg b => MsgPack.bin b msg
  | 69 => pure <| runMessaging .userStatus fun st b => MsgPack.uint b st.toUInt8.toNat
  -- Contacts (70..80).
  | 70 => do
    let rawId ← Args.bin
    let msg ← Args.bin
    match Messaging.Address.ofBytes? rawId with
    | some addr =>
      pure <| runMessagingResult addErrorCode (.addContact addr msg) fun () b =>
        MsgPack.bin b addr.key.bytes.data
    | none => pure (runConst fun b => putErr b (addErrorCode .badKey))
  | 71 => do
    match PublicKey.ofBytes? (role := .identity) (← Args.bin) with
    | some key => pure (runMessagingUnit addErrorCode (.addContactNoRequest key))
    | none => pure (runConst fun b => putErr b (addErrorCode .badKey))
  | 72 => do pure <| runMessaging (.deleteContact (← Args.user)) fun ok b => MsgPack.bool b ok
  | 73 => do
    let key ← Args.user
    let action ← Args.bool
    let text ← Args.bin
    pure <| runMessagingResult sendErrorCode (.sendMessage key action text) fun id b =>
      putUint b id.toNat
  | 74 => do
    let key ← Args.user
    let typing ← Args.bool
    pure <| runMessaging (.setTyping key typing) fun ok b => MsgPack.bool b ok
  | 75 => do
    let key ← Args.user
    pure <| runMessaging (.contactInfo key) fun info b => MsgPack.bool b info.isSome
  | 76 => do
    let key ← Args.user
    pure <| runMessaging (.contactInfo key) fun info b =>
      MsgPack.uint b (routeCode (info.bind (·.state.route?)))
  | 77 => do
    let key ← Args.user
    let data ← Args.bin
    pure (runMessagingUnit sendErrorCode (.sendReliable key data))
  | 78 => do
    let key ← Args.user
    let data ← Args.bin
    pure (runMessagingUnit sendErrorCode (.sendUnreliable key data))
  | 79 =>
    pure <| runMessaging .contacts fun keys b =>
      putArray b keys fun acc k => MsgPack.bin acc k.bytes.data
  | 80 => do
    let key ← Args.user
    pure <| runMessaging (.contactInfo key) fun info b =>
      match info with
      | some i => encodeContactInfo b i
      | none => MsgPack.nil b
  -- Files (85..87).
  | 85 => do
    let key ← Args.user
    let kind ← Args.u32
    let rawSize ← Args.u64
    let fileId ← Args.bytes32
    let name ← Args.bin
    let size := if rawSize == unknownFileSize then none else some rawSize
    pure <| runMessagingResult fileSendErrorCode (.sendFile key kind size fileId name) fun fid b =>
      putUint b fid.id.toNat
  | 86 => do
    let key ← Args.user
    let incoming ← Args.bool
    let file ← Args.u64
    let ctl ← Args.u8
    let pos ← Args.u64
    let control ← Args.liftOption (fileControl? ctl pos)
    pure (runMessagingUnit fileControlErrorCode (.controlFile key ⟨incoming, file⟩ control))
  | 87 => do
    let key ← Args.user
    let file ← Args.u64
    let pos ← Args.u64
    let data ← Args.bin
    pure (runMessagingUnit chunkErrorCode (.sendFileChunk key ⟨false, file⟩ pos data))
  -- Persistence and diagnostics (90..94).
  | 90 => pure runSave
  | 91 => pure fun node clock _ =>
    let text := (node.status clock.now).toUTF8
    (fun b => MsgPack.bin b text, node, {})
  | 92 => pure fun node _ _ =>
    let encoded := encodeSizes .empty node.sizes
    (fun b => b ++ encoded, node, {})
  | 93 => pure fun node _ _ =>
    let encoded := encodeMetrics .empty node.metrics node.layerCounts
    (fun b => b ++ encoded, node, {})
  | 94 => pure fun node _ _ =>
    let secret := node.exportIdentitySecret.map fun sk => (Sodium.secretToBytes sk).data
    (fun b => putOptionalBin b secret, node, {})
  | _ => Args.liftOption none

private def parseCommand (autoRefill : Bool) (input : ByteArray) : Option Runner := do
  let (count, pos) ← MsgPack.array? input 0
  guard (count ≥ 1)
  let (op, argPos) ← MsgPack.uint? input pos
  Args.runExact input argPos (count - 1) (parseOp autoRefill op)

/-- Return the protocol version of the engine interface. -/
@[export lean_tox_version]
def version (_ : Unit) : UInt32 :=
  Api.interfaceVersion

/-- Start a new engine from a 12-element MessagePack options array and a 32-byte
seed. Returns `none` on malformed options, version mismatch, bad save data, or
an invalid seed length. -/
@[export lean_tox_start]
def start (options : ByteArray) (nowUs unixS : UInt64) (seed : ByteArray) :
    Option (State × ByteArray) := do
  let seedBytes ← Bytes.ofByteArray? (n := 32) seed
  let opts ← parseOptions options
  let (identityKey, saved, keys) ← match opts.save, opts.secretKey with
    | some raw, none => do
      let (sk, saved, keys) ← Node.Save.decodeNode? secretCodec raw
      some (some sk, saved, keys)
    | none, some sk => some (some (Sodium.secretOfBytes sk), {}, .empty)
    | none, none => some (none, {}, .empty)
    | some _, some _ => none
  let clock := mkClock nowUs unixS
  let (node, ioOut, logs) :=
    Node.start opts.node clock (Sodium.entropyOfSeed seedBytes)
      (identityKey := identityKey) (saved := saved) (keys := keys)
  let b := MsgPack.array .empty 4
  let b := MsgPack.bin b node.identityPublic.bytes.data
  let b := MsgPack.bin b node.nodePublic.bytes.data
  let b := putDue b node.latest
  let b := encodeOutputs b [{ io := ioOut, logs }]
  some (⟨node, opts.autoRefill⟩, b)

/-- Advance the engine by one MessagePack command. Returns an empty byte array
with `state` unchanged when `seed` is not 32 bytes or `input` is malformed. -/
@[export lean_tox_step]
def step (state : State) (nowUs unixS : UInt64) (seed input : ByteArray) :
    State × ByteArray :=
  match Bytes.ofByteArray? (n := 32) seed, parseCommand state.autoRefill input with
  | some seedBytes, some run =>
    let ⟨node, autoRefill⟩ := state
    let clock := mkClock nowUs unixS
    let (putVal, node, out) := run node clock (Sodium.entropyOfSeed seedBytes)
    let taken := refillNeeded node
    let (node, batches) :=
      if autoRefill && taken > 0 then
        let drainSeed := (Crypto.sha256 (seedBytes.data ++ "drain".toUTF8)).bytes.toConcrete
        let (node, drained) :=
          node.step clock (Sodium.entropyOfSeed drainSeed) (.clientTook taken)
        (node, [out, drained])
      else
        (node, [out])
    let reply := encodeResult putVal node.latest batches
    (⟨node, autoRefill⟩, reply)
  | _, _ => (state, .empty)

/-- Stop the engine and return the encoded `[output, ...]` array, or an empty
byte array when `seed` is not 32 bytes. -/
@[export lean_tox_stop]
def stop (state : State) (nowUs unixS : UInt64) (seed : ByteArray) : ByteArray :=
  match Bytes.ofByteArray? (n := 32) seed with
  | none => .empty
  | some seedBytes =>
    let ⟨node, _⟩ := state
    let (_, out) := node.stop (mkClock nowUs unixS) (Sodium.entropyOfSeed seedBytes)
    encodeOutputs .empty [out]

end Tox.Engine
