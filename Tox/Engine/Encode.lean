import Std.Data.TreeMap
import Tox.Api.Interface
import Tox.Base.Codec
import Tox.Base.MsgPack
import Tox.Base.Time
import Tox.Conference.Interface
import Tox.Crypto.Key
import Tox.Group.Interface
import Tox.Framework.Metrics
import Tox.Framework.Program
import Tox.Io.Interface
import Tox.Messaging.Interface
import Tox.Net.Address
import Tox.Node.Node

/-!
MessagePack encoders for replies, events, I/O outputs, logs, and diagnostics
returned by `Tox.Engine.Engine`.

This module implements the wire format of `tox_engine.h` and does not depend on
libsodium.
-/

namespace Tox.Engine

open Crypto Framework Net Wire

/-- Largest unsigned 64-bit integer, used to saturate MessagePack counters. -/
def maxU64 : Nat := 0xffffffffffffffff

/-- Sentinel file size denoting an unknown (streaming) transfer length. -/
def unknownFileSize : UInt64 := 0xffffffffffffffff

/-- Buffer-appending MessagePack writer. -/
abbrev Writer := ByteArray → ByteArray

/-- Append a non-negative integer, saturating at `maxU64`. -/
def putUint (b : ByteArray) (n : Nat) : ByteArray :=
  MsgPack.uint b (min n maxU64)

/-- Append an optional unsigned integer, or `nil` when absent. -/
def putOptionalUint (b : ByteArray) : Option Nat → ByteArray
  | some n => putUint b n
  | none => MsgPack.nil b

/-- Append an optional monotonic deadline in microseconds, or `nil`. -/
def putDue (b : ByteArray) (due : Option Time) : ByteArray :=
  putOptionalUint b (due.map (·.us))

/-- Append an optional byte slice, or `nil` when absent. -/
def putOptionalBin (b : ByteArray) : Option ByteArray → ByteArray
  | some data => MsgPack.bin b data
  | none => MsgPack.nil b

/-- Append a successful result `[true, val]`. -/
def putOk (b : ByteArray) (putVal : Writer) : ByteArray :=
  putVal (MsgPack.bool (MsgPack.array b 2) true)

/-- Append a failed result `[false, code]`. -/
def putErr (b : ByteArray) (code : Nat) : ByteArray :=
  putUint (MsgPack.bool (MsgPack.array b 2) false) code

/-- Append an `Except` result as `[true, val]` or `[false, code]`. -/
def putResult (errCode : ε → Nat) (putVal : α → Writer) (b : ByteArray) :
    Except ε α → ByteArray
  | .ok val => putOk b (putVal val)
  | .error err => putErr b (errCode err)

/-- Append an `Except` result as `[true, nil]` or `[false, code]`. -/
def putUnitResult (errCode : ε → Nat) (b : ByteArray) : Except ε α → ByteArray :=
  putResult errCode (fun _ => MsgPack.nil) b

private def putOptionalKey (b : ByteArray) {role : KeyRole} :
    Option (PublicKey ByteArray role) → ByteArray
  | some k => MsgPack.bin b k.bytes.data
  | none => MsgPack.nil b

/-- Append a MessagePack array from an `Array`. -/
def putArray (b : ByteArray) (xs : Array α) (put : ByteArray → α → ByteArray) : ByteArray :=
  xs.foldl put (MsgPack.array b xs.size)

private def putList (b : ByteArray) (xs : List α) (put : ByteArray → α → ByteArray) : ByteArray :=
  xs.foldl put (MsgPack.array b xs.length)

private def putTuple (b : ByteArray) (fields : List Writer) : ByteArray :=
  fields.foldl (fun acc f => f acc) (MsgPack.array b fields.length)

private def putTagged (b : ByteArray) (tag : Nat) (fields : List Writer) : ByteArray :=
  fields.foldl (fun acc f => f acc) (MsgPack.uint (MsgPack.array b (fields.length + 1)) tag)

private def wBin (d : ByteArray) : Writer := fun b => MsgPack.bin b d
private def wBool (x : Bool) : Writer := fun b => MsgPack.bool b x
private def wUint (n : Nat) : Writer := fun b => putUint b n
private def wOptionalUint (n : Option Nat) : Writer := fun b => putOptionalUint b n
private def wOptionalKey {role : KeyRole} (k : Option (PublicKey ByteArray role)) : Writer :=
  fun b => putOptionalKey b k

/-- Wire code for an optional transport route (0 none, 1 TCP, 2 UDP). -/
def routeCode : Option Transport → Nat
  | none => 0
  | some .tcp => 1
  | some .udp => 2

private def contactStateCode : Messaging.ContactState → Nat
  | .added => 0
  | .requested => 1
  | .offline => 2
  | .online _ => 3

/-- Wire code for `Messaging.ProfileError` (0-based). -/
def profileErrorCode : Messaging.ProfileError → Nat
  | .tooLong => 0

/-- Wire code for `Messaging.AddError` (0-based). -/
def addErrorCode : Messaging.AddError → Nat
  | .tooLong => 0
  | .noMessage => 1
  | .ownKey => 2
  | .alreadySent => 3
  | .newNospam => 4
  | .badKey => 5

/-- Wire code for `Messaging.SendError` (0-based). -/
def sendErrorCode : Messaging.SendError → Nat
  | .unknownContact => 0
  | .offline => 1
  | .empty => 2
  | .tooLong => 3
  | .badType => 4
  | .full => 5
  | .noRoute => 6

/-- Wire code for `Messaging.FileSendError` (0-based). -/
def fileSendErrorCode : Messaging.FileSendError → Nat
  | .unknownContact => 0
  | .offline => 1
  | .nameTooLong => 2
  | .tooMany => 3
  | .full => 4

/-- Wire code for `Messaging.FileControlError` (0-based). -/
def fileControlErrorCode : Messaging.FileControlError → Nat
  | .unknownContact => 0
  | .offline => 1
  | .unknownFile => 2
  | .invalidState => 3
  | .badPosition => 4
  | .full => 5

/-- Wire code for `Messaging.ChunkError` (0-based). -/
def chunkErrorCode : Messaging.ChunkError → Nat
  | .unknownContact => 0
  | .offline => 1
  | .unknownFile => 2
  | .notTransferring => 3
  | .badPosition => 4
  | .badLength => 5
  | .later => 6

/-- Wire code for `Conference.ConferenceError` (0-based). -/
def conferenceErrorCode : Conference.ConferenceError → Nat
  | .unknown => 0
  | .notConnected => 1
  | .contactNotOnline => 2
  | .badCookie => 3
  | .alreadyJoined => 4
  | .full => 5
  | .empty => 6
  | .tooLong => 7
  | .noOnlineSessions => 8
  | .sendFailed => 9
  | .wrongType => 10

/-- Wire code for `Group.GroupError` (0-based). -/
def groupErrorCode : Group.GroupError → Nat
  | .unknownGroup => 0
  | .unknownMember => 1
  | .disconnected => 2
  | .notConnected => 3
  | .empty => 4
  | .tooLong => 5
  | .badNick => 6
  | .badPassword => 7
  | .badInvite => 8
  | .alreadyJoined => 9
  | .permissions => 10
  | .muted => 11
  | .noChange => 12
  | .invalidArg => 13
  | .full => 14
  | .contactNotOnline => 15
  | .sendFailed => 16
  | .keyError => 17

private def layerCode : LayerId → Nat
  | .io => 0
  | .overlay => 1
  | .relayServer => 2
  | .onionRouter => 3
  | .rendezvous => 4
  | .session => 5
  | .messaging => 6
  | .conference => 7
  | .group => 8
  | .api => 9
  | .client => 10

private def logLevelCode : LogLevel → Nat
  | .debug => 0
  | .info => 1
  | .warn => 2
  | .error => 3

private def ipBytes : Ip → ByteArray
  | .v4 a => a.data
  | .v6 a => a.data

/-- Encode one outgoing `Io.Out` record as a tagged MessagePack array. -/
def encodeIo (b : ByteArray) : Io.Out ByteArray → ByteArray
  | .send to data => putTagged b 0 [wBin (ipBytes to.ip), wUint to.port.toNat, wBin data]
  | .connect stream addr =>
    putTagged b 16 [wUint stream.number.toNat, wBin (ipBytes addr.ip), wUint addr.port.toNat]
  | .write stream data =>
    putTagged b 17 [wBool stream.accepted, wUint stream.number.toNat, wBin data]
  | .close stream => putTagged b 18 [wBool stream.accepted, wUint stream.number.toNat]
  | .broadcast port data => putTagged b 19 [wUint port.toNat, wBin data]

private def encodeConferenceEvent (b : ByteArray) : Conference.Event ByteArray → ByteArray
  | .invite peer type cookie =>
    putTagged b 20 [wBin peer.bytes.data, wUint type.toUInt8.toNat, wBin cookie]
  | .connected id => putTagged b 21 [wBin id.toBytes]
  | .message id peer action text =>
    putTagged b 22 [wBin id.toBytes, wBin peer.bytes.data, wBool action, wBin text]
  | .peerName id peer name => putTagged b 23 [wBin id.toBytes, wBin peer.bytes.data, wBin name]
  | .peersChanged id => putTagged b 24 [wBin id.toBytes]
  | .title id peer title => putTagged b 25 [wBin id.toBytes, wOptionalKey peer, wBin title]
  | .unreliable id peer data => putTagged b 26 [wBin id.toBytes, wBin peer.bytes.data, wBin data]

private def encodeGroupEvent (b : ByteArray) : Group.Event ByteArray → ByteArray
  | .invite peer data name =>
    putTagged b 27 [wBin peer.bytes.data, wBin (Wire.encode data), wBin name]
  | .joined grp => putTagged b 28 [wBin grp.bytes.data]
  | .rejected grp reason => putTagged b 29 [wBin grp.bytes.data, wUint reason.toUInt8.toNat]
  | .peerJoined grp peer => putTagged b 30 [wBin grp.bytes.data, wBin peer.bytes.data]
  | .peerExited grp peer exit nick msg =>
    putTagged b 31
      [wBin grp.bytes.data, wBin peer.bytes.data, wUint exit.toUInt8.toNat, wBin nick, wBin msg]
  | .peerNick grp peer nick => putTagged b 32 [wBin grp.bytes.data, wBin peer.bytes.data, wBin nick]
  | .peerStatus grp peer status =>
    putTagged b 33 [wBin grp.bytes.data, wBin peer.bytes.data, wUint status.toUInt8.toNat]
  | .topic grp peer topic => putTagged b 34 [wBin grp.bytes.data, wOptionalKey peer, wBin topic]
  | .message grp peer action text id =>
    putTagged b 35 [wBin grp.bytes.data, wBin peer.bytes.data, wBool action, wBin text, wUint id.toNat]
  | .privateMessage grp peer action text id =>
    putTagged b 36 [wBin grp.bytes.data, wBin peer.bytes.data, wBool action, wBin text, wUint id.toNat]
  -- Tags 37 and 38 omit `reliable`.
  | .custom grp peer _ data => putTagged b 37 [wBin grp.bytes.data, wBin peer.bytes.data, wBin data]
  | .customPrivate grp peer _ data =>
    putTagged b 38 [wBin grp.bytes.data, wBin peer.bytes.data, wBin data]
  | .moderation grp src dst act =>
    putTagged b 39 [wBin grp.bytes.data, wBin src.bytes.data, wBin dst.bytes.data, wUint act.toUInt8.toNat]
  | .peerLimit grp limit => putTagged b 40 [wBin grp.bytes.data, wUint limit.toNat]
  | .privacy grp privacy => putTagged b 41 [wBin grp.bytes.data, wBool privacy.isClosed]
  | .password grp password => putTagged b 42 [wBin grp.bytes.data, wBin password]
  | .topicLock grp locked => putTagged b 43 [wBin grp.bytes.data, wBool locked]
  | .voice grp voice => putTagged b 44 [wBin grp.bytes.data, wUint voice.toUInt8.toNat]
  | .removed grp => putTagged b 45 [wBin grp.bytes.data]
  | .rolesChanged grp => putTagged b 48 [wBin grp.bytes.data]

private def encodeMessagingEvent? (b : ByteArray) :
    Messaging.ClientEvent ByteArray → Option ByteArray
  | .selfConnection route => some (putTagged b 1 [wUint (routeCode route)])
  | .contactConnection key route =>
    some (putTagged b 2 [wBin key.bytes.data, wUint (routeCode route)])
  | .contactRequest sender msg => some (putTagged b 3 [wBin sender.bytes.data, wBin msg])
  | .contactMessage key action text =>
    some (putTagged b 4 [wBin key.bytes.data, wBool action, wBin text])
  | .readReceipt key messageId =>
    some (putTagged b 5 [wBin key.bytes.data, wUint messageId.toNat])
  | .contactName key name => some (putTagged b 6 [wBin key.bytes.data, wBin name])
  | .contactStatusMessage key msg => some (putTagged b 7 [wBin key.bytes.data, wBin msg])
  | .contactStatus key status =>
    some (putTagged b 8 [wBin key.bytes.data, wUint status.toUInt8.toNat])
  | .contactTyping key typing => some (putTagged b 9 [wBin key.bytes.data, wBool typing])
  | .fileOffer key file kind size fileId name =>
    some <| putTagged b 10
      [ wBin key.bytes.data, wUint file.id.toNat, wUint kind.toNat
      , wUint (size.getD unknownFileSize).toNat, wBin fileId.data, wBin name ]
  | .fileData key file pos data =>
    some (putTagged b 11 [wBin key.bytes.data, wUint file.id.toNat, wUint pos.toNat, wBin data])
  | .fileChunkRequest key file pos length =>
    some (putTagged b 12 [wBin key.bytes.data, wUint file.id.toNat, wUint pos.toNat, wUint length])
  | .fileControl key file ctl =>
    let code? : Option Nat := match ctl with
      | .accept => some 0
      | .pause => some 1
      | .cancel => some 2
      | .seek _ => none
    code?.map fun code =>
      putTagged b 13 [wBin key.bytes.data, wBool file.incoming, wUint file.id.toNat, wUint code]
  | .contactReliable key data => some (putTagged b 14 [wBin key.bytes.data, wBin data])
  | .contactUnreliable key data => some (putTagged b 15 [wBin key.bytes.data, wBin data])
  | .contactWindow key => some (putTagged b 47 [wBin key.bytes.data])

/-- Encode one `Api.Event` as a tagged MessagePack array. Returns `none` for
`.messaging (.fileControl _ _ (.seek _))`, which has no tag 13 wire code. -/
def encodeEvent? (b : ByteArray) : Api.Event ByteArray → Option ByteArray
  | .messaging ev => encodeMessagingEvent? b ev
  | .conference ev => some (encodeConferenceEvent b ev)
  | .group ev => some (encodeGroupEvent b ev)

/-- Encode one structured log entry as a tag 46 MessagePack array. -/
def encodeLog (b : ByteArray) (entry : Log) : ByteArray :=
  putTagged b 46
    [wUint (logLevelCode entry.level), wOptionalUint (entry.layer.map layerCode), wBin entry.message.toUTF8]

private def isEmittedEvent : Api.Event ByteArray → Bool
  | .messaging (.fileControl _ _ (.seek _)) => false
  | _ => true

private def stepOutCount (out : Node.StepOut ByteArray) : Nat :=
  let events := out.events.foldl (fun n ev => if isEmittedEvent ev then n + 1 else n) 0
  out.io.size + events + out.logs.size

private def appendStepOut (b : ByteArray) (out : Node.StepOut ByteArray) : ByteArray :=
  let b := out.io.foldl encodeIo b
  let b := out.events.foldl (fun acc ev => (encodeEvent? acc ev).getD acc) b
  out.logs.foldl encodeLog b

/-- Encode output batches as one MessagePack array, keeping each batch in I/O,
event, log order. Suppressed `.seek` events are omitted from the array count. -/
def encodeOutputs (b : ByteArray) (batches : List (Node.StepOut ByteArray)) : ByteArray :=
  let total := batches.foldl (fun n out => n + stepOutCount out) 0
  batches.foldl appendStepOut (MsgPack.array b total)

/-- Encode a 3-element step reply `[value, due_us, [output, ...]]`. -/
def encodeResult (putValue : Writer) (due : Option Time)
    (batches : List (Node.StepOut ByteArray)) : ByteArray :=
  let b := putValue (MsgPack.array .empty 3)
  let b := putDue b due
  encodeOutputs b batches

/-- Encode collection sizes for opcode 92. -/
def encodeSizes (b : ByteArray) (sizes : List Size) : ByteArray :=
  putList b sizes fun acc s =>
    putTuple acc [wBin s.name.toUTF8, wUint s.count, wOptionalUint s.limit, wOptionalUint s.bytes]

private def encodePacketCounts (b : ByteArray) (counts : PacketCounts) : ByteArray :=
  counts.foldl (init := MsgPack.array b counts.size) fun acc kind c =>
    putTuple acc [wUint kind.toNat, wUint c.packets, wUint c.bytes]

private def encodeLayerPairs (b : ByteArray)
    (pairs : Std.TreeMap (LayerId × LayerId) Nat cmpLayerPair) : ByteArray :=
  pairs.foldl (init := MsgPack.array b pairs.size) fun acc (src, dst) n =>
    putTuple acc [wUint (layerCode src), wUint (layerCode dst), wUint n]

/-- Encode runtime counters and per-layer packet counts for opcode 93. -/
def encodeMetrics (b : ByteArray) (m : Metrics)
    (layerCounts : List (LayerId × PacketCounts)) : ByteArray :=
  let b := MsgPack.array b 6
  let b := encodeLayerPairs b m.calls
  let b := encodeLayerPairs b m.events
  let b := m.wakeups.foldl (init := MsgPack.array b m.wakeups.size) fun acc layer n =>
    putTuple acc [wUint (layerCode layer), wUint n]
  let b := encodePacketCounts b m.datagramsIn
  let b := encodePacketCounts b m.datagramsOut
  putList b layerCounts fun acc (layer, counts) =>
    let acc := MsgPack.array acc 2
    let acc := MsgPack.uint acc (layerCode layer)
    encodePacketCounts acc counts

/-- Encode one conference member entry for opcode 17. -/
def encodeConferenceMember (b : ByteArray) (m : Conference.MemberInfo ByteArray) : ByteArray :=
  putTuple b [wBin m.key.bytes.data, wBin m.name, wBool m.isSelf]

/-- Encode the 12-element group info array for opcode 52. -/
def encodeGroupInfo (b : ByteArray) (info : Group.GroupInfo ByteArray) : ByteArray :=
  putTuple b
    [ wBin info.name
    , wBin info.topic
    , wBool info.privacy.isClosed
    , wUint info.peerLimit.toNat
    , wUint info.voice.toUInt8.toNat
    , wBool info.topicLocked
    , wBin info.password
    , wBin info.self.bytes.data
    , wBin info.nick
    , wUint info.role.toUInt8.toNat
    , wUint info.status.toUInt8.toNat
    , wBool (info.state == .connected) ]

/-- Encode one group member entry for opcode 53. -/
def encodeGroupMember (b : ByteArray) (m : Group.GroupMemberInfo ByteArray) : ByteArray :=
  putTuple b [wBin m.key.bytes.data, wBin m.nick, wUint m.role.toUInt8.toNat, wUint m.status.toUInt8.toNat]

/-- Encode the 7-element contact info array for opcode 80. -/
def encodeContactInfo (b : ByteArray) (info : Messaging.ContactInfo ByteArray) : ByteArray :=
  putTuple b
    [ wUint (contactStateCode info.state)
    , wUint (routeCode info.state.route?)
    , wBin info.name
    , wBin info.statusMessage
    , wUint info.userStatus.toUInt8.toNat
    , wBool info.typing
    , wOptionalUint (info.lastSeen.map (·.seconds)) ]

end Tox.Engine
