import Test.Check
import Tox.Api.Interface
import Tox.Base.Bytes
import Tox.Base.BoundedArray
import Tox.Base.MsgPack
import Tox.Base.Time
import Tox.Base.WireBytes
import Tox.Crypto.Key
import Tox.Crypto.Sodium
import Tox.Engine.Engine
import Tox.Net.Address

/-!
Unit and round-trip tests for `Tox.Engine.Engine` and `Tox.MsgPack`.

Covers MessagePack encoding and strict decoding, output tag encoding, startup
options, identity persistence, contact and profile calls, real libsodium save and
reload (including single-chat exports and saved-relay startup outputs), bounded
and auto-refill `clientWindow`, group return-value events, diagnostics, and stop.
-/

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Tox.Engine Test
open scoped Tox.Crypto.Sodium

private local instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

private def nowUs : UInt64 := 1_700_000_000_000_000
private def unixS : UInt64 := 1_700_000_000
private def maxU64Hex : String := "cf" ++ "ffffffffffffffff"

private def bytes32 (n : UInt8) : Bytes 32 :=
  ⟨⟨Array.replicate 32 n⟩, by simp [ByteArray.size]⟩

private def key (n : UInt8) : PublicKey ByteArray .identity :=
  ⟨Fixed.ofConcrete (bytes32 n)⟩

private def memKey (n : UInt8) : PublicKey ByteArray .member :=
  ⟨Fixed.ofConcrete (bytes32 n)⟩

private def grpKey (n : UInt8) : Group.GroupId ByteArray :=
  ⟨Fixed.ofConcrete (bytes32 n)⟩

private def keyHex (n : UInt8) : String :=
  toHex (bytes32 n).data

private def seed (n : UInt8) : ByteArray :=
  .mk (Array.replicate 32 n)

private def addr4 : SocketAddr :=
  ⟨.v4 ((Bytes.ofByteArray? (.mk #[1, 2, 3, 4])).getD default), 33445⟩

private def big : ByteArray := .mk (Array.replicate 300 1)

private def flipFirst (b : ByteArray) : ByteArray :=
  if h : 0 < b.size then b.set 0 (b[0] ^^^ 1) h else b

private def ioHex (o : Io.Out ByteArray) : String :=
  toHex (encodeIo .empty o)

private def eventHex (ev : Api.Event ByteArray) : Option String :=
  (encodeEvent? .empty ev).map toHex

private def mkOpts (ver : Nat := Api.interfaceVersion.toNat) (udp : Bool := true)
    (ipv6 : Bool := true) (lan : Bool := false) (host : Bool := false)
    (onionRouter : Bool := true) (conferences : Bool := true) (groups : Bool := true)
    (handshake : Nat := 0) (save : Option ByteArray := none)
    (secretKey : Option ByteArray := none) (clientWindow : Option Nat := none) : ByteArray :=
  let b := MsgPack.array .empty 12
  let b := MsgPack.uint b ver
  let b := MsgPack.bool b udp
  let b := MsgPack.bool b ipv6
  let b := MsgPack.bool b lan
  let b := MsgPack.bool b host
  let b := MsgPack.bool b onionRouter
  let b := MsgPack.bool b conferences
  let b := MsgPack.bool b groups
  let b := MsgPack.uint b handshake
  let b := match save with | some d => MsgPack.bin b d | none => MsgPack.nil b
  let b := match secretKey with | some d => MsgPack.bin b d | none => MsgPack.nil b
  match clientWindow with | some n => MsgPack.uint b n | none => MsgPack.nil b

private def mkRequest (op : Nat) (args : List (ByteArray → ByteArray) := []) : ByteArray :=
  args.foldl (fun b f => f b) (MsgPack.uint (MsgPack.array .empty (args.length + 1)) op)

private def aBool (x : Bool) (b : ByteArray) : ByteArray := MsgPack.bool b x
private def aUint (n : Nat) (b : ByteArray) : ByteArray := MsgPack.uint b n
private def aBin (d : ByteArray) (b : ByteArray) : ByteArray := MsgPack.bin b d
private def aStr (s : String) (b : ByteArray) : ByteArray := MsgPack.bin b s.toUTF8

private def readOptionalUint (data : ByteArray) (pos : Nat) : Option (Option Nat × Nat) :=
  match MsgPack.nil? data pos with
  | some next => some (none, next)
  | none => (MsgPack.uint? data pos).map fun (n, next) => (some n, next)

private def readOptionalBin (data : ByteArray) (pos : Nat) : Option (Option ByteArray × Nat) :=
  match MsgPack.nil? data pos with
  | some next => some (none, next)
  | none => (MsgPack.bin? data pos).map fun (d, next) => (some d, next)

private def readOutputSlices (data : ByteArray) (pos : Nat) :
    Option (Array (Nat × ByteArray) × Nat) := do
  let (count, p) ← MsgPack.array? data pos
  go count p #[]
where
  go : Nat → Nat → Array (Nat × ByteArray) → Option (Array (Nat × ByteArray) × Nat)
    | 0, p, acc => some (acc, p)
    | k + 1, p, acc => do
      let (fields, fp) ← MsgPack.array? data p
      guard (fields ≥ 1)
      let (tag, _) ← MsgPack.uint? data fp
      let next ← MsgPack.skip? data p 8
      go k next (acc.push (tag, data.extract p next))

private structure StartReply where
  pk : ByteArray
  dht : ByteArray
  due : Option Nat
  outputs : Array (Nat × ByteArray)

private def parseStart (data : ByteArray) : Option StartReply := do
  let p ← MsgPack.arrayOf? data 0 4
  let (pk, p) ← MsgPack.bin? data p
  let (dht, p) ← MsgPack.bin? data p
  let (due, p) ← readOptionalUint data p
  let (outputs, p) ← readOutputSlices data p
  guard (p == data.size)
  some { pk, dht, due, outputs }

private def containsBytes (haystack needle : ByteArray) : Bool :=
  if needle.size > haystack.size then false
  else
    let limit := haystack.size - needle.size
    (List.range (limit + 1)).any fun i => haystack.extract i (i + needle.size) == needle

private structure StepReply (α : Type) where
  val : α
  due : Option Nat
  outputs : Array (Nat × ByteArray)

private def parseStep (readVal : ByteArray → Nat → Option (α × Nat)) (data : ByteArray) :
    Option (StepReply α) := do
  let p ← MsgPack.arrayOf? data 0 3
  let (val, p) ← readVal data p
  let (due, p) ← readOptionalUint data p
  let (outputs, p) ← readOutputSlices data p
  guard (p == data.size)
  some { val, due, outputs }

private def readNil (data : ByteArray) (pos : Nat) : Option (Unit × Nat) :=
  (MsgPack.nil? data pos).map ((), ·)

private def readResult (readVal : ByteArray → Nat → Option (α × Nat))
    (data : ByteArray) (pos : Nat) : Option (Except Nat α × Nat) := do
  let p ← MsgPack.arrayOf? data pos 2
  let (ok, p) ← MsgPack.bool? data p
  if ok then
    let (val, p) ← readVal data p
    some (.ok val, p)
  else
    let (code, p) ← MsgPack.uint? data p
    some (.error code, p)

private def readUnitResult (data : ByteArray) (pos : Nat) : Option (Except Nat Unit × Nat) :=
  readResult readNil data pos

private def readBinResult (data : ByteArray) (pos : Nat) : Option (Except Nat ByteArray × Nat) :=
  readResult MsgPack.bin? data pos

private def readUintResult (data : ByteArray) (pos : Nat) : Option (Except Nat Nat × Nat) :=
  readResult MsgPack.uint? data pos

private def unitRes (raw : ByteArray) : Option (Except Nat Unit) :=
  (parseStep readUnitResult raw).map (·.val)

private def binRes (raw : ByteArray) : Option (Except Nat ByteArray) :=
  (parseStep readBinResult raw).map (·.val)

private def uintRes (raw : ByteArray) : Option (Except Nat Nat) :=
  (parseStep readUintResult raw).map (·.val)

private def exportSecret (st : State) (s : ByteArray) : State × Option ByteArray :=
  let (st, raw) := Engine.step st nowUs unixS s (mkRequest 94)
  (st, (parseStep readOptionalBin raw).bind (·.val))

private def firstDatagram (raw : ByteArray) : Option ByteArray := do
  let reply ← parseStep readNil raw
  let (_, slice) ← reply.outputs.find? fun (tag, _) => tag == 0
  let p ← MsgPack.arrayOf? slice 0 4
  let (_, p) ← MsgPack.uint? slice p
  let (_, p) ← MsgPack.bin? slice p
  let (_, p) ← MsgPack.uint? slice p
  let (pkt, p) ← MsgPack.bin? slice p
  guard (p == slice.size)
  some pkt

private def readBinArray (data : ByteArray) (pos : Nat) : Option (Array ByteArray × Nat) := do
  let (count, p) ← MsgPack.array? data pos
  go count p #[]
where
  go : Nat → Nat → Array ByteArray → Option (Array ByteArray × Nat)
    | 0, p, acc => some (acc, p)
    | k + 1, p, acc => do
      let (item, next) ← MsgPack.bin? data p
      go k next (acc.push item)

private def readGroupSummary (data : ByteArray) (pos : Nat) :
    Option ((ByteArray × Bool × ByteArray) × Nat) := do
  let p ← MsgPack.arrayOf? data pos 12
  let (name, p) ← MsgPack.bin? data p
  let (_, p) ← MsgPack.bin? data p
  let (closed, p) ← MsgPack.bool? data p
  let (_, p) ← MsgPack.uint? data p
  let (_, p) ← MsgPack.uint? data p
  let (_, p) ← MsgPack.bool? data p
  let (_, p) ← MsgPack.bin? data p
  let (_, p) ← MsgPack.bin? data p
  let (nick, p) ← MsgPack.bin? data p
  let (_, p) ← MsgPack.uint? data p
  let (_, p) ← MsgPack.uint? data p
  let (_, p) ← MsgPack.bool? data p
  some ((name, closed, nick), p)

private def readSizesCount (data : ByteArray) (pos : Nat) : Option (Nat × Nat) := do
  let (count, p) ← MsgPack.array? data pos
  let p ← go count p
  some (count, p)
where
  go : Nat → Nat → Option Nat
    | 0, p => some p
    | k + 1, p => do
      let p ← MsgPack.arrayOf? data p 4
      let (_, p) ← MsgPack.bin? data p
      let (_, p) ← MsgPack.uint? data p
      let (_, p) ← readOptionalUint data p
      let (_, p) ← readOptionalUint data p
      go k p

private def readLayerIds (data : ByteArray) (pos : Nat) : Option (Array Nat × Nat) := do
  let (count, p) ← MsgPack.array? data pos
  go count p #[]
where
  go : Nat → Nat → Array Nat → Option (Array Nat × Nat)
    | 0, p, acc => some (acc, p)
    | k + 1, p, acc => do
      let p ← MsgPack.arrayOf? data p 2
      let (layer, p) ← MsgPack.uint? data p
      let p ← MsgPack.skip? data p 4
      go k p (acc.push layer)

private def readMetricsSummary (data : ByteArray) (pos : Nat) :
    Option ((Nat × Array Nat) × Nat) := do
  let p ← MsgPack.arrayOf? data pos 6
  let (callsCount, _) ← MsgPack.array? data p
  let p ← MsgPack.skip? data p 4
  let p ← MsgPack.skip? data p 4
  let p ← MsgPack.skip? data p 4
  let p ← MsgPack.skip? data p 4
  let p ← MsgPack.skip? data p 4
  let (layers, p) ← readLayerIds data p
  some ((callsCount, layers), p)

private def tagsOf (outs : Array (Nat × ByteArray)) : List Nat :=
  (outs.map (·.1)).toList

private def encodingChecks : List Check :=
  let hugeArr : ByteArray := .mk #[0xdd, 0xff, 0xff, 0xff, 0xff, 0x33]
  let seekEv : Api.Event ByteArray := .messaging (.fileControl (key 5) ⟨true, 3⟩ (.seek 42))
  let pauseEv : Api.Event ByteArray := .messaging (.fileControl (key 5) ⟨true, 3⟩ .pause)
  let mixedOut : Node.StepOut ByteArray := { events := #[seekEv, pauseEv, seekEv] }
  let batch1 : Node.StepOut ByteArray :=
    { io := #[.close ⟨false, 1⟩]
      events := #[.messaging (.selfConnection none)]
      logs := #[⟨.info, none, "a"⟩] }
  let batch2 : Node.StepOut ByteArray :=
    { io := #[.close ⟨true, 2⟩]
      events := #[.messaging (.selfConnection (some .tcp))]
      logs := #[⟨.debug, some .io, "b"⟩] }
  let batchTags := (readOutputSlices (encodeOutputs .empty [batch1, batch2]) 0).map
    fun (outs, _) => tagsOf outs
  let exited : Group.ExitedPeer ByteArray :=
    { key := memKey 8, exit := .kicked, nick := "bob".toUTF8, message := "bye".toUTF8 }
  let exit31Hex := "961fc420" ++ keyHex 7 ++ "c420" ++ keyHex 8 ++ "04c403626f62c403627965"
  let priv41Hex := "9329c420" ++ keyHex 7 ++ "c2"
  let rem45Hex := "922dc420" ++ keyHex 7
  let sampleSizes : List Size :=
    [{ name := "q", count := 2, limit := some (maxU64 + 5), bytes := none }]
  let sampleMetrics : Metrics :=
    ((({} : Metrics).recordCall .client .api).recordEvent .session .messaging 2)
      |>.recordWakeup .overlay
      |>.recordDatagramIn 0x18 50
  let sampleCounts : PacketCounts := PacketCounts.record {} 0x02 10
  [ equal "version" (Engine.version ()) 1
  , equal "nil" (toHex (MsgPack.nil .empty)) "c0"
  , equal "booleans" (toHex (MsgPack.bool (MsgPack.bool .empty true) false)) "c3c2"
  , equal "small number" (toHex (MsgPack.uint .empty 127)) "7f"
  , equal "8 bit number" (toHex (MsgPack.uint .empty 200)) "ccc8"
  , equal "16 bit number" (toHex (MsgPack.uint .empty 33445)) "cd82a5"
  , equal "32 bit number" (toHex (MsgPack.uint .empty 70000)) "ce00011170"
  , equal "64 bit number" (toHex (MsgPack.uint .empty 1700000000000)) "cf0000018bcfe56800"
  , equal "short bytes" (toHex (MsgPack.bin .empty (.mk #[1, 2]))) "c4020102"
  , equal "long bytes" (toHex ((MsgPack.bin .empty big).extract 0 4)) "c5012c01"
  , equal "short array" (toHex (MsgPack.array .empty 3)) "93"
  , equal "long array" (toHex (MsgPack.array .empty 16)) "dc0010"
  , equal "skip huge array32" (MsgPack.skip? hugeArr 0 8) none
  , equal "u8 max" ((MsgPack.u8? (MsgPack.uint .empty 255) 0).map (·.1)) (some 255)
  , equal "u8 overflow" (MsgPack.u8? (MsgPack.uint .empty 256) 0) none
  , equal "u16 max" ((MsgPack.u16? (MsgPack.uint .empty 65535) 0).map (·.1)) (some 65535)
  , equal "u16 overflow" (MsgPack.u16? (MsgPack.uint .empty 65536) 0) none
  , equal "u32 max" ((MsgPack.u32? (MsgPack.uint .empty 0xffffffff) 0).map (·.1)) (some 0xffffffff)
  , equal "u32 overflow" (MsgPack.u32? (MsgPack.uint .empty 0x100000000) 0) none
  , equal "u64 max" ((MsgPack.u64? (MsgPack.uint .empty maxU64) 0).map (·.1))
      (some 0xffffffffffffffff)
  , equal "u64 negative" (MsgPack.u64? (.mk #[0xff]) 0) none
  , equal "address v4" (Engine.address? (.mk #[1, 2, 3, 4]) 33445) (some addr4)
  , holds "address v6" (Engine.address? (.mk (Array.replicate 16 0)) 443).isSome
  , equal "address invalid" (Engine.address? (.mk #[1, 2, 3]) 443) none
  , equal "datagram" (ioHex (.send addr4 (.mk #[7, 8]))) "9400c40401020304cd82a5c4020708"
  , equal "connect" (ioHex (.connect ⟨false, 9⟩ addr4)) "941009c40401020304cd82a5"
  , equal "write" (ioHex (.write ⟨true, 9⟩ (.mk #[0xaa]))) "9411c309c401aa"
  , equal "close" (ioHex (.close ⟨false, 9⟩)) "9312c209"
  , equal "broadcast" (ioHex (.broadcast 33445 (.mk #[0xbb]))) "9313cd82a5c401bb"
  , equal "self connection none" (eventHex (.messaging (.selfConnection none))) (some "920100")
  , equal "self connection tcp" (eventHex (.messaging (.selfConnection (some .tcp)))) (some "920101")
  , equal "self connection udp" (eventHex (.messaging (.selfConnection (some .udp)))) (some "920102")
  , equal "contact online udp" (eventHex (.messaging (.contactConnection (key 5) (some .udp))))
      (some ("9302c420" ++ keyHex 5 ++ "02"))
  , equal "contact online tcp" (eventHex (.messaging (.contactConnection (key 5) (some .tcp))))
      (some ("9302c420" ++ keyHex 5 ++ "01"))
  , equal "contact offline" (eventHex (.messaging (.contactConnection (key 5) none)))
      (some ("9302c420" ++ keyHex 5 ++ "00"))
  , equal "message" (eventHex (.messaging (.contactMessage (key 5) true "hi".toUTF8)))
      (some ("9404c420" ++ keyHex 5 ++ "c3c4026869"))
  , equal "receipt" (eventHex (.messaging (.readReceipt (key 5) 300)))
      (some ("9305c420" ++ keyHex 5 ++ "cd012c"))
  , equal "file offer unknown size"
      (eventHex (.messaging (.fileOffer (key 5) ⟨true, 7⟩ 0 none (bytes32 6) "a".toUTF8)))
      (some ("970ac420" ++ keyHex 5 ++ "0700" ++ maxU64Hex ++ "c420" ++ keyHex 6 ++ "c40161"))
  , equal "chunk request" (eventHex (.messaging (.fileChunkRequest (key 5) ⟨false, 2⟩ 5000 1371)))
      (some ("950cc420" ++ keyHex 5 ++ "02cd1388cd055b"))
  , equal "chunk request u64 id"
      (eventHex (.messaging (.fileChunkRequest (key 5) ⟨false, 0x100000000⟩ 0 1)))
      (some ("950cc420" ++ keyHex 5 ++ "cf00000001000000000001"))
  , equal "file control" (eventHex pauseEv) (some ("950dc420" ++ keyHex 5 ++ "c30301"))
  , equal "file control seek suppressed" (eventHex seekEv) none
  , equal "encodeOutputs excludes seek" (toHex (encodeOutputs .empty [mixedOut]))
      ("91" ++ "950dc420" ++ keyHex 5 ++ "c30301")
  , equal "log with layer" (toHex (encodeLog .empty ⟨.warn, some .session, "ok"⟩)) "942e0205c4026f6b"
  , equal "log without layer" (toHex (encodeLog .empty ⟨.error, none, ""⟩)) "942e03c0c400"
  , equal "group moderation"
      (eventHex (.group (.moderation (grpKey 7) (memKey 8) (memKey 9) .moderator)))
      (some ("9527c420" ++ keyHex 7 ++ "c420" ++ keyHex 8 ++ "c420" ++ keyHex 9 ++ "03"))
  , equal "contact window" (eventHex (.messaging (.contactWindow (key 5))))
      (some ("922fc420" ++ keyHex 5))
  , equal "group roles changed" (eventHex (.group (.rolesChanged (grpKey 7))))
      (some ("9230c420" ++ keyHex 7))
  , equal "putOk nil" (toHex (putOk .empty MsgPack.nil)) "92c3c0"
  , equal "putErr code" (toHex (putErr .empty 5)) "92c205"
  , equal "putResult ok"
      (toHex (putResult sendErrorCode (fun n b => putUint b n) .empty (.ok (42 : Nat)))) "92c32a"
  , equal "putResult err"
      (toHex (putResult sendErrorCode (fun n b => putUint b n) .empty (.error .noRoute))) "92c206"
  , equal "putUnitResult ok"
      (toHex (putUnitResult chunkErrorCode .empty (.ok (99 : Nat)))) "92c3c0"
  , equal "putUnitResult err unknownFile"
      (toHex (putUnitResult chunkErrorCode .empty
        (.error .unknownFile : Except Messaging.ChunkError Unit))) "92c202"
  , equal "profileErrorCode"
      (([.tooLong] : List Messaging.ProfileError).map profileErrorCode) [0]
  , equal "addErrorCode"
      (([.tooLong, .noMessage, .ownKey, .alreadySent, .newNospam, .badKey] :
        List Messaging.AddError).map addErrorCode)
      (List.range 6)
  , equal "sendErrorCode"
      (([.unknownContact, .offline, .empty, .tooLong, .badType, .full, .noRoute] :
        List Messaging.SendError).map sendErrorCode)
      (List.range 7)
  , equal "fileSendErrorCode"
      (([.unknownContact, .offline, .nameTooLong, .tooMany, .full] :
        List Messaging.FileSendError).map fileSendErrorCode)
      (List.range 5)
  , equal "fileControlErrorCode"
      (([.unknownContact, .offline, .unknownFile, .invalidState, .badPosition, .full] :
        List Messaging.FileControlError).map fileControlErrorCode)
      (List.range 6)
  , equal "chunkErrorCode"
      (([.unknownContact, .offline, .unknownFile, .notTransferring, .badPosition,
         .badLength, .later] : List Messaging.ChunkError).map chunkErrorCode)
      (List.range 7)
  , equal "conferenceErrorCode"
      (([.unknown, .notConnected, .contactNotOnline, .badCookie, .alreadyJoined,
         .full, .empty, .tooLong, .noOnlineSessions, .sendFailed, .wrongType] :
        List Conference.ConferenceError).map conferenceErrorCode)
      (List.range 11)
  , equal "groupErrorCode"
      (([.unknownGroup, .unknownMember, .disconnected, .notConnected, .empty,
         .tooLong, .badNick, .badPassword, .badInvite, .alreadyJoined,
         .permissions, .muted, .noChange, .invalidArg, .full, .contactNotOnline,
         .sendFailed, .keyError] : List Group.GroupError).map groupErrorCode)
      (List.range 18)
  , equal "batch output order" batchTags (some [18, 1, 46, 18, 1, 46])
  , equal "result with no outputs" (toHex (encodeResult MsgPack.nil none [])) "93c0c090"
  , equal "result due zero kept" (toHex (encodeResult MsgPack.nil (some ⟨0⟩) [])) "93c00090"
  , equal "result due saturated"
      (toHex (encodeResult MsgPack.nil (some ⟨maxU64 + 1⟩) []))
      ("93c0" ++ maxU64Hex ++ "90")
  , equal "exitedEvents tag 31"
      (toHex (encodeOutputs .empty [{ events := Api.groupExitedEvents (grpKey 7) #[exited] }]))
      ("91" ++ exit31Hex)
  , equal "leaveEvents removed"
      (toHex (encodeOutputs .empty
        [{ events := Api.groupLeaveEvents (grpKey 7) { removed := true, exited := #[exited] } }]))
      ("92" ++ exit31Hex ++ rem45Hex)
  , equal "leaveEvents pending"
      (toHex (encodeOutputs .empty
        [{ events := Api.groupLeaveEvents (grpKey 7) { removed := false, exited := #[exited] } }]))
      ("91" ++ exit31Hex)
  , equal "privacyEvents changed"
      (toHex (encodeOutputs .empty [{ events := Api.groupPrivacyEvents (grpKey 7) .open_ true }]))
      ("91" ++ priv41Hex)
  , equal "privacyEvents unchanged" (Api.groupPrivacyEvents (grpKey 7) .open_ false).size 0
  , equal "encodeSizes saturates" (toHex (encodeSizes .empty sampleSizes))
      ("9194c4017102" ++ maxU64Hex ++ "c0")
  , equal "encodeMeasures"
      (toHex (encodeMetrics .empty sampleMetrics [(.overlay, sampleCounts)]))
      "9691930a0901919305060291920101919318013290919201919302010a" ]

private def optionValidationChecks : List Check :=
  let base := mkOpts
  let prefix11 := base.extract 0 (base.size - 1)
  let badRoomBool := prefix11.push 0xc3
  let badRoomNeg := prefix11.push 0xff
  [ equal "options version 0" (Engine.start (mkOpts (ver := 0)) nowUs unixS (seed 1)).isSome false
  , equal "options version 2" (Engine.start (mkOpts (ver := 2)) nowUs unixS (seed 1)).isSome false
  , equal "options handshake classic"
      ((parseOptions (mkOpts (handshake := 0))).map (·.node.handshakeMode)) (some .classic)
  , equal "options handshake preferNoise"
      ((parseOptions (mkOpts (handshake := 1))).map (·.node.handshakeMode)) (some .preferNoise)
  , equal "options handshake noiseOnly"
      ((parseOptions (mkOpts (handshake := 2))).map (·.node.handshakeMode)) (some .noiseOnly)
  , equal "options handshake 3 parse"
      ((parseOptions (mkOpts (handshake := 3))).map (·.node.handshakeMode)) none
  , holds "start handshake 1" (Engine.start (mkOpts (handshake := 1)) nowUs unixS (seed 1)).isSome
  , holds "start handshake 2" (Engine.start (mkOpts (handshake := 2)) nowUs unixS (seed 1)).isSome
  , equal "options handshake 3"
      (Engine.start (mkOpts (handshake := 3)) nowUs unixS (seed 1)).isSome false
  , equal "options handshake 9"
      (Engine.start (mkOpts (handshake := 9)) nowUs unixS (seed 1)).isSome false
  , equal "options handshake 256"
      (Engine.start (mkOpts (handshake := 256)) nowUs unixS (seed 1)).isSome false
  , equal "options save and secret"
      (Engine.start (mkOpts (save := some (.mk #[1])) (secretKey := some (seed 1)))
        nowUs unixS (seed 1)).isSome false
  , equal "options corrupt save"
      (Engine.start (mkOpts (save := some (.mk #[1, 2, 3, 4]))) nowUs unixS (seed 1)).isSome false
  , equal "options short array" (Engine.start (.mk #[0x91, 1]) nowUs unixS (seed 1)).isSome false
  , equal "options trailing byte" (Engine.start (base.push 0xc0) nowUs unixS (seed 1)).isSome false
  , equal "options clientWindow bool" (Engine.start badRoomBool nowUs unixS (seed 1)).isSome false
  , equal "options clientWindow negative" (Engine.start badRoomNeg nowUs unixS (seed 1)).isSome false
  , equal "bad secret key"
      (Engine.start (mkOpts (secretKey := some (.mk #[1, 2, 3]))) nowUs unixS (seed 1)).isSome false
  , equal "bad seed short" (Engine.start base nowUs unixS (.mk #[1])).isSome false
  , equal "bad seed long"
      (Engine.start base nowUs unixS (.mk (Array.replicate 33 1))).isSome false ]

private def stepValidationChecks (st : State) : List Check :=
  let rejects (req : ByteArray) : Bool := (Engine.step st nowUs unixS (seed 7) req).2.isEmpty
  let k32 := seed 5
  let shortKey : ByteArray := .mk (Array.replicate 31 1)
  let ip4 : ByteArray := .mk #[127, 0, 0, 1]
  let signedD0 := (Engine.step st nowUs unixS (seed 7) (.mk #[0x91, 0xd0, 63])).2
  let signedD1 := (Engine.step st nowUs unixS (seed 7) (.mk #[0x91, 0xd1, 0x00, 63])).2
  let shortJoin := (Engine.step st nowUs unixS (seed 7)
    (mkRequest 31 [aBin shortKey, aStr "n", aStr ""])).2
  let badInvite := (Engine.step st nowUs unixS (seed 7)
    (mkRequest 32 [aBin k32, aBin (.mk #[1, 2, 3]), aStr "n", aStr ""])).2
  [ holds "step empty" (rejects .empty)
  , holds "step empty array" (rejects (.mk #[0x90]))
  , holds "step unknown op 9" (rejects (mkRequest 9))
  , holds "step unknown op 127" (rejects (mkRequest 127))
  , holds "step missing arg" (rejects (mkRequest 64))
  , holds "step extra arg" (rejects (mkRequest 51 [aBool true]))
  , holds "step trailing byte" (rejects ((mkRequest 51).push 0xc0))
  , holds "step op 94 extra arg" (rejects (mkRequest 94 [aBool true]))
  , holds "step op 94 trailing byte" (rejects ((mkRequest 94).push 0xc0))
  , holds "step huge array32" (rejects (.mk #[0xdd, 0xff, 0xff, 0xff, 0xff, 0x33]))
  , holds "step negative op" (rejects (.mk #[0x91, 0xd0, 0xff]))
  , holds "step op 41 status 3" (rejects (mkRequest 41 [aBin k32, aUint 3]))
  , holds "step op 41 status 256" (rejects (mkRequest 41 [aBin k32, aUint 256]))
  , holds "step op 44 role 4" (rejects (mkRequest 44 [aBin k32, aBin k32, aUint 4]))
  , holds "step op 44 role 256" (rejects (mkRequest 44 [aBin k32, aBin k32, aUint 256]))
  , holds "step op 46 limit 65536" (rejects (mkRequest 46 [aBin k32, aUint 65536]))
  , holds "step op 49 voice 3" (rejects (mkRequest 49 [aBin k32, aUint 3]))
  , holds "step op 49 voice 256" (rejects (mkRequest 49 [aBin k32, aUint 256]))
  , holds "step op 66 status 256" (rejects (mkRequest 66 [aUint 256]))
  , holds "step op 86 ctl 4"
      (rejects (mkRequest 86 [aBin k32, aBool false, aUint 0, aUint 4, aUint 0]))
  , holds "step op 86 ctl 256"
      (rejects (mkRequest 86 [aBin k32, aBool false, aUint 0, aUint 256, aUint 0]))
  , holds "step datagram bad ip" (rejects (mkRequest 1 [aBin (.mk #[1, 2, 3]), aUint 80, aBin .empty]))
  , holds "step datagram bad port" (rejects (mkRequest 1 [aBin ip4, aUint 65536, aBin .empty]))
  , holds "step bootstrap bad ip"
      (rejects (mkRequest 2 [aBin (.mk #[1, 2, 3, 4, 5]), aUint 33445, aBin k32]))
  , holds "step bootstrap bad port" (rejects (mkRequest 2 [aBin ip4, aUint 65536, aBin k32]))
  , holds "step bootstrap bad key"
      (rejects (mkRequest 2 [aBin ip4, aUint 33445, aBin shortKey]))
  , holds "step op 31 missing arg" (rejects (mkRequest 31 [aBin shortKey, aStr "n"]))
  , holds "step op 33 bad grp" (rejects (mkRequest 33 [aBin shortKey, aBin k32]))
  , holds "step op 55 bad grp" (rejects (mkRequest 55 [aBin shortKey, aStr "n", aStr ""]))
  , holds "step op 5 streamData at 65536 accepted"
      (!rejects (mkRequest 5 [aBool true, aUint 0, aBin (.mk (Array.replicate 65536 0))]))
  , holds "step op 5 streamData above 65536 rejected"
      (rejects (mkRequest 5 [aBool true, aUint 0, aBin (.mk (Array.replicate 65537 0))]))
  , equal "step signed int8 accepted" ((parseStep MsgPack.uint? signedD0).map (·.val)) (some 0)
  , equal "step signed int16 accepted" ((parseStep MsgPack.uint? signedD1).map (·.val)) (some 0)
  , equal "step op 31 short grp returns badInvite" (unitRes shortJoin) (some (.error 8))
  , equal "step bad groupAccept invite returns badInvite" (binRes badInvite) (some (.error 8)) ]

private def failStart (msg : String) : IO UInt32 := do
  IO.eprintln s!"FAIL setup: {msg}"
  return 1

private def contactErrorChecks (engine : Engine.State) (selfPk : ByteArray) :
    Engine.State × List Check :=
  let noReqPk := seed 6
  let strangerPk := seed 42
  let (engine, noReqOkRaw) := Engine.step engine nowUs unixS (seed 6) (mkRequest 71 [aBin noReqPk])
  let (engine, noReqOwnRaw) := Engine.step engine nowUs unixS (seed 6)
    (mkRequest 71 [aBin selfPk])
  let (engine, noReqDupRaw) := Engine.step engine nowUs unixS (seed 6) (mkRequest 71 [aBin noReqPk])
  let (engine, msgStrangerRaw) := Engine.step engine nowUs unixS (seed 6)
    (mkRequest 73 [aBin strangerPk, aBool false, aStr "x"])
  let (engine, relStrangerRaw) := Engine.step engine nowUs unixS (seed 6)
    (mkRequest 77 [aBin strangerPk, aBin (.mk #[160, 1])])
  let (engine, relOfflineRaw) := Engine.step engine nowUs unixS (seed 6)
    (mkRequest 77 [aBin noReqPk, aBin (.mk #[160, 1])])
  let (engine, unrelStrangerRaw) := Engine.step engine nowUs unixS (seed 6)
    (mkRequest 78 [aBin strangerPk, aBin (.mk #[200, 1])])
  let (engine, unrelOfflineRaw) := Engine.step engine nowUs unixS (seed 6)
    (mkRequest 78 [aBin noReqPk, aBin (.mk #[200, 1])])
  let (engine, fsStrangerRaw) := Engine.step engine nowUs unixS (seed 6)
    (mkRequest 85 [aBin strangerPk, aUint 0, aUint 4, aBin (seed 8), aStr "f"])
  let (engine, fsOfflineRaw) := Engine.step engine nowUs unixS (seed 6)
    (mkRequest 85 [aBin noReqPk, aUint 0, aUint 4, aBin (seed 8), aStr "f"])
  let (engine, fcStrangerRaw) := Engine.step engine nowUs unixS (seed 6)
    (mkRequest 86 [aBin strangerPk, aBool false, aUint 1, aUint 0, aUint 0])
  let (engine, fcOfflineRaw) := Engine.step engine nowUs unixS (seed 6)
    (mkRequest 86 [aBin noReqPk, aBool false, aUint 1, aUint 0, aUint 0])
  let (engine, chStrangerRaw) := Engine.step engine nowUs unixS (seed 6)
    (mkRequest 87 [aBin strangerPk, aUint 1, aUint 0, aStr "x"])
  let (engine, chOfflineRaw) := Engine.step engine nowUs unixS (seed 6)
    (mkRequest 87 [aBin noReqPk, aUint 1, aUint 0, aStr "x"])
  let checks : List Check :=
    [ equal "contactAddNoRequest ok" (unitRes noReqOkRaw) (some (.ok ()))
    , equal "contactAddNoRequest ownKey" (unitRes noReqOwnRaw) (some (.error 2))
    , equal "contactAddNoRequest alreadySent" (unitRes noReqDupRaw) (some (.error 3))
    , equal "message to stranger" (uintRes msgStrangerRaw) (some (.error 0))
    , equal "reliable to stranger" (unitRes relStrangerRaw) (some (.error 0))
    , equal "reliable to offline contact" (unitRes relOfflineRaw) (some (.error 1))
    , equal "unreliable to stranger" (unitRes unrelStrangerRaw) (some (.error 0))
    , equal "unreliable to offline contact" (unitRes unrelOfflineRaw) (some (.error 1))
    , equal "fileSend to stranger" (uintRes fsStrangerRaw) (some (.error 0))
    , equal "fileSend to offline contact" (uintRes fsOfflineRaw) (some (.error 1))
    , equal "fileControl to stranger" (unitRes fcStrangerRaw) (some (.error 0))
    , equal "fileControl to offline contact" (unitRes fcOfflineRaw) (some (.error 1))
    , equal "fileSendChunk to stranger" (unitRes chStrangerRaw) (some (.error 0))
    , equal "fileSendChunk to offline contact" (unitRes chOfflineRaw) (some (.error 1)) ]
  (engine, checks)

private def windowAndSeedChecks (otherDht : ByteArray) : Except String (List Check) := do
  -- Bounded vs auto-refill clientWindow.
  let some (bounded, _) := Engine.start (mkOpts (clientWindow := some 5)) nowUs unixS (seed 30)
    | throw "start bounded"
  let (boundedAfter, _) := Engine.step bounded nowUs unixS (seed 31) (mkRequest 8 [aUint 3])
  let (refilled, _) := Engine.step { bounded with autoRefill := true } nowUs unixS (seed 32)
    (mkRequest 0)
  let some (unbounded, _) := Engine.start mkOpts nowUs unixS (seed 33)
    | throw "start unbounded"
  let (unboundedAfter, _) := Engine.step unbounded nowUs unixS (seed 34) (mkRequest 8 [aUint 4])
  let (unboundedMax, _) := Engine.step unbounded nowUs unixS (seed 35) (mkRequest 8 [aUint maxU64])
  let (refillBounded, _) := Engine.step { bounded with autoRefill := true } nowUs unixS (seed 36)
    (mkRequest 8 [aUint maxU64])
  -- Repeating the same seed across two bootstrap steps emits distinct datagrams.
  let bootReq := mkRequest 2 [aBin (.mk #[1, 2, 3, 4]), aUint 33445, aBin otherDht]
  let (booted1, boot1Raw) := Engine.step unboundedAfter nowUs unixS (seed 77) bootReq
  let (_, boot2Raw) := Engine.step booted1 nowUs unixS (seed 77) bootReq
  let bootPkt1 := firstDatagram boot1Raw
  let bootPkt2 := firstDatagram boot2Raw
  pure
    [ equal "bounded autoRefill" bounded.autoRefill false
    , equal "bounded initial window" bounded.node.clientWindow 5
    , equal "bounded clientTook" boundedAfter.node.clientWindow 8
    , equal "autoRefill restores the window" refilled.node.clientWindow (defaultClientWindow : Int)
    , equal "unbounded autoRefill" unbounded.autoRefill true
    , equal "unbounded initial window" unbounded.node.clientWindow (defaultClientWindow : Int)
    , equal "unbounded clientTook bounded" unboundedAfter.node.clientWindow (defaultClientWindow : Int)
    , equal "unbounded clientTook maxU64 bounded" unboundedMax.node.clientWindow (defaultClientWindow : Int)
    , equal "autoRefill clientTook from low window bounded"
        refillBounded.node.clientWindow (defaultClientWindow : Int)
    , holds "repeated seed bootstrap sends first" bootPkt1.isSome
    , holds "repeated seed bootstrap sends second" bootPkt2.isSome
    , holds "repeated seed bootstrap distinct" (bootPkt1 != bootPkt2) ]

private def groupAndStopChecks (engine : Engine.State) (grpId : ByteArray) : List Check :=
  -- Live Group.Op errors, rejoin, and return-value events (tags 41 and 45).
  let (engine, grpMsgOkRaw) := Engine.step engine nowUs unixS (seed 39)
    (mkRequest 36 [aBin grpId, aBool false, aStr "hello"])
  let (engine, grpMsgEmptyRaw) := Engine.step engine nowUs unixS (seed 39)
    (mkRequest 36 [aBin grpId, aBool false, aStr ""])
  let (engine, grpMsgLongRaw) := Engine.step engine nowUs unixS (seed 39)
    (mkRequest 36 [aBin grpId, aBool false, aBin (.mk (Array.replicate (Group.maxMessage + 1) 65))])
  let (engine, joinEmptyNickRaw) := Engine.step engine nowUs unixS (seed 39)
    (mkRequest 31 [aBin (seed 98), aStr "", aStr ""])
  let (engine, joinLongNickRaw) := Engine.step engine nowUs unixS (seed 39)
    (mkRequest 31 [aBin (seed 98), aBin (.mk (Array.replicate (Group.maxNick + 1) 65)), aStr ""])
  let (engine, joinLongPassRaw) := Engine.step engine nowUs unixS (seed 39)
    (mkRequest 31 [aBin (seed 98), aStr "alice",
      aBin (.mk (Array.replicate (Group.maxPassword + 1) 65))])
  let (engine, joinDupRaw) := Engine.step engine nowUs unixS (seed 39)
    (mkRequest 31 [aBin grpId, aStr "alice", aStr ""])
  let (engine, open1Raw) := Engine.step engine nowUs unixS (seed 40)
    (mkRequest 47 [aBin grpId, aBool false])
  let open1 := parseStep readUnitResult open1Raw
  let want41 := "9329c420" ++ toHex grpId ++ "c2"
  let (engine, open2Raw) := Engine.step engine nowUs unixS (seed 41)
    (mkRequest 47 [aBin grpId, aBool false])
  let open2 := parseStep readUnitResult open2Raw
  let (engine, rejoinUnknownRaw) := Engine.step engine nowUs unixS (seed 41)
    (mkRequest 55 [aBin (seed 98), aStr "", aStr ""])
  let (engine, rejoinActiveRaw) := Engine.step engine nowUs unixS (seed 41)
    (mkRequest 55 [aBin grpId, aStr "", aStr ""])
  let (engine, discRaw) := Engine.step engine nowUs unixS (seed 42) (mkRequest 35 [aBin grpId])
  let (engine, rejoinDiscRaw) := Engine.step engine nowUs unixS (seed 42)
    (mkRequest 55 [aBin grpId, aStr "alice2", aStr ""])
  let (engine, leaveRaw) := Engine.step engine nowUs unixS (seed 43)
    (mkRequest 34 [aBin grpId, aStr "bye"])
  let leave := parseStep readUnitResult leaveRaw
  let (engine, afterLeaveRaw) := Engine.step engine nowUs unixS (seed 44) (mkRequest 51)
  -- Diagnostics (sizes and metrics) and stop.
  let (engine, sizesRaw) := Engine.step engine nowUs unixS (seed 50) (mkRequest 92)
  let (engine, measRaw) := Engine.step engine nowUs unixS (seed 51) (mkRequest 93)
  let meas := (parseStep readMetricsSummary measRaw).map (·.val)
  let stopBad := Engine.stop engine nowUs unixS (.mk #[1, 2])
  let stopRaw := Engine.stop engine nowUs unixS (seed 52)
  let stopOk := match readOutputSlices stopRaw 0 with
    | some (_, endPos) => endPos == stopRaw.size
    | none => false
  [ holds "groupSendMessage ok" ((uintRes grpMsgOkRaw).any Except.isOk)
  , equal "groupSendMessage empty" (uintRes grpMsgEmptyRaw) (some (.error 4))
  , equal "groupSendMessage tooLong" (uintRes grpMsgLongRaw) (some (.error 5))
  , equal "groupJoin empty nick" (unitRes joinEmptyNickRaw) (some (.error 6))
  , equal "groupJoin long nick" (unitRes joinLongNickRaw) (some (.error 6))
  , equal "groupJoin long password" (unitRes joinLongPassRaw) (some (.error 7))
  , equal "groupJoin alreadyJoined" (unitRes joinDupRaw) (some (.error 9))
  , equal "groupSetClosed changed ok" (open1.map (·.val)) (some (.ok ()))
  , holds "groupSetClosed emits tag 41"
      (open1.any fun r => r.outputs.any fun (t, raw) => t == 41 && toHex raw == want41)
  , equal "groupSetClosed unchanged ok" (open2.map (·.val)) (some (.ok ()))
  , holds "groupSetClosed unchanged silent"
      (open2.any fun r => !(tagsOf r.outputs).contains 41)
  , equal "groupRejoin unknownGroup" (unitRes rejoinUnknownRaw) (some (.error 0))
  , equal "groupRejoin active ok" (unitRes rejoinActiveRaw) (some (.ok ()))
  , equal "groupDisconnect ok" (unitRes discRaw) (some (.ok ()))
  , equal "groupRejoin disconnected ok" (unitRes rejoinDiscRaw) (some (.ok ()))
  , equal "groupLeave ok" (leave.map (·.val)) (some (.ok ()))
  , holds "groupLeave emits tag 45" (leave.any fun r => (tagsOf r.outputs).contains 45)
  , equal "group removed from list" ((parseStep readBinArray afterLeaveRaw).map (·.val))
      (some #[])
  , holds "sizes non-empty" (((parseStep readSizesCount sizesRaw).map (·.val)).any (· > 0))
  , holds "metrics calls non-empty" (meas.any fun (calls, _) => calls > 0)
  , holds "metrics layerCounts"
      (meas.any fun (_, ls) => [1, 3, 4, 5].all ls.contains)
  , equal "stop bad seed" stopBad.size 0
  , holds "stop returns array" stopOk ]

def main : IO UInt32 := do
  let some (engine, engRaw) := Engine.start mkOpts nowUs unixS (seed 1)
    | failStart "start engine"
  let some engStart := parseStart engRaw | failStart "parse engine start"
  let (engine, some engSkBytes) := exportSecret engine (seed 1) | failStart "export engine sk"
  let some (_, sameRaw) := Engine.start mkOpts nowUs unixS (seed 1)
    | failStart "start same"
  let some sameStart := parseStart sameRaw | failStart "parse same start"
  let some (hosted, hostRaw) := Engine.start (mkOpts (host := true)) nowUs unixS (seed 1)
    | failStart "start hosted"
  let some hostStart := parseStart hostRaw | failStart "parse hosted start"
  let (hosted, hostSkBytes) := exportSecret hosted (seed 1)
  let some (other, otherRaw) := Engine.start mkOpts nowUs unixS (seed 2)
    | failStart "start other"
  let some otherStart := parseStart otherRaw | failStart "parse other start"
  let some (restored, restRaw) :=
      Engine.start (mkOpts (secretKey := some engSkBytes)) nowUs unixS (seed 9)
    | failStart "start restored"
  let some restStart := parseStart restRaw | failStart "parse restored start"
  let (_, restSkBytes) := exportSecret restored (seed 9)

  -- Identity, contacts, tick, and profile checks.
  let (engine, idRaw) := Engine.step engine nowUs unixS (seed 3) (mkRequest 60)
  let some id := (parseStep MsgPack.bin? idRaw).map (·.val) | failStart "address"
  let (_, hostIdRaw) := Engine.step hosted nowUs unixS (seed 3) (mkRequest 60)
  let hostId := (parseStep MsgPack.bin? hostIdRaw).map (·.val)
  let (_, otherIdRaw) := Engine.step other nowUs unixS (seed 3) (mkRequest 60)
  let some otherId := (parseStep MsgPack.bin? otherIdRaw).map (·.val) | failStart "other address"
  let otherPk := otherId.extract 0 32

  let (engine, addedRaw) := Engine.step engine nowUs unixS (seed 3)
    (mkRequest 70 [aBin otherId, aStr "hi"])
  let (engine, againRaw) := Engine.step engine nowUs unixS (seed 3)
    (mkRequest 70 [aBin otherId, aStr "hi"])
  let (engine, ownRaw) := Engine.step engine nowUs unixS (seed 3)
    (mkRequest 70 [aBin id, aStr "hi"])
  let (engine, badIdRaw) := Engine.step engine nowUs unixS (seed 3)
    (mkRequest 70 [aBin (flipFirst otherId), aStr "hi"])
  let (engine, noMsgRaw) := Engine.step engine nowUs unixS (seed 3)
    (mkRequest 70 [aBin otherId, aStr ""])
  let (engine, badKeyRaw) := Engine.step engine nowUs unixS (seed 3)
    (mkRequest 71 [aBin (.mk #[1, 2, 3])])
  let highBitBytes : ByteArray := .mk (Array.replicate 31 1 ++ #[128])
  let some highBitPk := PublicKey.ofBytes? (role := .identity) highBitBytes
    | failStart "high-bit pk"
  let highBitAddr := (Messaging.Address.mk highBitPk default).toBytes
  let (engine, highBitAddRaw) := Engine.step engine nowUs unixS (seed 3)
    (mkRequest 70 [aBin highBitAddr, aStr "hi"])
  let (engine, highBitNoReqRaw) := Engine.step engine nowUs unixS (seed 3)
    (mkRequest 71 [aBin highBitBytes])
  let (engine, weakSeed) := Engine.step engine nowUs unixS (.mk #[1, 2]) (mkRequest 0)
  let (engine, offlineRaw) := Engine.step engine nowUs unixS (seed 4)
    (mkRequest 73 [aBin otherPk, aBool false, aStr "x"])
  let (engine, firstRaw) := Engine.step engine nowUs unixS (seed 5) (mkRequest 0)
  let first := parseStep readNil firstRaw
  let (engine, connRaw) := Engine.step engine nowUs unixS (seed 5) (mkRequest 63)
  let (engine, fconnRaw) := Engine.step engine nowUs unixS (seed 5) (mkRequest 76 [aBin otherPk])
  let (engine, ns0Raw) := Engine.step engine nowUs unixS (seed 5) (mkRequest 61)
  let newNs : ByteArray := .mk #[9, 9, 9, 9]
  let (engine, nsSetRaw) := Engine.step engine nowUs unixS (seed 5) (mkRequest 62 [aBin newNs])
  let (engine, ns1Raw) := Engine.step engine nowUs unixS (seed 5) (mkRequest 61)
  let (engine, nsBadRaw) := Engine.step engine nowUs unixS (seed 5) (mkRequest 62 [aBin (.mk #[1])])
  let (engine, longNameRaw) := Engine.step engine nowUs unixS (seed 5)
    (mkRequest 64 [aBin (.mk (Array.replicate 129 65))])
  let (engine, nameSetRaw) := Engine.step engine nowUs unixS (seed 5) (mkRequest 64 [aStr "lean"])
  let (engine, badNameRaw) := Engine.step engine nowUs unixS (seed 5)
    (mkRequest 64 [aStr "nope", aBool true])
  let (engine, nameAfterBadRaw) := Engine.step engine nowUs unixS (seed 5) (mkRequest 67)
  let (engine, badStRaw) := Engine.step engine nowUs unixS (seed 5) (mkRequest 66 [aUint 7])
  let (engine, longStMsgRaw) := Engine.step engine nowUs unixS (seed 5)
    (mkRequest 65 [aBin (.mk (Array.replicate (Messaging.maxStatusMessageLength + 1) 65))])
  let (engine, stMsgSetRaw) := Engine.step engine nowUs unixS (seed 5) (mkRequest 65 [aStr "testing"])
  let (engine, stSetRaw) := Engine.step engine nowUs unixS (seed 5) (mkRequest 66 [aUint 2])

  -- Additional contactAddNoRequest and stranger/offline send and file errors.
  let (engine, contactErrChecks) := contactErrorChecks engine engStart.pk

  -- Conference and group creation plus single-chat exports.
  let (engine, confRaw) := Engine.step engine nowUs unixS (seed 10) (mkRequest 10 [aBool false])
  let some confId := (parseStep readBinResult confRaw).bind (fun r => r.val.toOption)
    | failStart "conferenceNew"
  let (engine, titleSetRaw) := Engine.step engine nowUs unixS (seed 11)
    (mkRequest 15 [aBin confId, aStr "room"])
  let (engine, confShortRaw) := Engine.step engine nowUs unixS (seed 11)
    (mkRequest 12 [aBin otherPk, aBin (.mk #[0, 1, 0])])
  let wrongTypeCookie : ByteArray := ByteArray.mk #[0, 1, 2] ++ seed 11
  let (engine, confWrongTypeRaw) := Engine.step engine nowUs unixS (seed 11)
    (mkRequest 12 [aBin otherPk, aBin wrongTypeCookie])
  let (engine, confOneRaw) := Engine.step engine nowUs unixS (seed 12) (mkRequest 20 [aBin confId])
  let confOne := (parseStep readOptionalBin confOneRaw).bind (·.val)
  let confDecoded := confOne.bind Save.Conference.decodeOne?
  let unknownConf : ByteArray := (ByteArray.empty.push 0) ++ seed 99
  let (engine, confMissRaw) := Engine.step engine nowUs unixS (seed 12)
    (mkRequest 20 [aBin unknownConf])

  let (engine, grpRaw) := Engine.step engine nowUs unixS (seed 13)
    (mkRequest 30 [aBool true, aStr "club", aStr "alice"])
  let some grpId := (parseStep readBinResult grpRaw).bind (fun r => r.val.toOption)
    | failStart "groupNew"
  let (engine, grpOneRaw) := Engine.step engine nowUs unixS (seed 14) (mkRequest 54 [aBin grpId])
  let grpOne := (parseStep readOptionalBin grpOneRaw).bind (·.val)
  -- Skip the header of the save file and of the section.
  let grpDecoded := grpOne.bind fun one => do
    let (size, _) ← (Codec.u32le (β := ByteArray)).getFrom one 8
    Save.Group.decodeOne? secretCodec (one.extract 16 (16 + size.toNat))
  let (engine, grpMissRaw) := Engine.step engine nowUs unixS (seed 14) (mkRequest 54 [aBin (seed 98)])

  -- Full libsodium save and reload round-trip.
  let (engine, saveRaw) := Engine.step engine nowUs unixS (seed 15) (mkRequest 90)
  let some saved := (parseStep MsgPack.bin? saveRaw).map (·.val) | failStart "save"
  let some (loaded, loadRaw) :=
      Engine.start (mkOpts (save := some saved)) nowUs unixS (seed 20)
    | failStart "reload save"
  let some loadStart := parseStart loadRaw | failStart "parse reload start"
  let (loaded, loadSkBytes) := exportSecret loaded (seed 21)
  let (loaded, lNsRaw) := Engine.step loaded nowUs unixS (seed 21) (mkRequest 61)
  let (loaded, lNameRaw) := Engine.step loaded nowUs unixS (seed 21) (mkRequest 67)
  let (loaded, lMsgRaw) := Engine.step loaded nowUs unixS (seed 21) (mkRequest 68)
  let (loaded, lStRaw) := Engine.step loaded nowUs unixS (seed 21) (mkRequest 69)
  let (loaded, lKnownRaw) := Engine.step loaded nowUs unixS (seed 21) (mkRequest 75 [aBin otherPk])
  let (loaded, lConfsRaw) := Engine.step loaded nowUs unixS (seed 21) (mkRequest 19)
  let (loaded, lTitleRaw) := Engine.step loaded nowUs unixS (seed 21) (mkRequest 18 [aBin confId])
  let (loaded, lGrpsRaw) := Engine.step loaded nowUs unixS (seed 21) (mkRequest 51)
  let (_, lInfoRaw) := Engine.step loaded nowUs unixS (seed 21) (mkRequest 52 [aBin grpId])

  -- Saved relay emits startup connect (16) and write (17) outputs.
  let some otherDht := PublicKey.ofBytes? (role := .node) otherStart.dht
    | failStart "other node ID"
  let some engSk := Bytes.ofByteArray? (n := 32) engSkBytes | failStart "engine sk"
  let relayProfile : Save.Profile :=
    { identitySecret := engSk
      overlay := { relays := BoundedArray.truncate #[⟨addr4, otherDht⟩] }
      messaging := { nospam := default } }
  let relaySave := Save.encode secretCodec relayProfile
  let relayStart := (Engine.start (mkOpts (save := some relaySave)) nowUs unixS (seed 22)).bind
    fun (_, raw) => parseStart raw
  let relayTags := (relayStart.map fun r => tagsOf r.outputs).getD []

  let winChecks ← match windowAndSeedChecks otherStart.dht with
    | .ok cs => pure cs
    | .error msg => return (← failStart msg)
  let groupStopChecks := groupAndStopChecks engine grpId

  let liveChecks : List Check :=
    [ equal "public key size" engStart.pk.size 32
    , equal "secret key size" engSkBytes.size 32
    , equal "node ID size" engStart.dht.size 32
    , equal "start omits generated secret" (containsBytes engRaw engSkBytes) false
    , equal "start omits supplied secret" (containsBytes restRaw engSkBytes) false
    , equal "start omits saved secret" (containsBytes loadRaw engSkBytes) false
    , equal "Tox ID starts with the public key" (id.extract 0 32) engStart.pk
    , equal "nospam in the Tox ID" ((parseStep MsgPack.bin? ns0Raw).map (·.val))
        (some (id.extract 32 36))
    , equal "same seed, same identity" sameStart.pk engStart.pk
    , equal "host flag keeps identity" hostStart.pk engStart.pk
    , equal "host flag keeps secret" hostSkBytes (some engSkBytes)
    , equal "host flag keeps node ID" hostStart.dht engStart.dht
    , equal "host flag keeps Tox ID" hostId (some id)
    , holds "other seed, other identity" (otherStart.pk != engStart.pk)
    , equal "restored identity" restStart.pk engStart.pk
    , equal "restored secret" restSkBytes (some engSkBytes)
    , holds "restored with a new node ID" (restStart.dht != engStart.dht)
    , equal "contact added" (binRes addedRaw) (some (.ok otherPk))
    , equal "contact added twice" (binRes againRaw) (some (.error 3))
    , equal "own Tox ID" (binRes ownRaw) (some (.error 2))
    , equal "bad Tox ID" (binRes badIdRaw) (some (.error 5))
    , equal "empty contact request" (binRes noMsgRaw) (some (.error 1))
    , equal "bad contact key" (unitRes badKeyRaw) (some (.error 5))
    , equal "high-bit contactAdd rejected" (binRes highBitAddRaw) (some (.error 5))
    , equal "high-bit contactAddNoRequest rejected" (unitRes highBitNoReqRaw) (some (.error 5))
    , equal "no step without entropy" weakSeed.size 0
    , equal "message to an offline contact"
        ((parseStep readUintResult offlineRaw).map fun r => (r.val, r.outputs.size))
        (some (.error 1, 0))
    , equal "first tick sends nothing without nodes" (first.map (·.outputs.size)) (some 0)
    , holds "first tick advances due if set"
        (first.any fun r => r.due.all (· > nowUs.toNat))
    , equal "not connected" ((parseStep MsgPack.uint? connRaw).map (·.val)) (some 0)
    , equal "contact not online" ((parseStep MsgPack.uint? fconnRaw).map (·.val)) (some 0)
    , equal "nospam set ok" ((parseStep MsgPack.bool? nsSetRaw).map (·.val)) (some true)
    , equal "nospam updated" ((parseStep MsgPack.bin? ns1Raw).map (·.val)) (some newNs)
    , equal "bad nospam" ((parseStep MsgPack.bool? nsBadRaw).map (·.val)) (some false)
    , equal "name too long" (unitRes longNameRaw) (some (.error 0))
    , equal "name set" (unitRes nameSetRaw) (some (.ok ()))
    , equal "bad setName rejected" badNameRaw.size 0
    , equal "bad setName keeps name" ((parseStep MsgPack.bin? nameAfterBadRaw).map (·.val))
        (some "lean".toUTF8)
    , equal "bad status" ((parseStep MsgPack.bool? badStRaw).map (·.val)) (some false)
    , equal "status message too long" (unitRes longStMsgRaw) (some (.error 0))
    , equal "status message set" (unitRes stMsgSetRaw) (some (.ok ()))
    , equal "status set" ((parseStep MsgPack.bool? stSetRaw).map (·.val)) (some true)
    , equal "conference title set" (unitRes titleSetRaw) (some (.ok ()))
    , equal "conferenceJoin short cookie" (binRes confShortRaw) (some (.error 3))
    , equal "conferenceJoin wrongType cookie" (binRes confWrongTypeRaw) (some (.error 10))
    , equal "conferenceSaveOne id" (confDecoded.map (·.id.toBytes)) (some confId)
    , equal "conferenceSaveOne title" (confDecoded.map (·.title)) (some "room".toUTF8)
    , equal "conferenceSaveOne unknown" ((parseStep readOptionalBin confMissRaw).map (·.val)) (some none)
    , equal "groupSaveOne prefix" (grpOne.map (·.extract 0 8))
        (some (.mk #[0, 0, 0, 0, 0x1f, 0x1b, 0xed, 0x15]))
    , equal "groupSaveOne id" (grpDecoded.map (·.chatKey.signing.bytes.data)) (some grpId)
    , equal "groupSaveOne name" (grpDecoded.map (·.shared.name)) (some "club".toUTF8)
    , equal "groupSaveOne nick" (grpDecoded.map (·.nick)) (some "alice".toUTF8)
    , equal "groupSaveOne privacy" (grpDecoded.map (·.shared.privacy)) (some .closed)
    , equal "groupSaveOne unknown" ((parseStep readOptionalBin grpMissRaw).map (·.val)) (some none)
    , equal "reloaded public key" loadStart.pk engStart.pk
    , equal "reloaded secret key" loadSkBytes (some engSkBytes)
    , equal "reloaded nospam" ((parseStep MsgPack.bin? lNsRaw).map (·.val)) (some newNs)
    , equal "reloaded name" ((parseStep MsgPack.bin? lNameRaw).map (·.val)) (some "lean".toUTF8)
    , equal "reloaded status message" ((parseStep MsgPack.bin? lMsgRaw).map (·.val))
        (some "testing".toUTF8)
    , equal "reloaded status" ((parseStep MsgPack.uint? lStRaw).map (·.val)) (some 2)
    , equal "reloaded contact known" ((parseStep MsgPack.bool? lKnownRaw).map (·.val)) (some true)
    , equal "reloaded conferences" ((parseStep readBinArray lConfsRaw).map (·.val)) (some #[confId])
    , equal "reloaded conference title" ((parseStep readOptionalBin lTitleRaw).map (·.val))
        (some (some "room".toUTF8))
    , equal "reloaded groups" ((parseStep readBinArray lGrpsRaw).map (·.val)) (some #[grpId])
    , equal "reloaded group info" ((parseStep readGroupSummary lInfoRaw).map (·.val))
        (some ("club".toUTF8, true, "alice".toUTF8))
    , holds "saved relay startup connect" (relayTags.contains 16)
    , holds "saved relay startup write" (relayTags.contains 17) ]

  run (encodingChecks ++ optionValidationChecks ++ stepValidationChecks other ++
    liveChecks ++ contactErrChecks ++ winChecks ++ groupStopChecks)
