import Test.Check
import Tox.Messaging.Files

open Tox Tox.Messaging Test

private def id32 : Bytes 32 := ⟨⟨Array.replicate 32 7⟩, by simp [ByteArray.size]⟩
private def id32Recv : Bytes 32 := ⟨⟨Array.replicate 32 9⟩, by simp [ByteArray.size]⟩

private def offerCodec : Codec ByteArray .toEnd FileOffer := FileOffer.codec
private def ctrlCodec : Codec ByteArray .bounded FileControlPacket := FileControlPacket.codec

private def sample : Files × FileId × FileId :=
  match Files.empty.openSending 5000 id32 with
  | some (f1, _, s) =>
    match f1.openReceiving 3 5000 id32Recv with
    | some (f2, r) => (f2, s, r)
    | none => (f1, s, ⟨true, 0⟩)
  | none => (Files.empty, ⟨false, 0⟩, ⟨true, 0⟩)

/-- Apply a sequence of local and remote file controls in order. -/
private def after (f : Files) (steps : List (Bool × FileId × FileControl)) : Option Files :=
  steps.foldlM (init := f) fun f (isLocal, fid, c) =>
    if isLocal then
      match f.control fid c with
      | .ok (f', _) => some f'
      | .error _ => none
    else do
      let slot ← (f.getById? fid).map (·.slot)
      match f.controlled fid.incoming slot c with
      | .applied f' _ => some f'
      | .unknown | .invalid => none

private def state (f : Option Files) (fid : FileId) :
    Option (TransferStatus × Bool × Bool × UInt64) :=
  (f.bind (·.getById? fid)).map fun t => (t.status, t.pausedByUs, t.pausedByContact, t.transferred)

private def localCtrl (fid : FileId) (c : FileControl) : Bool × FileId × FileControl :=
  (true, fid, c)

private def remoteCtrl (fid : FileId) (c : FileControl) : Bool × FileId × FileControl :=
  (false, fid, c)

private def fillAll (f : Files) : Files :=
  (List.range 256).foldl (init := f) fun acc _ =>
    match acc.openSending 1 id32 with
    | some (acc', _, _) => acc'
    | none => acc

def main : IO UInt32 :=
  let (files, s, r) := sample
  let offer : FileOffer := ⟨2, 1, 0x0102030405060708, id32, "a.txt".toUTF8⟩
  let next := (files.removeById s).openSending 100 id32
  let badDirs := (List.range 254).map (fun i => (i + 2).toUInt8)
  let allBadDirsRejected := badDirs.all fun b => (ctrlCodec.decode (.mk #[b, 3, 0])).isNone
  let unsentSample :=
    match files.getById? s with
    | some t =>
      let t1 := { t with status := .transferring, requested := 1372, transferred := 0 }
      let t2 := { t with status := .transferring, requested := 1371, transferred := 0 }
      let t3 := { t with status := .finished 9, requested := 2742, transferred := 10 }
      (t1.unsentChunks, t2.unsentChunks, t3.unsentChunks)
    | none => (0, 0, 0)
  let full := fillAll files
  let seeked := after files [remoteCtrl s (.seek 1000)]
  let deliveredCheck :=
    match files.getById? s with
    | some t =>
      let fFin := files.update { t with status := .finished 0xffffffff, transferred := 5000 }
      let (fKeep, d0) := fFin.takeDelivered 0xffffffff
      let (fDone, d1) := fKeep.takeDelivered 0
      (d0, d1, fDone.size, fDone.indexValid)
    | none => (#[], #[], 99, false)
  run
    [ equal "offer" (toHex (offerCodec.encode offer))
        ("02" ++ "00000001" ++ "0102030405060708" ++ toHex id32.data ++ "612e747874")
    , equal "offer round trip" ((offerCodec.decode (offerCodec.encode offer)).map (toHex ·.name))
        (some "612e747874")
    , equal "name too long" ((offerCodec.decode (offerCodec.encode
        { offer with name := .mk (Array.replicate 256 65) })).isSome) false
    , equal "unknown size encoding"
        ( encodeFileSize none
        , encodeFileSize (some unknownFileSize)
        , decodeFileSize (encodeFileSize (some unknownFileSize))
        , decodeFileSize (encodeFileSize (some (unknownFileSize - 1)))
        , decodeFileSize unknownFileSize
        , decodeFileSize 42 )
        (unknownFileSize, unknownFileSize, none, some (unknownFileSize - 1), none, some 42)
    , equal "accept from the receiver" (toHex (ctrlCodec.encode ⟨true, 3, .accept⟩)) "010300"
    , equal "cancel from the sender" (toHex (ctrlCodec.encode ⟨false, 0, .cancel⟩)) "000002"
    , equal "seek" (toHex (ctrlCodec.encode ⟨true, 3, .seek 258⟩)) "0103030000000000000102"
    , equal "seek decodes" ((ctrlCodec.decode (.mk #[1, 3, 3, 0, 0, 0, 0, 0, 0, 1, 2])).map
        (·.control)) (some (.seek 258))
    , equal "fromReceiver 0 and 1 accepted"
        ((ctrlCodec.decode (.mk #[0, 3, 0])).map (·.fromReceiver),
         (ctrlCodec.decode (.mk #[1, 3, 0])).map (·.fromReceiver))
        (some false, some true)
    , holds "fromReceiver 2..255 rejected" allBadDirsRejected
    , equal "trailing bytes rejected" ((ctrlCodec.decode (.mk #[1, 3, 0, 0])).isSome) false
    , equal "unknown control" ((ctrlCodec.decode (.mk #[1, 3, 9])).isSome) false
    , holds "initial index valid" files.indexValid
    , equal "a new file doesn't take the slot of the last one"
        (next.map fun (f', slot, fid) => (slot, fid.incoming, fid.id > r.id, f'.indexValid))
        (some (1, false, true, true))
    , equal "old FileId stays invalid" (next.bind fun (f', _, _) => f'.getById? s) none
    , equal "duplicate incoming slot rejected" ((files.openReceiving 3 10 id32).isSome) false
    , equal "we accept an offer" (state (after files [localCtrl r .accept]) r)
        (some (.transferring, false, false, 0))
    , equal "we cannot accept our own offer" (state (after files [localCtrl s .accept]) s) none
    , equal "the contact accepts our offer" (state (after files [remoteCtrl s .accept]) s)
        (some (.transferring, false, false, 0))
    , equal "no pause before the transfer runs" (state (after files [localCtrl r .pause]) r) none
    , equal "we pause and continue"
        (state (after files [localCtrl r .accept, localCtrl r .pause, localCtrl r .accept]) r)
        (some (.transferring, false, false, 0))
    , equal "paused by us" (state (after files [localCtrl r .accept, localCtrl r .pause]) r)
        (some (.transferring, true, false, 0))
    , equal "no second pause"
        (state (after files [localCtrl r .accept, localCtrl r .pause, localCtrl r .pause]) r) none
    , equal "we cannot end the contact's pause"
        (state (after files [localCtrl r .accept, remoteCtrl r .pause, localCtrl r .accept]) r) none
    , equal "the contact ends its pause"
        (state (after files [localCtrl r .accept, remoteCtrl r .pause, remoteCtrl r .accept]) r)
        (some (.transferring, false, false, 0))
    , equal "both pause"
        (state (after files [localCtrl r .accept, remoteCtrl r .pause, localCtrl r .pause]) r)
        (some (.transferring, true, true, 0))
    , equal "accept without a pause"
        (state (after files [remoteCtrl s .accept, remoteCtrl s .accept]) s) none
    , equal "seek before accepting" (state (after files [localCtrl r (.seek 1000)]) r)
        (some (.offered, false, false, 1000))
    , equal "no seek after accepting"
        (state (after files [localCtrl r .accept, localCtrl r (.seek 1000)]) r) none
    , equal "no seek past the end" (state (after files [localCtrl r (.seek 5000)]) r) none
    , equal "the contact seeks in our file"
        ((seeked.bind (·.getById? s)).map fun t => (t.status, t.transferred, t.requested))
        (some (.offered, 1000, 1000))
    , equal "the sender cannot seek" (state (after files [remoteCtrl r (.seek 1000)]) r) none
    , equal "cancel removes" ((after files [localCtrl r .cancel]).map (·.size)) (some 1)
    , equal "the contact kills" ((after files [remoteCtrl s .cancel]).map (·.size)) (some 1)
    , equal "unknown local transfer error"
        (match files.control ⟨false, 999⟩ .cancel with | .error e => some e | .ok _ => none)
        (some .unknownFile)
    , equal "invalid local transfer error"
        (match files.control s .accept with | .error e => some e | .ok _ => none)
        (some .invalidState)
    , holds "unknown remote transfer" (files.controlled false 9 .accept matches .unknown)
    , equal "next free slot" files.freeSlot? (some 1)
    , equal "the last free slot is taken again" (full.removeById s).freeSlot? (some 0)
    , equal "all slots taken" (full.freeSlot?, full.size, full.indexValid) (none, 257, true)
    , equal "unsent chunk rounding and finished exclusion" unsentSample (2, 1, 0)
    , equal "packetDelivered mod 2^32"
        ( packetDelivered 5 5
        , packetDelivered 5 6
        , packetDelivered 6 5
        , packetDelivered 0xffffffff 0
        , packetDelivered 0 0xffffffff
        , packetDelivered 0 0x7fffffff
        , packetDelivered 0 0x80000000 )
        (false, true, false, true, false, true, false)
    , equal "fileId? returns hash for active transfers only"
        ( files.fileId? s
        , files.fileId? r
        , files.fileId? ⟨false, 999⟩
        , (files.removeById s).fileId? s
        , next.bind fun (f', _, _) => f'.fileId? s )
        (some id32, some id32Recv, none, none, none)
    , equal "takeDelivered wraps mod 2^32" deliveredCheck (#[], #[(s, 5000)], 1, true) ]
