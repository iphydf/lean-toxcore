import Test.Check
import Test.FakeCrypto
import Tox.OnionRouter.Layer

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Tox.OnionRouter Test
open scoped Test.FakeCrypto

abbrev Sec := Test.FakeCrypto.Secret
abbrev RelayState := OnionRouter.State ByteArray Sec
abbrev RelayBelow := OnionRouter.Below ByteArray

def relayLayer := OnionRouter.layer ByteArray Sec

def addr (n : UInt8) : SocketAddr :=
  ⟨.v4 ((Bytes.ofByteArray? (.mk #[1, 2, 3, n])).getD default), 33445⟩

def lanAddr : SocketAddr :=
  ⟨.v4 ((Bytes.ofByteArray? (.mk #[192, 168, 1, 9])).getD default), 33445⟩

def addr6 : SocketAddr :=
  ⟨.v6 ((Bytes.ofHex? "20010db8000000000000000000000001").getD default), 33445⟩

def start : Time := Time.ofSeconds 10_000
def after (seconds : Nat) : Time := start + Duration.seconds seconds

def clockAt (now : Time) : Clock :=
  { now, unix := UnixTime.ofSeconds 1_700_000_000 }

structure Recorded where
  sent : Array (SocketAddr × ByteArray) := #[]
  closestCalls : Array (Fixed ByteArray 32 × Bool) := #[]

def stubLower (nodeId : PublicKey ByteArray .node) (nodes : BoundedArray maxSentNodes (NodeInfo ByteArray)) :
    {γ : Type} → RelayBelow.Op γ → Recorded → StepCtx ByteArray Sec →
      γ × Recorded × StepCtx ByteArray Sec
  | _, .inl (.sendDatagram to data), seen, ctx =>
    (true, { seen with sent := seen.sent.push (to, data) }, ctx)
  | _, .inl (.closest target toLan), seen, ctx =>
    (nodes, { seen with closestCalls := seen.closestCalls.push (target, toLan) }, ctx)
  | _, .inl .nodeId, seen, ctx => (nodeId, seen, ctx)
  | _, .inl (.addSharedRelay _), seen, ctx => ((), seen, ctx)
  | _, .inl .sharedRelays, seen, ctx => (#[], seen, ctx)
  | _, .inl .selfAddr, seen, ctx => (none, seen, ctx)
  | _, .inl .dhtReach, seen, ctx => ({}, seen, ctx)
  | _, .inl (.closeNodes _), seen, ctx => (#[], seen, ctx)
  | _, .inl .randomNodes, seen, ctx => (#[], seen, ctx)
  | _, .inl .lanAddrs, seen, ctx => (#[], seen, ctx)
  | _, .inl (.askNode _ _), seen, ctx => ((), seen, ctx)
  | _, .inl (.routeDhtRequest _ _), seen, ctx => (0, seen, ctx)
  | _, .inl (.setOnionRelaysWanted _), seen, ctx => (#[], seen, ctx)
  | _, .inl (.sendOnion _ _ _), seen, ctx => (false, seen, ctx)
  | _, .inr (.deliverOnion _ _), seen, ctx => (false, seen, ctx)

/-- Announce server running the `OnionRouter` layer with a stubbed `Overlay`. -/
structure Server where
  pub : PublicKey ByteArray .node
  keys : KeyRing ByteArray Sec
  state : RelayState
  entropy : Entropy ByteArray Sec
  nodes : BoundedArray maxSentNodes (NodeInfo ByteArray) := .empty

def mkServer (nodes : BoundedArray maxSentNodes (NodeInfo ByteArray) := .empty) : Server :=
  let e := FakeCrypto.entropyOfNat 1
  let (secret, e) := e.secretKey (role := .node)
  let (handle, pub, keys) := (KeyRing.empty (β := ByteArray)).insertBox .node secret
  let ctx : StepCtx ByteArray Sec := { clock := clockAt start, entropy := e, keys }
  let (state, _, _, ctx', _) :=
    Handler.run (stubLower pub nodes) (OnionRouter.init {} handle) () {} ctx
  { pub, keys := ctx'.keys, state, entropy := ctx'.entropy, nodes }

def feed (s : Server) (now : Time) (source : SocketAddr) (wire : ByteArray) : Server × Recorded :=
  let kind := wire[0]?.getD 0
  let ctx : StepCtx ByteArray Sec := { clock := clockAt now, entropy := s.entropy, keys := s.keys }
  let (_, state, seen, ctx', _) :=
    Handler.run (stubLower s.pub s.nodes)
      (relayLayer.handleEvent (.inl (.datagram .onionRouter kind source none wire))) s.state {} ctx
  ({ s with state, keys := ctx'.keys, entropy := ctx'.entropy }, seen)

def callOp (s : Server) (now : Time) (op : OnionRouter.Op ByteArray α) : Server × α :=
  let ctx : StepCtx ByteArray Sec := { clock := clockAt now, entropy := s.entropy, keys := s.keys }
  let (res, state, _, ctx', _) :=
    Handler.run (stubLower s.pub s.nodes) (relayLayer.call op) s.state {} ctx
  ({ s with state, keys := ctx'.keys, entropy := ctx'.entropy }, res)

/-- Test user with an identity secret key and a data public key. -/
structure User where
  secret : SecretKey Sec .identity
  dataKey : PublicKey ByteArray .data

def mkUser (n : Nat) : User :=
  let (sk, _) := (FakeCrypto.entropyOfNat (1000 + n)).secretKey (role := .identity)
  let (dk, _) := (FakeCrypto.entropyOfNat (5000 + n)).secretKey (role := .data)
  ⟨sk, dk.publicKey⟩

def returnPath (n : UInt8) : Return ByteArray 3 :=
  ⟨⟨Array.replicate (returnSize * 3) n⟩, by simp [WireBytes.size, ByteArray.size, returnSize, macSize]⟩

def zeroTag : Tag32 ByteArray := Tag32.zero

def encodeAnnounce (s : Server) (u : User) (cookie : Tag32 ByteArray)
    (search : PublicKey ByteArray .identity) (extra : ByteArray := .empty)
    (version : AnnounceVersion := .current) (transactionId : UInt64 := 4242) :
    Option (SharedKey Sec × ByteArray) := do
  let shared ← u.secret.shared s.pub
  let query : AnnounceQuery ByteArray := ⟨cookie, search, u.dataKey, transactionId, extra⟩
  let (nonce, sealed, _) := shared.sealFresh query (FakeCrypto.entropyOfNat 77)
  let request : AnnounceRequest ByteArray := ⟨nonce, u.secret.publicKey, sealed⟩
  let wire : ByteArray := Wire.encode (OnionArrival.mk (.announce version request) (returnPath 7))
  return (shared, wire)

structure Reply where
  to : SocketAddr
  returnPath : Return ByteArray 3
  status : AnnounceStatus ByteArray
  nodes : BoundedArray maxSentNodes (NodeInfo ByteArray)
  extra : ByteArray
  transactionId : UInt64
  closestCalls : Array (Fixed ByteArray 32 × Bool)

def askRaw (s : Server) (now : Time) (u : User) (source : SocketAddr) (cookie : Tag32 ByteArray)
    (search : PublicKey ByteArray .identity) (extra : ByteArray := .empty)
    (version : AnnounceVersion := .current) : Option (Server × Recorded × Option Reply) := do
  let (shared, wire) ← encodeAnnounce s u cookie search extra version
  let (s', seen) := feed s now source wire
  let reply? : Option Reply :=
    match seen.sent with
    | #[(to, raw)] =>
      match (Wire.decode raw : Option (OnionPacket ByteArray)) with
      | some (.response3 response) =>
        match (Wire.decode response.data : Option (OnionDelivery ByteArray)) with
        | some (.announce r) =>
          (r.payload.open shared r.nonce).map fun ans =>
            ⟨to, response.returnPath, ans.status, ans.nodes, ans.extra, r.transactionId, seen.closestCalls⟩
        | some (.announceOld r) =>
          (r.payload.open shared r.nonce).map fun ans =>
            ⟨to, response.returnPath, ans.status, ans.nodes, ans.extra, r.transactionId, seen.closestCalls⟩
        | _ => none
      | _ => none
    | _ => none
  return (s', seen, reply?)

def ask (s : Server) (now : Time) (u : User) (source : SocketAddr) (cookie : Tag32 ByteArray)
    (search : PublicKey ByteArray .identity) (version : AnnounceVersion := .current) :
    Option (Server × Reply) := do
  let (s', _, some r) ← askRaw s now u source cookie search .empty version | none
  return (s', r)

def askWith (s : Server) (now : Time) (u : User) (extra : ByteArray)
    (version : AnnounceVersion := .current) : Option (Server × ByteArray) := do
  let (s', _, some r) ← askRaw s now u (addr 20) zeroTag u.secret.publicKey extra version | none
  return (s', r.extra)

def chatIdOf (n : Nat) : SignPublicKey ByteArray .group :=
  let (sk, _) := (FakeCrypto.entropyOfNat (20_000 + n)).signSecretKey (role := .group)
  sk.publicKey

def memberIn (groupId : Nat) (n : Nat) (atAddr : SocketAddr := addr n.toUInt8) :
    PublicAnnounce ByteArray :=
  let (sk, _) := (FakeCrypto.entropyOfNat (30_000 + n)).secretKey (role := .member)
  ⟨chatIdOf groupId, { key := sk.publicKey, addr := some atAddr }⟩

def memberBytes (n : Nat) (atAddr : SocketAddr := addr n.toUInt8) : ByteArray :=
  Wire.encode (memberIn 0 n atAddr)

def maxPublicAnnounce : PublicAnnounce ByteArray :=
  let (memKey, _) := (FakeCrypto.entropyOfNat 91).secretKey (role := .member)
  let (rk, _) := (FakeCrypto.entropyOfNat 92).secretKey (role := .node)
  ⟨chatIdOf 999, { key := memKey.publicKey, addr := some addr6, relay := some (.ofTcp ⟨addr6, rk.publicKey⟩) }⟩

def members (extra : ByteArray) : Option (Array SocketAddr) :=
  (GroupAnnounce.listCodec.decode extra).map (·.items.filterMap (·.addr))

def cookie? : AnnounceStatus ByteArray → Option (Tag32 ByteArray)
  | .absent p | .announced p => some p
  | .found _ => none

def statusKind : AnnounceStatus ByteArray → String
  | .absent _ => "absent"
  | .found _ => "found"
  | .announced _ => "announced"

def announceUser (s : Server) (now : Time) (u : User) (source : SocketAddr) :
    Option (Server × AnnounceStatus ByteArray) := do
  let (s, first) ← ask s now u source zeroTag u.secret.publicKey
  let (s, second) ← ask s now u source (← cookie? first.status) u.secret.publicKey
  return (s, second.status)

def dataStep (s : Server) (now : Time) (dest : PublicKey ByteArray .identity) (size : Nat) :
    Server × Nat × Option (SocketAddr × Return ByteArray 3 × DataResponse ByteArray) :=
  let (nonce, _) := (FakeCrypto.entropyOfNat 5).nonce
  let (eph, _) := (FakeCrypto.entropyOfNat 6).secretKey (role := .onion)
  let request : DataRequest ByteArray := ⟨dest, nonce, eph.publicKey, .mk (Array.replicate size 9)⟩
  let wire : ByteArray := Wire.encode (OnionArrival.mk (.data request) (returnPath 3))
  let (s', seen) := feed s now (addr 50) wire
  let out :=
    match seen.sent with
    | #[(to, raw)] =>
      match (Wire.decode raw : Option (OnionPacket ByteArray)) with
      | some (.response3 response) =>
        match (Wire.decode response.data : Option (OnionDelivery ByteArray)) with
        | some (.data r) => some (to, response.returnPath, r)
        | _ => none
      | _ => none
    | _ => none
  (s', wire.size, out)

def dataFor (s : Server) (now : Time) (dest : PublicKey ByteArray .identity) (size : Nat) :
    Nat × Option (SocketAddr × Return ByteArray 3 × DataResponse ByteArray) :=
  (dataStep s now dest size).2

def rawAnnounceOfSize (type : UInt8) (u : User) (total : Nat) : ByteArray :=
  let (nonce, _) := (FakeCrypto.entropyOfNat 88).nonce
  let cipherLen := total - (1 + 24 + 32 + returnSize * 3)
  let req : AnnounceRequest ByteArray :=
    ⟨nonce, u.secret.publicKey, ⟨.mk (Array.replicate cipherLen 0)⟩⟩
  let version := if type == PacketType.announceRequestOld then .old else .current
  Wire.encode (OnionArrival.mk (.announce version req) (returnPath 7))

def main : IO UInt32 :=
  let (nk, _) := (FakeCrypto.entropyOfNat 777).secretKey (role := .node)
  let sampleNode : NodeInfo ByteArray := ⟨addr 88, nk.publicKey⟩
  let s := mkServer (BoundedArray.truncate #[sampleNode])
  let alice := mkUser 10
  let bob := mkUser 11
  let first := ask s start alice (addr 9) zeroTag alice.secret.publicKey
  let announced := announceUser s start alice (addr 9)
  let stored := (announced.map (·.1)).getD s
  let search := ask stored start bob (addr 8) zeroTag alice.secret.publicKey
  let searchLan := ask stored start bob lanAddr zeroTag alice.secret.publicKey
  let searchOld := ask stored start bob (addr 8) zeroTag alice.secret.publicKey .old
  let aliceNewData : User := { alice with dataKey := (mkUser 12).dataKey }
  let staleData := ask stored start aliceNewData (addr 9) zeroTag alice.secret.publicKey
  let updatedData := announceUser stored start aliceNewData (addr 9)
  let data100 := (dataFor stored start alice.secret.publicKey 100).2
  -- Cookie is bound to one identity key and one source address.
  let stolen := do
    let (s, r) ← ask s start alice (addr 9) zeroTag alice.secret.publicKey
    let pid ← cookie? r.status
    let (_, moved) ← ask s start alice (addr 10) pid alice.secret.publicKey
    let (_, other) ← ask s start bob (addr 9) pid bob.secret.publicKey
    return (statusKind moved.status, statusKind other.status)
  let pingIntervalAfter := do
    let (s, r) ← ask s start alice (addr 9) zeroTag alice.secret.publicKey
    let pid ← cookie? r.status
    let (_, prev) ← ask s (after 300) alice (addr 9) pid alice.secret.publicKey
    let (_, late) ← ask s (after 700) alice (addr 9) pid alice.secret.publicKey
    return (statusKind prev.status, statusKind late.status)
  -- Validate before mutating: valid cookie must not store alice on rejected extra.
  let emptyAnn : PublicAnnounce ByteArray :=
    ⟨chatIdOf 5, { key := (memberIn 5 1).announce.key, addr := none, relay := none }⟩
  let fullGroupsAnn := (List.range maxGroups).foldl (init := s.state.announce) fun a i =>
    (a.addGroupAnnounce start (memberIn i 1)).getD a
  let fullGroupsServer : Server := { s with state := { s.state with announce := fullGroupsAnn } }
  let rejectCheck (base : Server) (extra : ByteArray) (version : AnnounceVersion) :
      Option (Bool × Nat × Nat × Nat) := do
    let (s0, r0) ← ask base start alice (addr 9) zeroTag alice.secret.publicKey
    let pid ← cookie? r0.status
    let (s1, seen, reply?) ← askRaw s0 start alice (addr 9) pid alice.secret.publicKey extra version
    return (reply?.isNone, announceCount s1.state, s1.state.announce.groups.size, seen.closestCalls.size)
  let existingWhenFull := askWith fullGroupsServer start (mkUser 40) (Wire.encode (memberIn 0 2))
  let expiredWhenFull :=
    askWith fullGroupsServer (after 60) (mkUser 41) (Wire.encode (memberIn maxGroups 2))
  -- Pre-decrypt length checks on 0x83 and 0x87.
  let preDecrypt (type : UInt8) (total : Nat) : Nat × Nat × Nat :=
    let wire := rawAnnounceOfSize type alice total
    let (s', seen) := feed s start (addr 9) wire
    (wire.size, seen.sent.size, s'.keys.cacheSize)
  let maxExtra : ByteArray := Wire.encode maxPublicAnnounce
  let maxAnnWire := encodeAnnounce s alice zeroTag alice.secret.publicKey maxExtra .current
  let maxAnnOk := maxAnnWire.map fun (_, wire) =>
    let (_, seen) := feed s start (addr 9) wire
    (maxExtra.size, wire.size, seen.sent.size)
  -- Full 160-entry store keeps the 160 keys closest to the node ID.
  let sortedUsers := ((List.range 162).map (fun i => mkUser (100 + i))).mergeSort fun x y =>
    s.pub.compareDistance x.secret.publicKey y.secret.publicKey == .lt
  let fullStore := do
    let closest ← sortedUsers[0]?
    let middle := (sortedUsers.drop 1).take maxEntries
    let furthest ← sortedUsers[161]?
    let middleFurthest ← middle.getLast?
    let filled := middle.foldl (init := s.state.announce) fun a u =>
      a.store s.pub start ⟨u.secret.publicKey, addr 9, returnPath 7, u.dataKey, start⟩
    let sf : Server := { s with state := { s.state with announce := filled } }
    let (sf1, farStatus) ← announceUser sf start furthest (addr 9)
    let (sf2, refreshStatus) ← announceUser sf1 start middleFurthest (addr 9)
    let (sf3, nearStatus) ← announceUser sf2 start closest (addr 9)
    let (sf4, afterExpStatus) ← announceUser sf3 (after 300) furthest (addr 9)
    return (
      announceCount sf.state,
      statusKind farStatus,
      (sf1.state.announce.find? start furthest.secret.publicKey).isSome,
      statusKind refreshStatus,
      statusKind nearStatus,
      (sf3.state.announce.find? start middleFurthest.secret.publicKey).isSome,
      (sf3.state.announce.find? start closest.secret.publicKey).isSome,
      announceCount sf3.state,
      statusKind afterExpStatus,
      announceCount sf4.state)
  -- Group announces: discovery, newest 4, dedup, 16-member cap, and expiry.
  let groupFirst := askWith s start (mkUser 30) (memberBytes 1)
  let groupSecond := groupFirst.bind fun (s, _) => askWith s start (mkUser 31) (memberBytes 2)
  let groupAgain := groupSecond.bind fun (s, _) => askWith s (after 30) (mkUser 30) (memberBytes 1)
  let groupBothAlive := groupAgain.bind fun (s, _) => askWith s (after 59) (mkUser 32) (memberBytes 3)
  let groupReadAt60 := groupAgain.map fun (s, _) =>
    (s.state.announce.groupAnnounces (after 60) (chatIdOf 0) (memberIn 0 3).announce.key).items.filterMap (·.addr)
  let groupStaleAt60 := groupAgain.bind fun (s, _) => askWith s (after 60) (mkUser 32) (memberBytes 3)
  let groupStaleStored := groupStaleAt60.bind fun (s, _) =>
    (s.state.announce.groups.get? (chatIdOf 0)).map (·.announces.size)
  let groupAlive := groupAgain.bind fun (s, _) => askWith s (after 89) (mkUser 32) (memberBytes 3)
  let groupLate := groupAgain.bind fun (s, _) => askWith s (after 90) (mkUser 32) (memberBytes 3)
  let newestFour := do
    let s5 ← (List.range 5).foldlM (init := s) fun acc i =>
      (askWith acc start (mkUser (50 + i)) (memberBytes (i + 1))).map (·.1)
    let (s6, out6) ← askWith s5 start (mkUser 56) (memberBytes 6)
    let (s1, _) ← askWith s6 start (mkUser 50) (memberBytes 1 (addr 99))
    let (_, out7) ← askWith s1 start (mkUser 57) (memberBytes 7)
    return (← members out6, ← members out7)
  let groupCap :=
    let a20 := (List.range 20).foldl (init := s.state.announce) fun a i =>
      (a.addGroupAnnounce start (memberIn 7 (i + 1))).getD a
    (a20.groups.get? (chatIdOf 7)).map fun g =>
      (g.announces.size, g.announces.items.filterMap (·.announce.addr) |>.take 2,
        g.announces.items.filterMap (·.announce.addr) |>.extract 14 16)
  let v4AnnSize := (Wire.encode (β := ByteArray) (memberIn 0 1).announce).size
  let maxAnnSize := (Wire.encode (β := ByteArray) maxPublicAnnounce.announce).size
  let groupSizes := groupSecond.bind fun (sg, _) =>
    (askWith sg start (mkUser 60) maxExtra).map fun (sm, _) =>
      (relayLayer.sizes sm.state,
        (relayLayer.sizes sm.state).all fun sz => sz.limit.all (sz.count ≤ ·))
  let countsCheck := do
    let (sc1, _) ← searchOld
    let (sc2, dataSz, _) := dataStep sc1 start alice.secret.publicKey 100
    let (sc3, _, _) := dataStep sc2 start bob.secret.publicKey 100
    let (sc4, _, _) ← askRaw sc3 start alice (addr 9) zeroTag alice.secret.publicKey
      (Wire.encode emptyAnn) .current
    let cs := relayLayer.counts sc4.state
    return (cs[PacketType.announceRequestOld]?, cs[PacketType.onionDataRequest]?,
      cs[PacketType.announceRequest]?, dataSz, cs.size)
  -- Own group announce: returned even when external groups table is full, never expires,
  -- deduplicated against self, and cleared when removed.
  let ownAnn := (memberIn maxGroups 90 (addr 77)).announce
  let (sOwn, ()) := callOp fullGroupsServer start (.setOwnGroup (chatIdOf maxGroups) (some ownAnn))
  let ownWhenFull := askWith sOwn start (mkUser 70) (Wire.encode (memberIn maxGroups 1 (addr 71)))
  let ownStillAt1000 := ownWhenFull.bind fun (s1, _) =>
    askWith s1 (after 1000) (mkUser 71) (Wire.encode (memberIn maxGroups 2 (addr 72)))
  let ownSelfExcluded := ownWhenFull.bind fun (s1, _) =>
    askWith s1 start (mkUser 72) (Wire.encode (memberIn maxGroups 90 (addr 77)))
  let (sOwnCleared, ()) := callOp sOwn start (.setOwnGroup (chatIdOf maxGroups) none)
  let ownAfterClear := askWith sOwnCleared start (mkUser 73) (Wire.encode (memberIn maxGroups 3 (addr 73)))
  run
    [ equal "first answer" (first.map fun (_, r) =>
        (r.to, r.returnPath == returnPath 7, statusKind r.status, r.transactionId, r.nodes.items))
        (some (addr 9, true, "absent", 4242, #[sampleNode]))
    , equal "announced" (announced.map (statusKind ·.2)) (some "announced")
    , equal "found by another user" (search.map (·.2.status)) (some (.found alice.dataKey))
    , equal "closest uses search key and toLan false" (search.map (·.2.closestCalls))
        (some #[(alice.secret.publicKey.bytes, false)])
    , equal "closest uses toLan true for LAN source" (searchLan.map (·.2.closestCalls))
        (some #[(alice.secret.publicKey.bytes, true)])
    , equal "old version returns found and nodes"
        (searchOld.map fun (_, r) => (r.status, r.nodes.items))
        (some (.found alice.dataKey, #[sampleNode]))
    , equal "changed data key without cookie is absent"
        (staleData.map (statusKind ·.2.status)) (some "absent")
    , equal "changed data key with cookie updates entry"
        (updatedData.bind fun (su, st) =>
          (ask su start bob (addr 8) zeroTag alice.secret.publicKey).map fun (_, r) =>
            (statusKind st, r.status))
        (some ("announced", .found aliceNewData.dataKey))
    , equal "unknown key" (ask stored start bob (addr 8) zeroTag bob.secret.publicKey |>.map
        (statusKind ·.2.status)) (some "absent")
    , equal "cookie bound to key and address" stolen (some ("absent", "absent"))
    , equal "cookie previous period and expiry" pingIntervalAfter (some ("announced", "absent"))
    , equal "old request with extra does not mutate"
        (rejectCheck s (memberBytes 1) .old) (some (true, 0, 0, 0))
    , equal "malformed extra does not mutate"
        (rejectCheck s (.mk #[1, 2, 3]) .current) (some (true, 0, 0, 0))
    , equal "invalid empty group announce does not mutate"
        (rejectCheck s (Wire.encode emptyAnn) .current) (some (true, 0, 0, 0))
    , equal "trailing extra byte does not mutate"
        (rejectCheck s (memberBytes 1 ++ ByteArray.mk #[0]) .current) (some (true, 0, 0, 0))
    , equal "full group store does not mutate"
        (rejectCheck fullGroupsServer (Wire.encode (memberIn maxGroups 1)) .current)
        (some (true, 0, maxGroups, 0))
    , equal "existing group accepts member when full"
        (existingWhenFull.bind (members ·.2)) (some #[addr 1])
    , equal "expired groups make room for new group"
        (expiredWhenFull.map fun (se, _) => se.state.announce.groups.size) (some 1)
    , equal "0x87 353 rejected pre-decrypt" (preDecrypt 0x87 353) (353, 0, 0)
    , equal "0x87 490 accepted" maxAnnOk (some (136, 490, 1))
    , equal "0x87 491 rejected pre-decrypt" (preDecrypt 0x87 491) (491, 0, 0)
    , equal "0x83 353 rejected pre-decrypt" (preDecrypt 0x83 353) (353, 0, 0)
    , equal "0x83 355 rejected pre-decrypt" (preDecrypt 0x83 355) (355, 0, 0)
    , equal "0x83 490 rejected pre-decrypt" (preDecrypt 0x83 490) (490, 0, 0)
    , equal "data goes back along announce" (data100.map fun (to, r, d) =>
        (to, r == returnPath 7, d.payload.size)) (some (addr 9, true, 100))
    , equal "data payload 0 rejected" (dataFor stored start alice.secret.publicKey 0).2.isSome false
    , equal "data payload 16 rejected"
        (let (sz, r) := dataFor stored start alice.secret.publicKey 16; (sz, r.isSome)) (282, false)
    , equal "data payload 17 accepted"
        (let (sz, r) := dataFor stored start alice.secret.publicKey 17; (sz, r.isSome)) (283, true)
    , equal "data max 1400 accepted"
        (let (sz, r) := dataFor stored start alice.secret.publicKey 1134; (sz, r.isSome)) (1400, true)
    , equal "data 1401 rejected"
        (let (sz, r) := dataFor stored start alice.secret.publicKey 1135; (sz, r.isSome)) (1401, false)
    , equal "no data for unknown key"
        (dataFor stored start bob.secret.publicKey 100).2.isSome false
    , equal "announce lives at 299 s"
        (dataFor stored (after 299) alice.secret.publicKey 100).2.isSome true
    , equal "announce expires at 300 s"
        (dataFor stored (after 300) alice.secret.publicKey 100).2.isSome false
    , equal "full 160-entry store eviction" fullStore
        (some (160, "absent", false, "announced", "announced", false, true, 160, "announced", 1))
    , equal "first group member hears nobody" (groupFirst.bind (members ·.2)) (some #[])
    , equal "second group member hears first" (groupSecond.bind (members ·.2)) (some #[addr 1])
    , equal "member does not hear itself" (groupAgain.bind (members ·.2)) (some #[addr 2])
    , equal "addGroupAnnounce rejects empty announce"
        (s.state.announce.addGroupAnnounce start emptyAnn).isNone true
    , equal "both group members live at 59 s" (groupBothAlive.bind (members ·.2))
        (some #[addr 1, addr 2])
    , equal "stale group member hidden on read at 60 s" groupReadAt60 (some #[addr 1])
    , equal "stale group member pruned on insert at 60 s"
        (groupStaleAt60.bind (members ·.2), groupStaleStored) (some #[addr 1], some 2)
    , equal "refreshed group member lives at 89 s" (groupAlive.bind (members ·.2)) (some #[addr 1])
    , equal "group expires at 60 s" (groupLate.bind (members ·.2)) (some #[])
    , equal "group returns newest 4 and deduplicates" newestFour
        (some (#[addr 5, addr 4, addr 3, addr 2], #[addr 99, addr 6, addr 5, addr 4]))
    , equal "group caps at 16 and evicts oldest" groupCap
        (some (16, #[addr 5, addr 6], #[addr 19, addr 20]))
    , equal "sizes and wake"
        (relayLayer.sizes stored.state, relayLayer.latest stored.state, announceCount stored.state)
        ([⟨"entries", 1, some 160, some (32 + 7 + returnSize * 3 + 32)⟩,
          ⟨"groups", 0, some 512, some 0⟩,
          ⟨"groupAnnounces", 0, some (maxGroups * maxGroupAnnounces), some 0⟩,
          ⟨"ownGroups", 0, none, some 0⟩], none, 1)
    , equal "group sizes report announce count and wire bytes" groupSizes
        (some ([⟨"entries", 0, some 160, some 0⟩,
          ⟨"groups", 2, some 512, some 64⟩,
          ⟨"groupAnnounces", 3, some (maxGroups * maxGroupAnnounces),
            some (2 * v4AnnSize + maxAnnSize)⟩,
          ⟨"ownGroups", 0, none, some 0⟩], true))
    , equal "own group announce returned even when groups store is full"
        (ownWhenFull.bind (members ·.2), ownWhenFull.map (·.1.state.announce.groups.size))
        (some #[addr 77], some maxGroups)
    , equal "own group announce does not expire after 1000 s"
        (ownStillAt1000.bind (members ·.2)) (some #[addr 77])
    , equal "own group announce excluded when asker matches own key"
        (ownSelfExcluded.bind (members ·.2)) (some #[addr 71])
    , holds "cleared own group announce no longer bypasses full store"
        ownAfterClear.isNone
    , equal "counts record handled 0x83, 0x85, 0x87 only" countsCheck
        (some (some ⟨1, minAnnounceRequestRecv⟩, some ⟨1, 366⟩,
          some ⟨2, 2 * minAnnounceRequestRecv⟩, 366, 3))
    , equal "status reports live counts"
        (relayLayer.status stored.state start, relayLayer.status stored.state (after 300))
        ("entries 1/160, groups 0/512", "entries 0/160, groups 0/512") ]
