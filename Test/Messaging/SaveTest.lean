import Test.Check
import Test.FakeCrypto
import Tox.Save.Conference
import Tox.Save.Group
import Tox.Save.Save

/-!
Unit tests for `Tox.Save` profile, conference, and group converters. These run
against `Test.FakeCrypto` without `Tox.Node.Node` or libsodium.
-/

open Tox Tox.Crypto Tox.Net Tox.Wire Test
open scoped Test.FakeCrypto

-- Check that opening both namespaces leaves `RawSaved` and `RawSavedGroup` unambiguous.
section NamespaceCheck
open Tox.Save
open Tox.Save.Group
example : RawSaved := {}
example (g : RawSavedGroup) : RawSavedGroup := g
end NamespaceCheck

deriving instance Repr for Tox.Messaging.SavedContact

private def sc : Tox.Save.SecretCodec Test.FakeCrypto.Secret where
  ofBytes b := ⟨Fixed.ofConcrete b⟩
  toBytes s := s.bytes.toConcrete

private def text (s : String) : ByteArray := s.toUTF8

private def b4 (a b c d : UInt8) : Bytes 4 := ⟨⟨#[a, b, c, d]⟩, rfl⟩

private def b16 (x : UInt8) : Bytes 16 :=
  ⟨⟨Array.replicate 16 x⟩, by simp [ByteArray.size]⟩

private def b32 (x : UInt8) : Bytes 32 :=
  ⟨⟨Array.replicate 32 x⟩, by simp [ByteArray.size]⟩

private def b32Head (first rest : UInt8) : Bytes 32 :=
  ⟨⟨Array.ofFn fun (i : Fin 32) => if i.val == 0 then first else rest⟩, by simp [ByteArray.size]⟩

private def b64 (x : UInt8) : Fixed ByteArray 64 :=
  ⟨⟨Array.replicate 64 x⟩, by simp [WireBytes.size, ByteArray.size]⟩

private def nospam (n : UInt8) : Tox.Messaging.Nospam := b4 n 2 3 4

private def setByte (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if h : i < b.size then b.set i v h else b

private def mkNode (i : Nat) (v6 : Bool := false) : NodeInfo ByteArray :=
  let ip : Ip :=
    if v6 then .v6 (b16 (i % 256).toUInt8)
    else .v4 (b4 10 ((i / 65536) % 256).toUInt8 ((i / 256) % 256).toUInt8 (i % 256).toUInt8)
  let raw := b32Head ((i % 251) + 1).toUInt8 ((i / 251) % 256).toUInt8
  ⟨⟨ip, (33445 + i % 1000).toUInt16⟩, ⟨Fixed.ofConcrete raw⟩⟩

private def mkKeyPair (role : SignRole) (seed : Bytes 32) : Tox.Group.KeyPairPub ByteArray role :=
  let sk := sc.ofBytes seed
  let sig : SignPublicKey ByteArray role := ⟨Primitives.signPublic sk⟩
  let enc : PublicKey ByteArray role.toKeyRole :=
    ⟨Primitives.publicKey (Primitives.signBoxSecret (β := ByteArray) sk)⟩
  ⟨enc, sig⟩

private def mkRawGroup (chatByte selfByte : UInt8) (isFounder : Bool)
    (peers : Array (Tox.Group.SavedPeer ByteArray) := #[])
    (mods : Array (SignPublicKey ByteArray .member) := #[])
    (disconnected : Bool := false) : Tox.Save.RawSavedGroup :=
  let chatSeed := b32 chatByte
  let selfSeed := b32 selfByte
  { disconnected
    shared :=
      { version := 7
        founder := mkKeyPair .member (b32 99)
        maxPeers := 256
        name := text "room"
        privacy := .closed
        password := text "pw"
        modListHash := ⟨Fixed.ofConcrete (b32 42)⟩
        topicLock := 1
        voice := .moderators }
    sharedSignature := ⟨b64 0xaa⟩
    topic :=
      { version := 3
        checksum := 0x1234
        topic := text "hello"
        setter := ⟨Fixed.ofConcrete (b32 55)⟩ }
    topicSignature := ⟨b64 0xbb⟩
    moderators := BoundedArray.truncate mods
    chatKey := mkKeyPair .group chatSeed
    chatSeed := if isFounder then some chatSeed else none
    selfKey := mkKeyPair .member selfSeed
    selfSeed
    nick := text "alice"
    role := if isFounder then .founder else .user
    status := .away
    savedPeers := BoundedArray.truncate peers }

/-- Build a 1-element MessagePack group array with caller-chosen raw fields so
tests can encode out-of-range values that `encodeOne` prevents. -/
private def packCustomGroup
    (privacy : Nat := 0) (maxPeers : Nat := 10) (version : Nat := 1)
    (topicLock : Nat := 0) (voice : Nat := 0)
    (nameLen : Nat := 2) (name : ByteArray := text "ok")
    (password : ByteArray := .empty) (topic : ByteArray := .empty)
    (modCount : Nat := 0) (modBytes : Option ByteArray := none)
    (selfPub : ByteArray := (Bytes.zero 64).data)
    (chatSecret : ByteArray := (Bytes.zero 96).data)
    (selfSecret : Option ByteArray := none)
    (role : Nat := 2) (status : Nat := 0) (nick : ByteArray := text "n")
    (saved : Option ByteArray := none) : ByteArray :=
  let chatKey := mkKeyPair .group (b32 11)
  let selfSeed := b32 22
  let defaultSelfSk := (Bytes.zero 32).data ++ selfSeed.data ++ (Bytes.zero 32).data
  let b := MsgPack.array .empty 1
  let b := MsgPack.array b 7
  let b := MsgPack.array b 8
  let b := MsgPack.bool b false
  let b := MsgPack.uint b nameLen
  let b := MsgPack.uint b privacy
  let b := MsgPack.uint b maxPeers
  let b := MsgPack.uint b password.size
  let b := MsgPack.uint b version
  let b := MsgPack.uint b topicLock
  let b := MsgPack.uint b voice
  let b := MsgPack.array b 5
  let b := MsgPack.bin b (b64 0x11).data
  let b := MsgPack.bin b (Wire.encode (mkKeyPair .member (b32 33)))
  let b := MsgPack.bin b name
  let b := MsgPack.bin b password
  let b := MsgPack.bin b (b32 44).data
  let b := MsgPack.array b 6
  let b := MsgPack.uint b 0
  let b := MsgPack.uint b 0
  let b := MsgPack.uint b 0
  let b := MsgPack.bin b topic
  let b := MsgPack.bin b (b32 0).data
  let b := MsgPack.bin b (b64 0).data
  let b := MsgPack.uint (MsgPack.array b 2) modCount
  let b := match modBytes with | none => MsgPack.nil b | some bs => MsgPack.bin b bs
  let b := MsgPack.array b 4
  let b := MsgPack.bin b (Wire.encode chatKey)
  let b := MsgPack.bin b chatSecret
  let b := MsgPack.bin b selfPub
  let b := MsgPack.bin b (selfSecret.getD defaultSelfSk)
  let b := MsgPack.array b 4
  let b := MsgPack.uint b nick.size
  let b := MsgPack.uint b role
  let b := MsgPack.uint b status
  let b := MsgPack.bin b nick
  match saved with
  | none => MsgPack.nil (MsgPack.uint (MsgPack.array b 2) 0)
  | some bs => MsgPack.bin (MsgPack.uint (MsgPack.array b 2) bs.size) bs

private def fileHeader : ByteArray :=
  Codec.u32le.put 0x15ed1b1f (Codec.u32le.put 0 .empty)

private def putSec (cookie ty : UInt16) (payload acc : ByteArray) : ByteArray :=
  let acc := Codec.u32le.put payload.size.toUInt32 acc
  let acc := Codec.u16le.put ty acc
  let acc := Codec.u16le.put cookie acc
  acc ++ payload

private def sectionTypes (data : ByteArray) : Array UInt16 :=
  go (data.size + 1) 8 #[]
where
  go : Nat → Nat → Array UInt16 → Array UInt16
    | 0, _, acc => acc
    | k + 1, pos, acc =>
      match Codec.u32le.get data pos data.size, Codec.u16le.get data (pos + 4) data.size with
      | some (len, _), some (ty, _) =>
        go k (pos + 8 + len.toNat) (acc.push ty)
      | _, _ => acc

private def findSection (data : ByteArray) (wanted : UInt16) : Option ByteArray :=
  go (data.size + 1) 8
where
  go : Nat → Nat → Option ByteArray
    | 0, _ => none
    | k + 1, pos =>
      match Codec.u32le.get data pos data.size, Codec.u16le.get data (pos + 4) data.size with
      | some (len, _), some (ty, _) =>
        if ty == wanted then some (data.extract (pos + 8) (pos + 8 + len.toNat))
        else go k (pos + 8 + len.toNat)
      | _, _ => none

private def containsSub (hay needle : ByteArray) : Bool :=
  (List.range (hay.size + 1)).any fun i => hay.extract i (i + needle.size) == needle

private def nestedArray : Nat → ByteArray
  | 0 => .mk #[0xc0]
  | k + 1 => MsgPack.array .empty 1 ++ nestedArray k

private def mkRawContact (status : UInt8) (keyByte : UInt8)
    (nameLen : UInt16 := 0) (userStatus : UInt8 := 0) (lastSeen : UInt64 := 0) : ByteArray :=
  let out := ByteArray.empty.push status
  let out := out ++ (b32 keyByte).data
  let out := out ++ (Bytes.zero 1024).data ++ (Bytes.zero 1).data
  let out := Codec.u16.put 0 out
  let out := out ++ (Bytes.zero 128).data
  let out := Codec.u16.put nameLen out
  let out := out ++ (Bytes.zero 1007).data ++ (Bytes.zero 1).data
  let out := Codec.u16.put 0 out
  let out := (out.push userStatus) ++ (Bytes.zero 3).data ++ (Bytes.zero 4).data
  Codec.u64.put lastSeen out

private def conferenceChecks : List Check :=
  let p1 : Tox.Conference.SavedPeer ByteArray :=
    { key := ⟨Fixed.ofConcrete (b32 1)⟩
      nodeId := ⟨Fixed.ofConcrete (b32 2)⟩
      number := 5
      lastActive := ⟨0x0102030405060708⟩
      name := ⟨Array.replicate 128 0x61⟩ }
  let p0 : Tox.Conference.SavedPeer ByteArray :=
    { key := ⟨Fixed.ofConcrete (b32 3)⟩
      nodeId := ⟨Fixed.ofConcrete (b32 4)⟩
      number := 6
      lastActive := ⟨0⟩
      name := .empty }
  let c1 : Tox.Conference.SavedConference ByteArray :=
    { id := ⟨.text, b32 9⟩
      messageSequence := 42
      unreliableSequence := 7
      ownNumber := 3
      title := ⟨Array.replicate 128 0x62⟩
      peers := #[p1, p0] }
  let c2 : Tox.Conference.SavedConference ByteArray :=
    { id := ⟨.av, b32 10⟩
      messageSequence := 0
      unreliableSequence := 0
      ownNumber := 0
      title := .empty
      peers := #[] }
  let e1 := Tox.Save.Conference.encodeOne c1
  let e2 := Tox.Save.Conference.encodeOne c2
  -- First peer starts after 46-byte header plus 128-byte title; lastActive sits at offset 66.
  let lastActiveOff := 46 + 128 + 66
  let badType2 := setByte e2 0 2
  let badType255 := setByte e2 0 255
  let badTitle := (e2.extract 0 45).push 129 ++ ⟨Array.replicate 129 0x61⟩
  let badCountHuge := (Codec.u32le.put 0xffffffff (e2.extract 0 41)).push 0
  let badCountShort := ((Codec.u32le.put 1 (e2.extract 0 41)).push 0) ++ ⟨Array.replicate 74 0⟩
  let badName :=
    ((Codec.u32le.put 1 (e2.extract 0 41)).push 0)
      ++ ⟨Array.replicate 74 0⟩ ++ .mk #[129] ++ ⟨Array.replicate 129 0x63⟩
  let overLong : Tox.Conference.SavedConference ByteArray :=
    { c2 with
      title := ⟨Array.replicate 300 0x64⟩
      peers := #[{ p0 with name := ⟨Array.replicate 300 0x65⟩ }] }
  let decOverLong := Tox.Save.Conference.decodeOne? (Tox.Save.Conference.encodeOne overLong)
  let prefixed := .mk #[0xde, 0xad] ++ e2
  let corrupt := e2 ++ .mk #[1, 2, 3]
  let decCorrupt := Tox.Save.Conference.decodeSection corrupt
  let both : Tox.Conference.Saved ByteArray := { chats := #[c1, c2] }
  [ holds "conf round-trip text with 128-byte bounds" (Tox.Save.Conference.decodeOne? e1 == some c1)
  , holds "conf round-trip av empty" (Tox.Save.Conference.decodeOne? e2 == some c2)
  , holds "conf decodeAt? at non-zero offset"
      (Tox.Save.Conference.decodeAt? prefixed 2 == some (c2, prefixed.size))
  , equal "conf messageSequence written verbatim" (Codec.u32le.get e1 33 e1.size) (some (42, 37))
  , equal "conf unreliableSequence written verbatim" (Codec.u16le.get e1 37 e1.size) (some (7, 39))
  , equal "conf lastActive encoded as u64le"
      (e1.extract lastActiveOff (lastActiveOff + 8)) (.mk #[8, 7, 6, 5, 4, 3, 2, 1])
  , holds "conf rejects type 2" (Tox.Save.Conference.decodeOne? badType2).isNone
  , holds "conf rejects type 255" (Tox.Save.Conference.decodeOne? badType255).isNone
  , holds "conf rejects titleLen 129" (Tox.Save.Conference.decodeOne? badTitle).isNone
  , holds "conf rejects nameLen 129" (Tox.Save.Conference.decodeOne? badName).isNone
  , holds "conf encodeOne truncates title and name to 128"
      (decOverLong.map (fun c => (c.title.size, (c.peers[0]?.map (·.name.size)).getD 0))
        == some (128, 128))
  , holds "conf rejects huge peer count" (Tox.Save.Conference.decodeOne? badCountHuge).isNone
  , holds "conf rejects peer shorter than 75 bytes" (Tox.Save.Conference.decodeOne? badCountShort).isNone
  , holds "conf rejects trailing byte" (Tox.Save.Conference.decodeOne? (e2.push 0)).isNone
  , holds "conf empty section" (Tox.Save.Conference.decodeSection .empty == {})
  , holds "conf section round-trip"
      (Tox.Save.Conference.decodeSection (Tox.Save.Conference.encodeSection both) == both)
  , holds "conf corrupt section kept in unread" (decCorrupt == { unread := some corrupt })
  , equal "conf encodeSection writes unread when chats empty"
      (Tox.Save.Conference.encodeSection decCorrupt) corrupt
  , equal "conf encodeSection omits unread when chats non-empty"
      (Tox.Save.Conference.encodeSection { chats := #[c2], unread := some corrupt }) e2 ]

/-- Read saved members like c-toxcore. It also takes a node with a UDP address for the relay. -/
private def readLikeC (data : ByteArray) : Array (PublicKey ByteArray .member) :=
  go Tox.Group.maxSavedPeers 0 #[]
where
  go : Nat → Nat → Array (PublicKey ByteArray .member) → Array (PublicKey ByteArray .member)
    | 0, _, out => out
    | fuel + 1, pos, out =>
      let afterAddr := ((SocketAddr.packed (β := ByteArray) .udp).get data pos data.size).map (·.2)
      let start := afterAddr.getD pos
      let afterRelay := ((Wire.codec (β := ByteArray) (α := AnyNode ByteArray)).get
        data start data.size).map (·.2)
      if afterAddr.isNone && afterRelay.isNone then out
      else
        match (Wire.codec (β := ByteArray) (α := PublicKey ByteArray .member)).get
            data (afterRelay.getD start) data.size with
        | some (key, next) => go fuel next (out.push key)
        | none => out

private def groupChecks : List Check :=
  let n4 := mkNode 1 false
  let n6 := mkNode 2 true
  let peers : Array (Tox.Group.SavedPeer ByteArray) :=
    #[ { key := ⟨Fixed.ofConcrete (b32Head 2 0x55)⟩, addr := some n4.addr, relay := none }
     , { key := ⟨Fixed.ofConcrete (b32Head 10 0x66)⟩, addr := some n6.addr, relay := none }
     , { key := ⟨Fixed.ofConcrete (b32Head 7 0x77)⟩, addr := some n4.addr, relay := some (AnyNode.ofTcp n4) }
     , { key := ⟨Fixed.ofConcrete (b32Head 8 0x88)⟩, addr := none, relay := some (AnyNode.ofTcp n6) } ]
  let peersWithInvalid := peers.push { key := ⟨Fixed.ofConcrete (b32 9)⟩ }
  -- These keys start like an address.
  let withoutRelay : Array (Tox.Group.SavedPeer ByteArray) :=
    #[2, 10, 130, 138, 2, 10, 130, 138].mapIdx fun i head =>
      { key := ⟨Fixed.ofConcrete (b32Head head i.toUInt8)⟩, addr := some n4.addr }
  let ew := Tox.Save.Group.encodeOne sc (mkRawGroup 1 2 false withoutRelay)
  -- An empty list takes 2 bytes. A long one has 2 sizes with 3 bytes each.
  let listStart := (Tox.Save.Group.encodeOne sc (mkRawGroup 1 2 false #[])).size - 2 + 6
  let peersUdpRelay : Array (Tox.Group.SavedPeer ByteArray) :=
    #[ { key := ⟨Fixed.ofConcrete (b32 12)⟩, addr := none, relay := some (AnyNode.ofUdp n4) } ]
  let mods100 : Array (SignPublicKey ByteArray .member) :=
    (Array.range 100).map fun i => ⟨Fixed.ofConcrete (b32 (i + 1).toUInt8)⟩
  let founder := mkRawGroup 1 2 true peers mods100
  let member := mkRawGroup 1 3 false #[] #[] (disconnected := true)
  let other := mkRawGroup 4 5 false #[] #[]
  let ef := Tox.Save.Group.encodeOne sc founder
  let em := Tox.Save.Group.encodeOne sc member
  let eo := Tox.Save.Group.encodeOne sc other
  let entryF := ef.extract 1 ef.size
  let entryO := eo.extract 1 eo.size
  let expectedChatSk :=
    let sk := sc.ofBytes (b32 1)
    (sc.toBytes (Primitives.signBoxSecret (β := ByteArray) sk)).data
      ++ (b32 1).data ++ (Primitives.signPublic (β := ByteArray) sk).data
  let wrongChatSk := (Bytes.zero 32).data ++ (b32 77).data ++ (Bytes.zero 32).data
  let maxBounds := packCustomGroup
    (name := ⟨Array.replicate 48 0x61⟩)
    (password := ⟨Array.replicate 32 0x62⟩)
    (topic := ⟨Array.replicate 512 0x63⟩)
    (nick := ⟨Array.replicate 128 0x64⟩)
    (modCount := 0) (modBytes := some .empty)
  let oneSavedPeer :=
    (SocketAddr.packed (β := ByteArray) .udp).put n4.addr .empty ++ (b32 15).data
  let truncatedSaved := packCustomGroup (saved := some (oneSavedPeer ++ .mk #[2, 1, 2]))
  -- Depth 7 array around a nil leaf is 8 levels and fits skip depth 8; depth 8 does not.
  let deepOk := nestedArray 7
  let deepToo := nestedArray 8
  let mixed := MsgPack.array .empty 3 ++ entryF ++ deepOk ++ entryO
  let decMixed := Tox.Save.Group.decodeSection sc mixed
  let tooDeepSec := MsgPack.array .empty 2 ++ entryF ++ deepToo
  let trailingSec := ef.push 0xc0
  let truncatedSec := MsgPack.array .empty 1 ++ .mk #[0xc4, 10, 1]
  let decGarbage := Tox.Save.Group.decodeSection sc (text "groups")
  -- KeyRing import, export, deduplication, and missing-handle handling.
  let (imported, kr) := Tox.Save.Group.importSaved sc KeyRing.empty
    { chats := #[founder, member, other], unread := #[.mk #[0xc3]] }
  let exported := Tox.Save.Group.exportSaved sc kr imported (some (text "old"))
  let (impMember, krDup) := Tox.Save.Group.importGroup sc kr member
  let exportedDup := Tox.Save.Group.exportSaved sc krDup
    { chats := imported.chats.push impMember }
  let droppedSelfKr := match imported.chats[0]? with
    | some g => kr.dropMember g.selfSign g.selfBox
    | none => kr
  let droppedChatKr := match imported.chats[0]?.bind (·.chatSign) with
    | some h => kr.dropGroup h
    | none => kr
  let (impBad, krBad) := Tox.Save.Group.importGroup sc KeyRing.empty
    { other with chatSeed := some (b32 99) }
  [ equal "group encodeOne prefix 0x91 0x97" (ef.extract 0 2) (.mk #[0x91, 0x97])
  , holds "group founder 96-byte secret layout" (containsSub ef expectedChatSk)
  , holds "group member 96 zero bytes" (containsSub em (Bytes.zero 96).data)
  , holds "group founder round-trip with keys 2 and 10 and 100 mods"
      (Tox.Save.Group.decodeOne? sc ef == some founder)
  , holds "group disconnected member round-trip" (Tox.Save.Group.decodeOne? sc em == some member)
  , holds "group drops peer without addr or relay"
      ((Tox.Save.Group.decodeOne? sc (Tox.Save.Group.encodeOne sc (mkRawGroup 1 2 true peersWithInvalid))).map
        (·.savedPeers.items) == some peers)
  , holds "group round-trip of members without a relay"
      ((Tox.Save.Group.decodeOne? sc ew).map (·.savedPeers.items) == some withoutRelay)
  , holds "c-toxcore reads all members without a relay"
      (readLikeC (ew.extract listStart ew.size) == withoutRelay.map (·.key))
  , holds "group normalises saved relay transport to tcp"
      ((Tox.Save.Group.decodeOne? sc (Tox.Save.Group.encodeOne sc (mkRawGroup 1 2 false peersUdpRelay))).bind
        (fun g => g.savedPeers.items[0]?.bind (·.relay)) == some (AnyNode.ofTcp n4))
  , equal "group readSaved keeps valid prefix before truncated peer"
      ((Tox.Save.Group.decodeOne? sc truncatedSaved).map (·.savedPeers.size)) (some 1)
  , holds "group decodeOne? rejects bare 7-array" (Tox.Save.Group.decodeOne? sc entryF).isNone
  , holds "group decodeOne? rejects 2-element array"
      (Tox.Save.Group.decodeOne? sc (MsgPack.array .empty 2 ++ entryF ++ entryO)).isNone
  , holds "group decodeOne? rejects trailing byte" (Tox.Save.Group.decodeOne? sc (em.push 0)).isNone
  , holds "group accepts exact max field sizes and empty bin mods"
      (Tox.Save.Group.decodeOne? sc maxBounds).isSome
  , holds "group accepts redundant nameLen, selfPub, and signature"
      ((Tox.Save.Group.decodeOne? sc (packCustomGroup (nameLen := 999) (selfPub := .mk #[1, 2]))).map
        (·.selfKey) == some (mkKeyPair .member (b32 22)))
  , holds "group drops mismatched chatSeed on decode"
      ((Tox.Save.Group.decodeOne? sc (packCustomGroup (chatSecret := wrongChatSk))).map
        (·.chatSeed) == some none)
  , holds "group rejects short selfSecret"
      (Tox.Save.Group.decodeOne? sc (packCustomGroup (selfSecret := some (Bytes.zero 64).data))).isNone
  , holds "group rejects privacy 2" (Tox.Save.Group.decodeOne? sc (packCustomGroup (privacy := 2))).isNone
  , holds "group rejects privacy 256" (Tox.Save.Group.decodeOne? sc (packCustomGroup (privacy := 256))).isNone
  , holds "group rejects maxPeers 65536" (Tox.Save.Group.decodeOne? sc (packCustomGroup (maxPeers := 65536))).isNone
  , holds "group rejects version 2^32" (Tox.Save.Group.decodeOne? sc (packCustomGroup (version := 4294967296))).isNone
  , holds "group rejects topicLock 2^32" (Tox.Save.Group.decodeOne? sc (packCustomGroup (topicLock := 4294967296))).isNone
  , holds "group rejects voice 3" (Tox.Save.Group.decodeOne? sc (packCustomGroup (voice := 3))).isNone
  , holds "group rejects voice 256" (Tox.Save.Group.decodeOne? sc (packCustomGroup (voice := 256))).isNone
  , holds "group rejects role 4" (Tox.Save.Group.decodeOne? sc (packCustomGroup (role := 4))).isNone
  , holds "group rejects role 256" (Tox.Save.Group.decodeOne? sc (packCustomGroup (role := 256))).isNone
  , holds "group rejects status 3" (Tox.Save.Group.decodeOne? sc (packCustomGroup (status := 3))).isNone
  , holds "group rejects status 256" (Tox.Save.Group.decodeOne? sc (packCustomGroup (status := 256))).isNone
  , holds "group rejects name 49" (Tox.Save.Group.decodeOne? sc (packCustomGroup (name := ⟨Array.replicate 49 0x61⟩))).isNone
  , holds "group rejects password 33" (Tox.Save.Group.decodeOne? sc (packCustomGroup (password := ⟨Array.replicate 33 0x61⟩))).isNone
  , holds "group rejects topic 513" (Tox.Save.Group.decodeOne? sc (packCustomGroup (topic := ⟨Array.replicate 513 0x61⟩))).isNone
  , holds "group rejects nick 129" (Tox.Save.Group.decodeOne? sc (packCustomGroup (nick := ⟨Array.replicate 129 0x61⟩))).isNone
  , holds "group rejects 101 mods"
      (Tox.Save.Group.decodeOne? sc (packCustomGroup (modCount := 101) (modBytes := some ⟨Array.replicate (101 * 32) 1⟩))).isNone
  , holds "group rejects short mod bytes"
      (Tox.Save.Group.decodeOne? sc (packCustomGroup (modCount := 1) (modBytes := some ⟨Array.replicate 31 1⟩))).isNone
  , holds "group rejects long mod bytes"
      (Tox.Save.Group.decodeOne? sc (packCustomGroup (modCount := 1) (modBytes := some ⟨Array.replicate 64 1⟩))).isNone
  , holds "group rejects 0 mods with non-empty bytes"
      (Tox.Save.Group.decodeOne? sc (packCustomGroup (modCount := 0) (modBytes := some ⟨Array.replicate 32 1⟩))).isNone
  , holds "group empty array 0x90" (Tox.Save.Group.decodeSection sc (.mk #[0x90]) == {})
  , holds "group preserves unreadable entry between valid ones"
      (decMixed.chats == #[founder, other] && decMixed.unread == #[deepOk] && decMixed.unreadSection.isNone)
  , equal "group mixed re-encode keeps byte size"
      (Tox.Save.Group.encodeSection sc decMixed).size mixed.size
  , holds "group depth 9 entry stored in unreadSection"
      (Tox.Save.Group.decodeSection sc tooDeepSec == { unreadSection := some tooDeepSec })
  , holds "group trailing bytes stored in unreadSection"
      (Tox.Save.Group.decodeSection sc trailingSec == { unreadSection := some trailingSec })
  , holds "group truncated entry stored in unreadSection"
      (Tox.Save.Group.decodeSection sc truncatedSec == { unreadSection := some truncatedSec })
  , holds "group non-array stored in unreadSection"
      (decGarbage == { unreadSection := some (text "groups") })
  , equal "group encodeSection empty" (Tox.Save.Group.encodeSection sc {}) .empty
  , equal "group encodeSection keeps unreadSection when empty"
      (Tox.Save.Group.encodeSection sc decGarbage) (text "groups")
  , equal "group encodeSection writes unread entries and omits unreadSection"
      (Tox.Save.Group.encodeSection sc { unread := #[.mk #[0xc3]], unreadSection := some (text "groups") })
      (.mk #[0x91, 0xc3])
  , equal "group encodeSection omits unreadSection when chats non-empty"
      (Tox.Save.Group.encodeSection sc { chats := #[founder], unreadSection := some (text "groups") }) ef
  , equal "importSaved deduplicates by chatId" imported.chats.size 2
  , equal "importSaved sign handle count" kr.signCount 3
  , equal "importSaved box handle count" kr.boxCount 2
  , holds "exportSaved round-trip keeps first duplicate"
      (exported == { chats := #[founder, other], unread := #[.mk #[0xc3]], unreadSection := some (text "old") })
  , holds "exportSaved deduplicates by chatId" (exportedDup.chats == #[founder, other])
  , holds "exportGroup returns none for dropped selfSign"
      (imported.chats[0]?.bind (Tox.Save.Group.exportGroup sc droppedSelfKr)).isNone
  , holds "exportGroup returns none for dropped chatSign"
      (imported.chats[0]?.bind (Tox.Save.Group.exportGroup sc droppedChatKr)).isNone
  , holds "exportSaved skips entry with dropped selfSign"
      ((Tox.Save.Group.exportSaved sc droppedSelfKr imported).chats == #[other])
  , holds "exportSaved skips entry with dropped chatSign"
      ((Tox.Save.Group.exportSaved sc droppedChatKr imported).chats == #[other])
  , holds "importGroup ignores mismatched chatSeed without adding group key"
      (impBad.chatSign.isNone && krBad.signCount == 1 && krBad.boxCount == 1) ]

private def profileChecks : List Check :=
  let idSec := b32 7
  let idPub := Primitives.publicKey (β := ByteArray) (sc.ofBytes idSec)
  let keysPayload := (nospam 1).data ++ idPub.data ++ idSec.data
  let withSections (secs : List (UInt16 × ByteArray)) : ByteArray :=
    let base := putSec 0x01ce Tox.Save.typeKeys keysPayload fileHeader
    let body := secs.foldl (fun acc (ty, payload) => putSec 0x01ce ty payload acc) base
    putSec 0x01ce Tox.Save.typeEnd .empty body
  let conf : Tox.Conference.SavedConference ByteArray :=
    { id := ⟨.text, b32 19⟩, messageSequence := 100, unreliableSequence := 5, ownNumber := 1
      title := text "room", peers := #[] }
  let grp := mkRawGroup 12 13 true
  let keys (n first : Nat) (role : KeyRole) : Array (PublicKey ByteArray role) :=
    (Array.range n).map fun i => ⟨Fixed.ofConcrete (b32 (first + i).toUInt8)⟩
  let remembering : Tox.Save.RawSavedGroup :=
    { mkRawGroup 14 15 false #[] with
      memory :=
        { invitedBy := (keys 1 40 _)[0]?
          invited := .truncate (keys 3 1 _), accepted := .truncate (keys 1 10 _)
          kicked := .truncate (keys 2 20 _), members := .truncate (keys 3 24 _), uninformed := .truncate (keys 1 30 _)
          observers := text "signed", password := text "typed"
          signatures := .truncate #[⟨b64 50⟩, ⟨b64 51⟩] } }
  let memory := Tox.Save.Group.encodeMemory #[grp, remembering]
  let members := Tox.Save.Group.encodeMembers #[grp, remembering]
  let forgetful : Tox.Save.RawSaved := { chats := #[grp, { remembering with memory := {} }] }
  -- hs-toxcore doesn't write the members.
  let older : Tox.Save.RawSaved := { chats := #[grp, { remembering with memory.members := .empty }] }
  let onlyMembers : Tox.Save.RawSavedGroup :=
    { grp with memory := { members := .truncate (keys 3 24 _) } }
  let full : Tox.Save.Profile :=
    { identitySecret := idSec
      overlay :=
        { nodes := BoundedArray.truncate #[mkNode 1, mkNode 2 true, mkNode 3]
          relays := BoundedArray.truncate #[mkNode 4, mkNode 5 true] }
      rendezvous := { circuitNodes := BoundedArray.truncate #[mkNode 6] }
      messaging :=
        { nospam := nospam 1
          name := text "alice"
          statusMessage := text "testing"
          userStatus := .away
          contacts :=
            #[ { status := .confirmed, key := ⟨Fixed.ofConcrete (b32 20)⟩
                 name := text "bob", statusMessage := text "here"
                 userStatus := .busy, lastSeen := some ⟨1699999999⟩ }
             , { status := .added, key := ⟨Fixed.ofConcrete (b32 21)⟩
                 request := text "hi, it's alice", nospam := nospam 9, lastSeen := none }
             , { status := .requested, key := ⟨Fixed.ofConcrete (b32 22)⟩
                 request := text "ping", nospam := nospam 8, lastSeen := none } ] }
      conference := { chats := #[conf] }
      group := { chats := #[grp, remembering] }
      others := #[(8, text "eight"), (30, text "from the future")] }
  let file := Tox.Save.encode sc full
  let back := Tox.Save.decode? sc file
  let noContacts := Tox.Save.encode sc { full with messaging := { full.messaging with contacts := #[] } }
  let emptyOpt := Tox.Save.encode sc { full with conference := {}, group := {}, others := #[] }
  let noEnd := file.extract 0 (file.size - 8)
  -- Duplicate section 7, section 20, section 100, known types, and typeEnd in `others`.
  let dupFull := Tox.Save.encode sc
    { full with
      group := { full.group with unreadSection := some (text "stale7") }
      conference := { chats := #[conf], unread := some (text "stale20") }
      others :=
        #[ (1, text "k"), (2, text "d"), (3, text "f"), (4, text "n"), (5, text "m"), (6, text "s")
         , (7, text "dup7a"), (7, text "dup7b"), (8, text "eight")
         , (10, text "r"), (11, text "p")
         , (20, text "dup20a"), (20, text "dup20b"), (30, text "from the future")
         , (100, text "dup100"), (255, .empty) ] }
  let dupFallback := Tox.Save.encode sc
    { full with
      group := {}
      conference := {}
      others := #[(7, text "first7"), (7, text "second7"), (30, text "future"), (20, text "first20"), (20, text "second20")] }
  let unreadWithConf := Tox.Save.encode sc
    { full with
      group := { unreadSection := some (text "groups") }
      conference := { chats := #[conf] }
      others := #[(30, text "from the future")] }
  -- Contact edge cases: lastSeen 0 <-> none, status 0 skipped, status 4 confirmed, bad
  -- lengths/status.
  let zeroSeenProfile : Tox.Save.Profile :=
    { full with
      messaging :=
        { full.messaging with
          contacts := #[{ status := .confirmed, key := ⟨Fixed.ofConcrete (b32 25)⟩, lastSeen := some ⟨0⟩ }] } }
  let zeroSeenFile := Tox.Save.encode sc zeroSeenProfile
  let zeroSeenWire := (findSection zeroSeenFile Tox.Save.typeContacts).bind fun bs =>
    (Codec.u64.get bs 2208 2216).map (·.1)
  let rawContacts :=
    mkRawContact 0 30
      ++ mkRawContact 4 31 (nameLen := 200) (userStatus := 9) (lastSeen := 0)
  let decRawContacts := (Tox.Save.decode? sc (withSections [(Tox.Save.typeContacts, rawContacts)])).map
    (·.messaging.contacts)
  -- Oversized node lists: 2085 DHT, 12 relays (first UDP-tagged), 12 circuit nodes.
  let nodeCodec := Wire.codec (β := ByteArray) (α := NodeInfo ByteArray)
  let anyCodec := Wire.codec (β := ByteArray) (α := AnyNode ByteArray)
  let manyDht := (Array.range 2085).foldl (fun acc i => nodeCodec.put (mkNode i) acc) .empty
  let dhtSec := putSec 0x11ce 4 manyDht (Codec.u32le.put 0x0159000d .empty)
  let manyRelays := (Array.range 12).foldl (fun acc i =>
    anyCodec.put (if i == 0 then AnyNode.ofUdp (mkNode i) else AnyNode.ofTcp (mkNode i)) acc) .empty
  let manyCircuits := (Array.range 12).foldl (fun acc i => nodeCodec.put (mkNode i) acc) .empty
  let decOver := Tox.Save.decode? sc (withSections
    [(Tox.Save.typeDht, dhtSec), (Tox.Save.typeTcpRelay, manyRelays), (Tox.Save.typeCircuitNode, manyCircuits)])
  let badDht := Tox.Save.decode? sc (withSections [(Tox.Save.typeDht, .mk #[0, 0, 0, 0])])
  -- Header, keys, cookie, and END errors.
  let badZeroHdr := setByte file 0 1
  let badCookie := putSec 0x01ce 255 .empty (putSec 0x9999 1 keysPayload fileHeader)
  let missingKeys := putSec 0x01ce 255 .empty fileHeader
  let shortKeys := putSec 0x01ce 255 .empty (putSec 0x01ce 1 (keysPayload.extract 0 67) fileHeader)
  let nonEmptyEnd := putSec 0x01ce 255 (.mk #[0]) (putSec 0x01ce 1 keysPayload fileHeader)
  let statusOf (bs : ByteArray) : Option Tox.Messaging.UserStatus :=
    (Tox.Save.decode? sc (withSections [(Tox.Save.typeStatus, bs)])).map (·.messaging.userStatus)
  let name128 : ByteArray := ⟨Array.replicate 128 0x61⟩
  let name129 : ByteArray := ⟨Array.replicate 129 0x61⟩
  let msg1007 : ByteArray := ⟨Array.replicate 1007 0x62⟩
  let msg1008 : ByteArray := ⟨Array.replicate 1008 0x62⟩
  [ equal "header" (file.extract 0 8) (.mk #[0, 0, 0, 0, 0x1f, 0x1b, 0xed, 0x15])
  , equal "first section: 68 bytes of keys" (file.extract 8 16) (.mk #[68, 0, 0, 0, 1, 0, 0xce, 0x01])
  , equal "section write order" (sectionTypes file) #[1, 2, 3, 4, 5, 6, 8, 7, 10, 11, 30, 20, 100, 101, 255]
  , equal "a single group is a profile without anything else"
      ([grp, remembering].map (sectionTypes <| Tox.Save.encodeGroup sc ·)) [#[7, 255], #[7, 100, 101, 255]]
  , holds "groups get their memory back"
      (Tox.Save.Group.decodeMemory memory forgetful == older
        && (Tox.Save.Group.decodeMembers members older).chats == #[grp, remembering])
  , equal "members don't need the other section"
      (sectionTypes (Tox.Save.encodeGroup sc onlyMembers)) #[7, 101, 255]
  , equal "we ignore members that we can't read"
      ([members.extract 0 (members.size - 1), text "garbage", .empty].map fun raw =>
        Tox.Save.Group.decodeMembers raw older == older) [true, true, true]
  , equal "we ignore a memory that we can't read"
      ([memory.extract 0 (memory.size - 1), text "garbage", .empty].map fun raw =>
        Tox.Save.Group.decodeMemory raw forgetful == forgetful) [true, true, true]
  , equal "omits empty sections 7 and 20" (sectionTypes emptyOpt) #[1, 2, 3, 4, 5, 6, 10, 11, 255]
  , equal "written again is the same file" (back.map (Tox.Save.encode sc)) (some file)
  , equal "nospam" (back.map (·.messaging.nospam)) (some full.messaging.nospam)
  , equal "secret key" (back.map (·.identitySecret)) (some full.identitySecret)
  , equal "nodes" (back.map (·.overlay.nodes)) (some full.overlay.nodes)
  , equal "contacts" (back.map (·.messaging.contacts)) (some full.messaging.contacts)
  , equal "name, status message, and status"
      (back.map fun p => (p.messaging.name, p.messaging.statusMessage, p.messaging.userStatus))
      (some (text "alice", text "testing", .away))
  , equal "relays" (back.map (·.overlay.relays)) (some full.overlay.relays)
  , equal "circuit nodes" (back.map (·.rendezvous.circuitNodes)) (some full.rendezvous.circuitNodes)
  , equal "unknown sections kept" (back.map (·.others)) (some full.others)
  , holds "full profile round-trip" (back == some full)
  , equal "a contact takes 2216 bytes" (file.size - noContacts.size) (3 * 2216)
  , equal "strips duplicate 7, 20, 100, 101, known types, and typeEnd"
      (sectionTypes dupFull) #[1, 2, 3, 4, 5, 6, 8, 7, 10, 11, 30, 20, 100, 101, 255]
  , holds "duplicate strip preserves profile sections" (Tox.Save.decode? sc dupFull == some full)
  , equal "empty group and conf take at most one 7 and 20 from others"
      (sectionTypes dupFallback) #[1, 2, 3, 4, 5, 6, 7, 10, 11, 30, 20, 255]
  , equal "fallback picks first section 7 and 20"
      (findSection dupFallback 7, findSection dupFallback 20)
      (some (text "first7"), some (text "first20"))
  , equal "unreadable section 7 and conference order"
      (sectionTypes unreadWithConf) #[1, 2, 3, 4, 5, 6, 7, 10, 11, 30, 20, 255]
  , holds "unreadable section 7 and conference round-trip"
      ((Tox.Save.decode? sc unreadWithConf).map (Tox.Save.encode sc) == some unreadWithConf)
  , equal "lastSeen some 0 encodes as wire 0" zeroSeenWire (some 0)
  , equal "lastSeen wire 0 decodes as none"
      ((Tox.Save.decode? sc zeroSeenFile).bind fun p => p.messaging.contacts[0]?.map (·.lastSeen))
      (some none)
  , equal "raw contact skips status 0 and normalises status 4"
      decRawContacts
      (some #[{ status := .confirmed, key := ⟨Fixed.ofConcrete (b32 31)⟩
                name := .empty, userStatus := .none, lastSeen := none }])
  , holds "rejects contacts size 3"
      (Tox.Save.decode? sc (withSections [(Tox.Save.typeContacts, .mk #[1, 2, 3])])).isNone
  , holds "rejects contacts size 2217"
      (Tox.Save.decode? sc (withSections [(Tox.Save.typeContacts, ⟨Array.replicate 2217 0⟩)])).isNone
  , holds "not a save file" (Tox.Save.decode? sc (text "hello, this is no save file at all")).isNone
  , holds "rejects non-zero leading header word" (Tox.Save.decode? sc badZeroHdr).isNone
  , holds "rejects bad section cookie" (Tox.Save.decode? sc badCookie).isNone
  , holds "rejects missing keys section" (Tox.Save.decode? sc missingKeys).isNone
  , holds "rejects short keys section" (Tox.Save.decode? sc shortKeys).isNone
  , holds "rejects cut-off file" (Tox.Save.decode? sc (file.extract 0 (file.size - 20))).isNone
  , holds "bytes after END are ignored"
      (Tox.Save.decode? sc (file ++ .mk #[0, 0, 0, 0, 0]) == some full)
  , holds "rejects non-empty END section" (Tox.Save.decode? sc nonEmptyEnd).isNone
  , holds "accepts file without END when aligned" (Tox.Save.decode? sc noEnd == some full)
  , holds "rejects file without END with trailing bytes"
      (Tox.Save.decode? sc (noEnd ++ .mk #[0, 0, 0])).isNone
  , holds "rejects mismatched public key" (Tox.Save.decode? sc (setByte file 30 0xff)).isNone
  , holds "rejects mismatched secret key" (Tox.Save.decode? sc (setByte file 60 0xff)).isNone
  , equal "typeStatus 0" (statusOf (.mk #[0])) (some .none)
  , equal "typeStatus 1" (statusOf (.mk #[1])) (some .away)
  , equal "typeStatus 2" (statusOf (.mk #[2])) (some .busy)
  , equal "typeStatus empty defaults to none" (statusOf .empty) (some .none)
  , equal "typeStatus size 2 defaults to none" (statusOf (.mk #[1, 0])) (some .none)
  , equal "typeStatus byte 3 defaults to none" (statusOf (.mk #[3])) (some .none)
  , equal "typeStatus byte 255 defaults to none" (statusOf (.mk #[255])) (some .none)
  , equal "typeName 128 kept"
      ((Tox.Save.decode? sc (withSections [(Tox.Save.typeName, name128)])).map (·.messaging.name))
      (some name128)
  , equal "typeName 129 ignored"
      ((Tox.Save.decode? sc (withSections [(Tox.Save.typeName, name129)])).map (·.messaging.name))
      (some .empty)
  , equal "typeStatusMessage 1007 kept"
      ((Tox.Save.decode? sc (withSections [(Tox.Save.typeStatusMessage, msg1007)])).map
        (·.messaging.statusMessage))
      (some msg1007)
  , equal "typeStatusMessage 1008 ignored"
      ((Tox.Save.decode? sc (withSections [(Tox.Save.typeStatusMessage, msg1008)])).map
        (·.messaging.statusMessage))
      (some .empty)
  , equal "truncates DHT nodes to 2080" (decOver.map (·.overlay.nodes.size)) (some 2080)
  , equal "truncated DHT keeps first and last in order"
      (decOver.map fun p => (p.overlay.nodes.items[0]?, p.overlay.nodes.items[2079]?))
      (some (some (mkNode 0), some (mkNode 2079)))
  , equal "truncates TCP relays to 8"
      (decOver.map (·.overlay.relays.items)) (some ((Array.range 8).map (mkNode ·)))
  , equal "truncates circuit nodes to 8"
      (decOver.map (·.rendezvous.circuitNodes.items)) (some ((Array.range 8).map (mkNode ·)))
  , equal "bad DHT cookie yields empty node list" (badDht.map (·.overlay.nodes.size)) (some 0) ]

def main : IO UInt32 :=
  run (conferenceChecks ++ groupChecks ++ profileChecks)
