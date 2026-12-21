import Test.Check
import Tox.Conference.Wire
import Tox.Crypto.Sodium
import Tox.Group.Types
import Tox.Messaging.Layer
import Tox.Overlay.RelayConnection
import Tox.Overlay.Wire
import Tox.Rendezvous.Circuit
import Tox.Save.Save
import Tox.Session.Channel
import Tox.Session.Cookie
import Tox.Session.Delivery

/-!
Compare our packets with the packets of c-toxcore.

A test between two of our nodes can't notice a wrong packet number, size, or padding,
because both have the same mistake. c-toxcore's own functions made the packets below from
fixed keys, times, and random bytes. We make them again from the same input.
-/

open Tox Tox.Crypto Tox.Framework Tox.Net Tox.Wire Test

abbrev Secret := Sodium.Secret

/-- Name, size, and bytes of each packet from c-toxcore. Above 80 bytes, we only have the
SHA-256 hash. -/
private def packets : List (String × Nat × String) := [
  ("nodes", 180, "f764a1c185c9836a962272b9916eeb716fcb4304a107b4fd70799ef896732e2f"),
  ("ping request", 82, "430f80b196952c15782161a870979b6ab7b2ab52a6fee64a1d50cb4ba88e7be4"),
  ("ping response", 82, "b0bf71f400733f29d75480eefdc33fdb984d1edff3fed25cd68ba21dece64c53"),
  ("nodes request", 113, "c2319ce9f0209b482fb58821ee6fd81f3d63395ca00e100dcc73e3db3b60b6a3"),
  ("nodes response", 121, "b7c6188da77fb57e36f7924b82e42fc22b9a471b90bd3d364531026a62c04819"),
  ("NAT ping", 115, "cc3e7ac870b206d5acc07ce58f4c5d53d686845be70a75606458ad392e599dee"),
  ("cookie request", 145, "446690f4a9407e524fd091c61c950a50c19d7032177958bba3d088645e2ac8bd"),
  ("cookie response", 161, "8f4324811d9f2bed5e3813748c714db95fcf12b41a66728d516a6eb9fcdde70b"),
  ("handshake", 385, "1c514c49b19a405871e3a38200b217e3d74f0efcf9135b615c6400428a464852"),
  ("handshake back", 385, "70c0db3b4fcc4c2c2f5584eaa4576adf1c864091c5bfc8f7fc9f4c0525cb063f"),
  ("first request", 32, "1b4242378f1d3375e79483be021fd25db1734ae36ad026d0f29db2e130b37c6f"),
  ("data", 40, "1b43431fd99a242da775f0682f1e452ff8ff89347eb13cc86d4353b5dcd8dc3bed13a37fc761b91c"),
  ("most data", 1400, "d37b811ec77d05b7568e337b82c5978b8fcf5c92cbcb2ad9f13a607eac6dabe3"),
  ("missing packets", 8, "010103010029002d"),
  ("announce request", 177, "16feed4e34abad7d8645a76d66d4625e7c1e8d79f1569833a6001665f8c40f88"),
  ("onion", 403, "ddd7944044f03fcf179d1f983f701d429c65e0c4ad3a469cf853c4f7e8fd9f26"),
  ("data request", 111, "601006226a17493c5e702f9a83c3cef5b1358597e0427f8952600cc4ac0ed373"),
  ("relay handshake", 128, "34ff66d8b386f08217e480491d3b1b1f4d40bbb53f45ad67d4651befd92b884d"),
  ("moderators", 34, "0001ed4928c628d1c2c6eae90338905995612959273a5c63f93636c14614ac8737d1"),
  ("settings", 256, "0d321a49f73e68b4af4ae0a23505ac1fc9f87ca0fb9021041c924ea04bbc8e5f"),
  ("topic", 109, "f6976ab727e2df60dec876a314176267526a9a54f82a766ece28a2c362be2dc5"),
  ("sanctions", 273, "b823991fec0a05d29e593c44cba0a07f9fcd20b4ff5104ec4349ba69044a4b3a"),
  ("peer info", 131, "02266c5426b7964a5b414976cdc6b88e63c32f2849d95e8168b7e4de8b1e0665"),
  ("group handshake", 211, "543ddd4ee6a80a4fb54af90cf829a44b169fe0e59dd4d973382b3a02edccdc43"),
  ("reliable 0", 86, "66c09e67233a6a13f1f9b1807ebf06506c1978fb4daada92169419767cdd6618"),
  ("reliable 1", 86, "88e0a79b2f13a1a3eefa47624d6dfab4e6db80b7488b02bd7b1584179c4fff3c"),
  ("reliable 7", 94, "3a5a88117f36f58395ef37c4188da69b231a954c67f5064c06c97470d869ca97"),
  ("reliable 490", 574, "306307f00d6b19ce2df5bc80c22017176ca41ead1e543fc2471e60cf2dce0c9a"),
  ("reliable 491", 574, "c6fdd5da2205ec7a5819c083f2d4b7ea6325d1bb4cbc334676ee9d1d1699df09"),
  ("reliable 500", 582, "8fbb95a8d8ae00f49b2d7a46314f429f8ddb76890dfafdc1cdb4a603c65fb55c"),
  ("unreliable 0", 79, "5c60346e7c911a5f6ba154129174cafe75b294ac3bbd5549632f48cec6266f84"
    ++ "10424242424242424242424242424242424242424242424242535180ac6cc8a3e1b4beeb0b1e05a0"
    ++ "6d0d73ee8c7edb"),
  ("unreliable 1", 79, "5c60346e7c911a5f6ba154129174cafe75b294ac3bbd5549632f48cec6266f84"
    ++ "10424242424242424242424242424242424242424242424242d519747785f6fe437ff412ddb7b674"
    ++ "470d73ee8c7fda"),
  ("unreliable 7", 87, "98350f447c005d377eac27f4bb25ce11fa26fd1d1149677b7d83c41939dd1848"),
  ("unreliable 490", 567, "620e7dab57b5640a23cb45152740f68053986757ec8f18c05368c9ed1042799c"),
  ("unreliable 491", 567, "bb662f47581a4b2c8bc69606e53a81c716fc89163aeeffcb14c51570487cf95e"),
  ("unreliable 500", 575, "851f7a5f51837fedf83dd5b3fc9b844af4506e335282d988378755d74a29eaf2"),
  ("group probe", 160, "4d58a11cd96604734f2cbf387c00ba533e446f72eb1e8fd9e96df1974c4e7db9"),
  ("group announce", 80, "edd03cade80d29de6ea313a74ab369f4732ecb36649066b78b5b2dd664cb0417"
    ++ "010102c633640782a582c63364070d3d" ++ String.ofList (List.replicate 64 '6')) ]

private def filled (n : Nat) (byte : UInt8) : Bytes n :=
  ⟨⟨Array.replicate n byte⟩, by simp [ByteArray.size]⟩

/-- libsodium with a random generator that always returns `byte`. -/
@[instance_reducible]
private def withRandom (byte : UInt8) : Primitives ByteArray Secret :=
  { Sodium.inst with
    drawSecret := fun _ _ => Sodium.Secret.ofBytes (filled 32 byte)
    randomNonce := fun _ _ => Fixed.ofConcrete (filled 24 byte)
    drawBytes := fun _ _ n => filled n byte
    drawU64 := fun _ _ => (List.range 8).foldl (fun x _ => x <<< 8 ||| byte.toUInt64) 0 }

private instance : Primitives ByteArray Secret := withRandom 0x42

private def entropy : Entropy ByteArray Secret := Sodium.entropyOfSeed (filled 32 0)

private def show? (bytes : Option ByteArray) : Option (Nat × String) :=
  bytes.map fun bytes =>
    let shown := if bytes.size > 80 then (sha256 (σ := Secret) bytes).bytes.data else bytes
    (bytes.size, (repr shown).pretty)

/-- Compare our `bytes` with the packet of c-toxcore. -/
private def same (name : String) (bytes : Option ByteArray) : Check :=
  equal s!"{name} like c-toxcore" (show? bytes) (packets.lookup name)

private def key (n : UInt8) : SecretKey Secret role := Sodium.secretOfBytes (filled 32 n)

private def pub (n : UInt8) : PublicKey ByteArray role := (key n : SecretKey Secret role).publicKey

/-- Shared key of our secret key `ours` and the public key of `theirs`. -/
private def agree (role peerRole : KeyRole) (ours theirs : UInt8) : Option (SharedKey Secret) :=
  (key ours : SecretKey Secret role).shared (pub (role := peerRole) theirs)

private def v4 (last : UInt8) (port : UInt16) : SocketAddr :=
  ⟨.v4 ⟨⟨#[198, 51, 100, last]⟩, rfl⟩, port⟩

private def v6 (last : UInt8) (port : UInt16) : SocketAddr :=
  ⟨.v6 ⟨⟨#[0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, last]⟩, rfl⟩, port⟩

private def hello : ByteArray := "hello".toUTF8

section Node

open Tox.Overlay Tox.Session Tox.Rendezvous

private def us : UInt8 := 0x12
private def them : UInt8 := 0x22

private def dhtPackets : List Check :=
  let shared? := agree .node .node us them
  let dht {α s} [Wire ByteArray α s] (packet : Envelope ByteArray α → DhtPacket ByteArray)
      (value : α) : Option ByteArray := do
    let (nonce, payload, _) := (← shared?).sealFresh value entropy
    some (Wire.encode (packet ⟨pub us, nonce, payload⟩))
  let nodes : List (AnyNode ByteArray) :=
    [⟨.udp, v4 1 33445, pub 1⟩, ⟨.udp, v6 2 33446, pub 2⟩, ⟨.tcp, v4 3 3389, pub 3⟩,
      ⟨.tcp, v6 4 443, pub 4⟩]
  -- Request IDs come from the ping array in c-toxcore.
  let sentId : RequestId := ⟨0x0042424242424242⟩
  let id : RequestId := ⟨0x0102030405060708⟩
  let natPing : Option ByteArray := do
    let body : RequestBody ByteArray := natPingBody 0 id.value
    let (nonce, payload, _) := (← shared?).sealFresh body entropy
    some (Wire.encode (DhtPacket.request ⟨pub them, pub us, nonce, payload⟩))
  let nodeBytes := nodes.foldl (init := ByteArray.empty) fun bytes node =>
    bytes ++ Wire.encode node
  [ same "nodes" nodeBytes
  , same "ping request" (dht .pingRequest (PingRequest.mk sentId))
  , same "ping response" (dht .pingResponse (PingResponse.mk id))
  , same "nodes request" (dht .nodesRequest (NodesRequest.mk (pub 5) sentId))
  , same "nodes response"
      (dht .nodesResponse (NodesResponse.mk (.truncate #[⟨v4 1 33445, pub 1⟩]) id))
  , same "NAT ping" natPing ]

/-- One side of a session. -/
private structure Side where
  identity : UInt8
  node : UInt8
  jar : CookieJar Secret
  session : UInt8

private def now : Time := .ofSeconds 0x10101010000

private def alice : Side := ⟨0x11, us, ⟨⟨(key 0x13 : SecretKey Secret .node).secret⟩⟩, 0x42⟩
private def bob : Side := ⟨0x21, them, ⟨⟨(key 0x23 : SecretKey Secret .node).secret⟩⟩, 0x43⟩

private def bytesOf (packet : SessionPacket ByteArray) : ByteArray := Wire.encode packet

/-- Sessions start with a random nonce. -/
private def nonceSeed (side : Side) : NonceSeed ByteArray :=
  letI := withRandom side.session
  entropy.nonceSeed.1

private def makeHandshake (side peer : Side) (cookie : Cookie ByteArray) :
    Option (Session.Handshake ByteArray) :=
  letI := withRandom side.session
  (makeHandshakeWith side.jar now (key side.identity) cookie (nonceSeed side).base
    (pub side.session) (pub peer.identity) (pub peer.node) entropy).1

private def sessionPackets : List Check := Id.run do
  let shared? := agree .node .node us them
  let request? : Option (CookieRequest ByteArray) := shared?.map fun shared =>
    let contents := CookieRequestContents.mk (pub alice.identity) 0x4242424242424242
    let (nonce, payload, _) := shared.sealFresh contents entropy
    ⟨pub us, nonce, payload⟩
  let response? : Option (CookieResponse ByteArray) := request?.bind fun request =>
    letI := withRandom bob.session
    (bob.jar.answerWith now (key bob.node) (pub bob.identity) request entropy).1
  let handshake? : Option (Session.Handshake ByteArray) := do
    let response ← response?
    makeHandshake alice bob (← response.payload.open (← shared?) response.nonce).cookie
  let back? : Option (Session.Handshake ByteArray) := do
    let opened ← openHandshakeWith bob.jar (key bob.identity) now (← handshake?)
    makeHandshake bob alice opened.cookie
  let channel (side peer : Side) : Option (Channel ByteArray Secret) := do
    let shared ← agree .session .session side.session peer.session
    some (.startClassic shared (nonceSeed side) (nonceSeed peer).base)
  let dataType : UInt8 := 0x40
  let first? : Option ByteArray := do
    let (packet, _) ← (← channel alice bob).seal 0 0 dataRequest ByteArray.empty
    some (bytesOf (.data packet))
  let data? := (channel bob alice).bind fun c => c.seal 0 0 dataType hello
  let most? : Option ByteArray := do
    let payload := ⟨Array.replicate (maxCryptoData - 1) dataType⟩
    let (packet, _) ← (← data?).2.seal 0 1 dataType payload
    some (bytesOf (.data packet))
  -- Packets 0, 3, 4, 300, and 600 of 700 are missing.
  let missing : List Nat := [0, 3, 4, 300, 600]
  let mut window : SeqWindow Unit := .empty 0
  for i in [0:700] do
    unless missing.contains i do window := (window.insert i.toUInt32 ()).getD window
  return [
      same "cookie request" (request?.map (bytesOf ∘ .cookieRequest))
    , same "cookie response" (response?.map (bytesOf ∘ .cookieResponse))
    , same "handshake" (handshake?.map (bytesOf ∘ .handshake))
    , same "handshake back" (back?.map (bytesOf ∘ .handshake))
    , same "first request" first?
    , same "data" (data?.map fun (packet, _) => bytesOf (.data packet))
    , same "most data" most?
    , same "missing packets" (ByteArray.empty.push dataRequest ++ Delivery.requestPayload window) ]

/-- Fake overlay that keeps all datagrams. -/
private def keepDatagrams {γ : Type} (op : NetOp ByteArray γ) (sent : List ByteArray)
    (ctx : StepCtx ByteArray Secret) : γ × List ByteArray × StepCtx ByteArray Secret :=
  match op with
  | .sendDatagram _ data => (true, data :: sent, ctx)
  | .addSharedRelay _ | .askNode .. => ((), sent, ctx)
  | .sharedRelays | .closeNodes _ | .randomNodes | .setOnionRelaysWanted _ => (#[], sent, ctx)
  | .lanAddrs => (#[], sent, ctx)
  | .selfAddr => (none, sent, ctx)
  | .dhtReach => ({}, sent, ctx)
  | .nodeId => (pub us, sent, ctx)
  | .closest .. => (.empty, sent, ctx)
  | .routeDhtRequest .. => (0, sent, ctx)
  | .sendOnion .. => (true, sent, ctx)

private def context (secret : UInt8) : BoxHandle .node × StepCtx ByteArray Secret :=
  let (handle, _, keys) := (KeyRing.empty (β := ByteArray)).insertBox .node (key secret)
  (handle, { clock := ⟨now, .ofSeconds 0⟩, entropy, keys })

private def onionPackets : List Check := Id.run do
  let announce? : Option (OnionQuery ByteArray) := do
    let shared ← agree .identity .node alice.identity them
    let query : AnnounceQuery ByteArray :=
      { cookie := ⟨Fixed.ofConcrete (filled 32 0x77)⟩, search := pub alice.identity
        dataKey := pub 0x34, transactionId := 0x0102030405060708 }
    let (nonce, payload, _) := shared.sealFresh query entropy
    some (.announce .old ⟨nonce, pub alice.identity, payload⟩)
  let onion? : Option ByteArray := do
    let hop (addr : SocketAddr) (node temporary : UInt8) :
        Option (CircuitHop ByteArray Secret) := do
      some ⟨addr, pub node, ← agree .onion .node temporary node, pub temporary⟩
    let circuit : Circuit ByteArray Secret :=
      { first := .node ⟨v4 1 33445, pub 1⟩, b := ← hop (v4 2 33446) 2 0x32
        c := ← hop (v6 3 33447) 3 0x33, number := 0, created := now, lastSuccess := now
        lastUsed := now, uses := 0 }
    let (handle, ctx) := context 0x31
    let send : Handler ByteArray Secret (netInterface ByteArray) Empty Unit (Option Nat) :=
      sendQueryOnCircuit handle (pub 0x31) circuit (v4 9 33445) (← announce?)
    (send.run keepDatagrams () [] ctx).2.2.1.head?
  let dataRequest? : Option ByteArray := do
    let shared ← agree .onion .data 0x42 0x35
    let (nonce, _) := entropy.nonce
    let payload := Primitives.seal shared.secret nonce.bytes ("\x40".toUTF8 ++ hello)
    some (Wire.encode (OnionQuery.data ⟨pub bob.identity, nonce, pub 0x42, payload⟩))
  let relayHandshake? : Option ByteArray :=
    let (handle, ctx) := context us
    let start := RelayConnection.start handle (pub us) ⟨v4 1 33445, pub them⟩
    (start.run (fun (op : Empty) => nomatch op) () () ctx).1.map (·.2)
  return [
      same "announce request" (announce?.map Wire.encode)
    , same "onion" onion?
    , same "data request" dataRequest?
    , same "relay handshake" relayHandshake? ]

end Node

section Group

open Tox.Group

private def signKey (role : SignRole) (seed : UInt8) : SignSecretKey Secret role :=
  ⟨Sodium.Secret.ofBytes (filled 32 seed)⟩

private def boxKey (role : SignRole) (seed : UInt8) : SecretKey Secret role.toKeyRole :=
  (signKey role seed).boxKey (β := ByteArray)

private def keyPair (role : SignRole) (seed : UInt8) : KeyPairPub ByteArray role :=
  ⟨(boxKey role seed).publicKey, (signKey role seed).publicKey⟩

private def member : UInt8 → MemberKey ByteArray := keyPair .member

private def founder : UInt8 := 2
private def moderator : UInt8 := 3
private def observer : UInt8 := 4

private def founderSigns (bytes : ByteArray) : Signature ByteArray :=
  (signKey .member founder).sign bytes

private def moderation? : Option (Moderation ByteArray) :=
  let signer := (member founder).signing
  let time : UInt64 := 1700000000
  let target := (member observer).encryption
  let signature := founderSigns (Sanction.signedBytes signer time target)
  -- This makes version 5 of the list.
  let old : Credentials ByteArray := ⟨4, .zero, 0, signer, founderSigns .empty⟩
  let unsigned : Moderation ByteArray :=
    { founder := some signer, moderators := .truncate #[(member moderator).signing]
      sanctions := .truncate #[⟨signer, time, target, signature⟩], credentials := some old }
  Id.run (unsigned.sign (M := Id) signer fun bytes => some (founderSigns bytes))

private def groupState : List Check := Id.run do
  let some moderation := moderation? | return [holds "moderation" false]
  let settings : SharedState ByteArray :=
    { version := 3, founder := member founder, maxPeers := 100, name := "Lab".toUTF8
      privacy := .closed, password := "secret".toUTF8, modListHash := moderation.moderatorsHash
      topicLock := 7, voice := .moderators }
  let topic : TopicInfo ByteArray :=
    { version := 5, checksum := topicChecksum (β := ByteArray) "Plans".toUTF8
      topic := "Plans".toUTF8, setter := (member founder).signing }
  let keys : KeyRing ByteArray Secret := .empty
  let (selfSign, selfBox, _) := keys.importMemberKey (signKey .member founder)
  let chat : Chat ByteArray Secret :=
    { cfg := {}, chatKey := keyPair .group 9, selfKey := member founder, selfSign, selfBox
      nonceKey := ⟨(key (role := .session) 1).secret⟩
      nick := .empty, role := .founder, moderation, nextLoadPeers := .at now
      aloneUntil := now }
  let peer (seed : UInt8) (role : Role) : Peer ByteArray Secret :=
    { key := (member seed).encryption, mode := .active, session := key 1, confirmed := true, role
      nextRelayShare := now, nextHandshake := now, lastReceived := now, nextPing := now
      lastKeyRotation := now, closer := false }
  let checksums : Option (UInt16 × UInt16) := do
    let chat ← chat.insertPeer (peer moderator .moderator)
    let chat ← chat.insertPeer (peer observer .observer)
    some (chat.peersChecksum, chat.pingRoles)
  let signedSettings :=
    SignedShared.ofCanonical settings ((signKey .group 9).sign (Wire.encode settings))
  let signedTopic := SignedTopic.ofCanonical topic (founderSigns (Wire.encode topic))
  let probe : Option ByteArray := do
    let (chatId, salt) := ((keyPair .group 9).signing, Fixed.ofConcrete (filled 32 0x42))
    let contents := probeContents chatId salt ⟨Fixed.ofConcrete (filled 32 0x55)⟩
    let sig := (signKey .member observer).sign contents
    let proof ← Fixed.of?
      (maskProbe chatId salt ((member observer).signing.bytes.data ++ sig.bytes.data))
    let packet : ByteArray := Wire.encode (ContactPacket.probe salt (probeDigest chatId salt) proof)
    -- The first two bytes name the kind of packet.
    some (packet.extract 2 packet.size)
  return [
      same "moderators" (some (modListCodec.encode moderation.moderators))
    , same "settings" (some (SignedShared.codec.encode signedSettings))
    , same "topic" (some (SignedTopic.codec.encode signedTopic))
    , same "sanctions" (moderation.credentials.map fun credentials =>
        SanctionList.packetCodec.encode ⟨moderation.sanctions, credentials⟩)
    , same "peer info" (some (Wire.encode (PeerInfo.mk "Alice".toUTF8 .busy)))
    , same "group announce" (some (GroupAnnounce.codec.encode
        ⟨(member observer).encryption, some (v4 7 33445), some relay⟩))
    , same "group probe" probe
    , equal "checksums in a ping" checksums (some (11736, 35450)) ]
where
  relay : AnyNode ByteArray := ⟨.tcp, v4 7 3389, ⟨Fixed.ofConcrete (filled 32 0x66)⟩⟩

private def groupPackets : List Check := Id.run do
  let sender := (member founder).encryption
  let target := (member moderator).encryption
  let some shared := (boxKey .member founder).shared target | return [holds "group key" false]
  let handshake : Group.Handshake ByteArray :=
    { response := false, session := ⟨Fixed.ofConcrete (filled 32 0x55)⟩
      sig := (member founder).signing, request := requestInvite, join := joinPrivate
      relay := some groupState.relay }
  let (nonce, payload, _) := shared.sealFresh handshake entropy
  -- The padding changes at these sizes.
  let data (size : Nat) (type : UInt8) (number : Option UInt64) : ByteArray :=
    let bytes : ByteArray := ⟨(Array.range size).map (·.toUInt8)⟩
    let cipher := Primitives.seal shared.secret nonce.bytes (Plain.encode ⟨type, number, bytes⟩)
    Wire.encode (Packet.data number.isSome sender nonce cipher)
  let sizes := [0, 1, 7, 490, 491, 500]
  return [same "group handshake"
        (some (Wire.encode (Packet.handshake sender target nonce payload.cipher)))]
    ++ sizes.map (fun n => same s!"reliable {n}" (some (data n dataBroadcast (some 7))))
    ++ sizes.map (fun n => same s!"unreliable {n}" (some (data n unreliablePing none)))

end Group

section Numbers

/-- Compare our numbers with the numbers of c-toxcore's own definitions. -/
private def sameNumbers [BEq α] [Repr α] (name : String) (ours theirs : List α) : Check :=
  equal s!"{name} like c-toxcore" ours theirs

open PacketType in
private def packetNumbers : List Check :=
  let relayPackets : List (RelayPacket ByteArray .node) :=
    [.connectionRequest (pub 1), .connectionResponse 0 (pub 1), .connected 0, .disconnected 0,
      .ping 0, .pong 0, .oobSend (pub 1) hello, .oobReceive (pub 1) hello,
      .onionRequest .zero hello, .onionResponse hello, .data firstConnectionId hello]
  let relayNumbers := relayPackets.map fun packet => (Wire.encode packet : ByteArray)[0]?
  [ sameNumbers "datagrams"
      [pingRequest, pingResponse, nodesRequest, nodesResponse, cookieRequest, cookieResponse,
        cryptoHandshake, cryptoData, dhtRequest, localDiscovery, groupHandshake, groupReliable,
        groupUnreliable, onionSend0, onionSend1, onionSend2, announceRequestOld,
        announceResponseOld, onionDataRequest, onionDataResponse, announceRequest,
        announceResponse, onionRecv3, onionRecv2, onionRecv1, bootstrapInfo]
      [0, 1, 2, 4, 24, 25, 26, 27, 32, 33, 90, 91, 92, 128, 129, 130, 131, 132, 133, 134, 135, 136,
        140, 141, 142, 240]
  , sameNumbers "requests" [innerContactRequest, innerNodeIdAnnounce, innerNatPing] [32, 156, 254]
  , sameNumbers "relay packets" relayNumbers
      [some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8, some 9, some 16] ]

open Tox.Session Tox.Messaging in
private def contactNumbers : List Check :=
  let control (control : FileControl) : Option UInt8 :=
    (FileControlPacket.codec.encode ⟨true, 0, control⟩ : ByteArray)[2]?
  [ sameNumbers "session packets"
      [dataRequest, dataClose, dataAlive, dataShareRelays, dataContactRequest] [1, 2, 16, 17, 18]
  , sameNumbers "contact packets"
      [dataOnline, dataOffline, dataName, dataStatusMessage, dataUserStatus, dataTyping,
        dataMessage, dataAction, dataFileOffer, dataFileControl, dataFileData,
        ContactPacketType.group.wireId]
      [24, 25, 48, 49, 50, 51, 64, 65, 80, 81, 82, 95]
  , sameNumbers "statuses" ([.none, .away, .busy].map UserStatus.toUInt8) [0, 1, 2]
  , sameNumbers "file controls"
      ([.accept, .pause, .cancel, .seek 0].map control) [some 0, some 1, some 2, some 3] ]

open Tox.Conference in
private def conferenceNumbers : List Check :=
  [ sameNumbers "conference packets"
      [dataInvite, dataOnline, dataDirect, dataMessage, dataRejoin, dataUnreliable]
      [96, 97, 98, 99, 100, 199]
  , sameNumbers "conference invites" [inviteNew, inviteAccept, inviteMember] [0, 1, 2]
  , sameNumbers "conference peers"
      [directIntroduced, directPeerQuery, directPeerResponse, directTitle] [1, 8, 9, 10]
  , sameNumbers "conference messages"
      [messagePing, messageNewPeer, messagePeerLeave, messagePeerOffline, messageName,
        messageTitle, messageText, messageAction]
      [0, 16, 17, 18, 48, 49, 64, 65] ]

open Tox.Group in
private def groupNumbers : List Check :=
  [ sameNumbers "group packets"
      [unreliablePing, unreliableAck, unreliableReject, dataCustomPrivate, dataFragment,
        dataKeyRotation, dataRelays, dataCustom, dataBroadcast, dataPeerInfoRequest,
        dataPeerInfoResponse, dataInviteRequest, dataInviteResponse, dataSyncRequest,
        dataSyncResponse, dataTopic, dataSharedState, dataModList, dataSanctions, contactInvite,
        dataHandshakeAck]
      [1, 2, 3, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253,
        254, 255]
  , sameNumbers "group broadcasts"
      [castStatus, castNick, castMessage, castAction, castPrivate, castExit, castKick,
        castSetModerator, castSetObserver]
      [0, 1, 2, 3, 4, 5, 6, 7, 8]
  , sameNumbers "group invites"
      [inviteNew, inviteAccepted, inviteConfirmed, inviteProbe, inviteProbeResponse]
      [0, 1, 2, 3, 4]
  , sameNumbers "group handshakes" [requestInvite, requestPeerInfo, joinPublic, joinPrivate]
      [0, 1, 0, 1]
  , sameNumbers "sync flags" [syncPeers, syncTopic, syncState] [1, 2, 4]
  , sameNumbers "group settings"
      ([.open_, .closed].map Privacy.toUInt8 ++ [.all, .moderators, .founder].map Voice.toUInt8
        ++ [.founder, .moderator, .user, .observer].map Role.toUInt8
        ++ [.online, .away, .busy].map Status.toUInt8
        ++ [.full, .password, .failed].map RejectReason.toUInt8)
      [0, 1, 0, 1, 2, 0, 1, 2, 3, 0, 1, 2, 0, 1, 2]
  , sameNumbers "group sizes"
      [maxName, maxNick, maxPassword, maxTopic, maxPartMessage, maxMessage, maxCustom, chunkSize,
        maxIncomingChunk, maxDataSize, maxModerators, maxSanctions, deliveryWindow]
      [48, 128, 32, 512, 128, 1372, 1373, 500, 1372, 50000, 100, 30, 2048] ]

private def otherNumbers : List Check :=
  [ sameNumbers "sizes"
      [Session.maxCryptoPacket, Session.maxCryptoData, Session.windowCapacity,
        Messaging.maxNameLength, Messaging.maxStatusMessageLength, maxSentNodes, maxSentAnnounces,
        maxPublicAnnounceSize, maxOnionPacket, Overlay.maxRequestLocal, maxRelayPacket, maxOobData]
      [1400, 1373, 32768, 128, 1007, 4, 4, 136, 1400, 1024, 2048, 1024]
  , sameNumbers "save sections"
      [Save.typeKeys, Save.typeDht, Save.typeContacts, Save.typeName, Save.typeStatusMessage,
        Save.typeStatus, Save.typeGroups, Save.typeTcpRelay, Save.typeCircuitNode,
        Save.typeConferences, Save.typeEnd]
      [1, 2, 3, 4, 5, 6, 7, 10, 11, 20, 255] ]

end Numbers

def main : IO UInt32 :=
  run (dhtPackets ++ sessionPackets ++ onionPackets ++ groupState ++ groupPackets
    ++ packetNumbers ++ contactNumbers ++ conferenceNumbers ++ groupNumbers ++ otherNumbers)
