import Test.Check
import Test.FakeCrypto
import Tox.Crypto.Sodium
import Tox.Session.Noise

/-! Unit tests for stateless cookies, `0x18`..`0x1c` handshakes, reflection
guards, nonce arithmetic, and libsodium SHA-512 and Noise IK checks. -/

open Tox Tox.Crypto Tox.Framework Tox.Session Test

namespace CookieTest

section Fake

open scoped Test.FakeCrypto

abbrev Sec := Test.FakeCrypto.Secret

private def seed (n : UInt8) : Entropy ByteArray Sec :=
  Test.FakeCrypto.entropyOfSeed ⟨⟨Array.replicate 32 n⟩, by simp [ByteArray.size]⟩

private def start : Time := Time.ofMillis 1_700_000_000_000

private def after (ms : Nat) : Time := start + Duration.millis ms

private structure Actor where
  identity : SecretKey Sec .identity
  dht : SecretKey Sec .node
  session : SecretKey Sec .session
  jar : CookieJar Sec

private def makeActor (n : UInt8) : Actor :=
  let e := seed n
  let (identity, e) := e.secretKey (role := .identity)
  let (dht, e) := e.secretKey (role := .node)
  let (session, e) := e.secretKey (role := .session)
  let (jarKey, _) := e.sharedKey
  ⟨identity, dht, session, ⟨jarKey⟩⟩

private def alice : Actor := makeActor 1
private def bob : Actor := makeActor 2

private def packets : Codec ByteArray .toEnd (SessionPacket ByteArray) := Wire.codec

private def makeRequest (claimed : PublicKey ByteArray .identity) (echo : UInt64) :
    Option (CookieRequest ByteArray × SharedKey Sec) := do
  let shared ← alice.dht.shared (bob.dht.publicKey (β := ByteArray))
  let (nonce, payload, _) := shared.sealFresh (CookieRequestContents.mk claimed echo) (seed 9)
  some (⟨alice.dht.publicKey, nonce, payload⟩, shared)

/-- Request a cookie from Bob as Alice at `now`. Returns the cookie, echo, and
wire sizes. -/
private def cookieFrom (now : Time) : Option (Cookie ByteArray × UInt64 × Nat × Nat) := do
  let (request, shared) ← makeRequest alice.identity.publicKey 77
  let wire := packets.encode (.cookieRequest request)
  let .cookieRequest request ← packets.decode wire | none
  let (response?, _) :=
    bob.jar.answerWith now bob.dht bob.identity.publicKey request (seed 10)
  let response ← response?
  let back := packets.encode (.cookieResponse response)
  let .cookieResponse response ← packets.decode back | none
  let answer ← response.payload.open shared response.nonce
  some (answer.cookie, answer.echo, wire.size, back.size)

/-- Send a handshake from Alice to Bob using a cookie issued at `start` and open
it at `now`. -/
private def handshake (now : Time)
    (change : Handshake ByteArray → Handshake ByteArray := id) :
    Option (Opened ByteArray × Nat) := do
  let (cookie, _, _, _) ← cookieFrom start
  let baseNonce := (seed 11).nonce.1
  let (made?, _) := makeHandshakeWith alice.jar start alice.identity cookie baseNonce
    alice.session.publicKey bob.identity.publicKey bob.dht.publicKey (seed 12)
  let wire := packets.encode (.handshake (change (← made?)))
  let .handshake received ← packets.decode wire | none
  let opened ← openHandshakeWith bob.jar bob.identity now received
  some (opened, wire.size)

private def makeCtx (now : Time) (kr : KeyRing ByteArray Sec) (s : UInt8) :
    StepCtx ByteArray Sec :=
  { clock := ⟨now, UnixTime.ofSeconds 1_700_000_000⟩
    entropy := seed s
    keys := kr }

private def runPureHandler (ctx : StepCtx ByteArray Sec)
    (h : Handler ByteArray Sec Interface.empty Empty Unit α) : α :=
  (Program.runPure (h ()) ctx).1.1

private def runPureWithIndex (ctx : StepCtx ByteArray Sec)
    (h : Handler ByteArray Sec Interface.empty Empty Unit α) : α × Nat :=
  let ((a, _), ctx', _) := Program.runPure (h ()) ctx
  (a, ctx'.entropy.index)

private def parityChecks : List Check :=
  let kr : KeyRing ByteArray Sec := .empty
  let (aId, aIdPub, kr) := kr.insertBox .identity alice.identity
  let (bId, bIdPub, kr) := kr.insertBox .identity bob.identity
  let (bNode, bDhtPub, kr) := kr.insertBox .node bob.dht
  let ctx := makeCtx start kr 40
  let e0 := ctx.entropy
  let (mkP, mkE) := alice.jar.makeWith start bIdPub bDhtPub e0
  let (mkM, mkIdx) := runPureWithIndex ctx (alice.jar.make bIdPub bDhtPub)
  let ansOk :=
    match makeRequest aIdPub 123 with
    | none => false
    | some (req, _) =>
      let (rP, eP) := bob.jar.answerWith start bob.dht bIdPub req e0
      let (rM, idxM) := runPureWithIndex ctx (bob.jar.answer bNode bIdPub req)
      rP == rM && eP.index == idxM
  let bobCookie := (bob.jar.makeWith start aIdPub alice.dht.publicKey (seed 41)).1
  let baseNonce := (seed 42).nonce.1
  let (hsOk, openOk, zeroOk) :=
    match bobCookie with
    | none => (false, false, false)
    | some c =>
      let (hP, eP) := makeHandshakeWith alice.jar start alice.identity c baseNonce
        alice.session.publicKey bIdPub bDhtPub e0
      let (hM, idxM) := runPureWithIndex ctx (makeHandshake alice.jar aId aIdPub c baseNonce
        alice.session.publicKey bIdPub bDhtPub)
      let oOk :=
        match hP with
        | none => false
        | some hs =>
          let oP := openHandshakeWith bob.jar bob.identity start hs
          let (oM, oIdx) := runPureWithIndex ctx (openHandshake bob.jar bId bIdPub hs)
          oP == oM && oIdx == e0.index
      let zeroPeer : PublicKey ByteArray .identity := PublicKey.zero .identity
      let (zP, zE) := makeHandshakeWith alice.jar start alice.identity c baseNonce
        alice.session.publicKey zeroPeer bDhtPub e0
      let (zM, zIdx) := runPureWithIndex ctx (makeHandshake alice.jar aId aIdPub c baseNonce
        alice.session.publicKey zeroPeer bDhtPub)
      ( hP == hM && eP.index == idxM
      , oOk
      , zP.isNone && zM.isNone && zE.index == zIdx && zIdx == e0.index + 1 )
  [ equal "make matches makeWith and entropy" (mkP == mkM, mkE.index == mkIdx) (true, true)
  , equal "answer matches answerWith and entropy" ansOk true
  , equal "makeHandshake matches makeHandshakeWith and entropy" hsOk true
  , equal "openHandshake matches openHandshakeWith" openOk true
  , equal "makeHandshake matches makeHandshakeWith on failed DH" zeroOk true ]

private def monadicChecks : Bool × Bool × Bool × Bool :=
  let kr : KeyRing ByteArray Sec := .empty
  let (aId, aIdPub, kr) := kr.insertBox .identity alice.identity
  let (bNode, _, kr) := kr.insertBox .node bob.dht
  let bIdPub : PublicKey ByteArray .identity := bob.identity.publicKey
  let bDhtPub : PublicKey ByteArray .node := bob.dht.publicKey
  let ctx := makeCtx start kr 20
  let ownCookie := (alice.jar.makeWith start bIdPub bDhtPub (seed 21)).1
  let bobCookie := (bob.jar.makeWith start aIdPub alice.dht.publicKey (seed 22)).1
  let baseNonce := (seed 23).nonce.1
  let reflectRejected :=
    match ownCookie with
    | none => false
    | some c =>
      (runPureHandler ctx (makeHandshake alice.jar aId aIdPub c baseNonce
        alice.session.publicKey bIdPub bDhtPub)).isNone
  let selfPeerRejected :=
    match bobCookie with
    | none => false
    | some c =>
      (runPureHandler ctx (makeHandshake alice.jar aId aIdPub c baseNonce
        alice.session.publicKey aIdPub alice.dht.publicKey)).isNone
  let selfQueryRejected :=
    match makeRequest bIdPub 99 with
    | none => false
    | some (req, _) =>
      (runPureHandler ctx (bob.jar.answer bNode bIdPub req)).isNone
  let validQueryOk :=
    match makeRequest aIdPub 99 with
    | none => false
    | some (req, _) =>
      (runPureHandler ctx (bob.jar.answer bNode bIdPub req)).isSome
  (reflectRejected, selfPeerRejected, selfQueryRejected, validQueryOk)

private def forgedSelfCookieRejected : Bool :=
  let baseNonce := (seed 30).nonce.1
  let (selfCookie?, _) :=
    bob.jar.makeWith start bob.identity.publicKey alice.dht.publicKey (seed 31)
  let (replyCookie?, _) :=
    alice.jar.makeWith start bob.identity.publicKey bob.dht.publicKey (seed 32)
  match selfCookie?, replyCookie?, bob.identity.shared (bob.identity.publicKey (β := ByteArray)) with
  | some sc, some rc, some shared =>
    let body : HandshakeContents ByteArray :=
      ⟨baseNonce, alice.session.publicKey, sha512 sc.bytes.data, rc⟩
    let (nonce, sealed, _) := shared.sealFresh body (seed 33)
    (openHandshakeWith bob.jar bob.identity start ⟨sc, nonce, sealed⟩).isNone
  | _, _, _ => false

private def noiseFakeChecks : List Check :=
  let carol := makeActor 3
  let aId : PublicKey ByteArray .identity := alice.identity.publicKey
  let aDht : PublicKey ByteArray .node := alice.dht.publicKey
  let bId : PublicKey ByteArray .identity := bob.identity.publicKey
  let bDht : PublicKey ByteArray .node := bob.dht.publicKey
  let cId : PublicKey ByteArray .identity := carol.identity.publicKey
  let cDht : PublicKey ByteArray .node := carol.dht.publicKey
  let pad1c (n : Nat) : ByteArray :=
    (ByteArray.empty.push 0x1c) ++ ⟨Array.replicate (n - 1) 0⟩
  let countOpen (now : Time) (msg : NoiseInitiation ByteArray) : Bool × Nat :=
    let (res, calls) := (NoiseIk.openInitiationM (m := StateM Nat) bob.jar bId bDht now msg
      (fun pk s => do
        modify (· + 1)
        return Crypto.Noise.mixKey bob.identity pk s)).run 0
    (res.isSome, calls)
  let kr : KeyRing ByteArray Sec := .empty
  let (aIdH, _, kr) := kr.insertBox .identity alice.identity
  let (bIdH, _, kr) := kr.insertBox .identity bob.identity
  let res : Option _ := do
    let bCookie ← (bob.jar.makeWith start aId aDht (seed 70)).1
    let bCookie2 ← (bob.jar.makeWith (after 1000) aId aDht (seed 71)).1
    let bCookieCarol ← (bob.jar.makeWith start cId aDht (seed 72)).1
    let bCookieSelfId ← (bob.jar.makeWith start bId aDht (seed 73)).1
    let bCookieSelfDht ← (bob.jar.makeWith start aId bDht (seed 74)).1
    let aOwnFresh ← (alice.jar.makeWith start bId bDht (seed 75)).1
    let aOwnOld ← (alice.jar.makeWith (start - Duration.seconds 60) bId bDht (seed 76)).1
    let (ni, initMsg) ←
      (NoiseIk.createInitiationWith alice.jar start alice.identity bCookie bId bDht (seed 77)).1
    let initWire := packets.encode (.noiseInit initMsg)
    let .noiseInit initDec ← packets.decode initWire | none
    let (openOk, openCalls) := countOpen start initDec
    let opened ← NoiseIk.openInitiationWith bob.jar bob.identity bDht start initDec
    let (respMsg, bCh) ← (NoiseIk.respondWith bob.jar opened (seed 78)).1
    let respWire := packets.encode (.noiseResponse respMsg)
    let .noiseResponse respDec ← packets.decode respWire | none
    let aCh ← NoiseIk.openResponseWith alice.jar alice.identity start bId bDht ni respDec
    -- Reflection and self-peer guards on createInitiation and respond.
    let selfRej :=
      (NoiseIk.createInitiationWith alice.jar start alice.identity bCookie aId aDht (seed 79)).1.isNone
    let ownFreshRej :=
      (NoiseIk.createInitiationWith alice.jar start alice.identity aOwnFresh bId bDht (seed 79)).1.isNone
    let ownOldRej :=
      (NoiseIk.createInitiationWith alice.jar start alice.identity aOwnOld bId bDht (seed 79)).1.isNone
    let respReflectRej :=
      (NoiseIk.respondWith bob.jar { opened with otherCookie := bCookie } (seed 79)).1.isNone
    -- Zero X25519 calls before cookie/version/self checks; one call on static mismatch.
    let (_, badVerCalls) := countOpen start { initDec with version := 2 }
    let (_, expCalls) := countOpen (after 16000) initDec
    let (_, wrongJarCalls) := countOpen start { initDec with cookie := aOwnFresh }
    let (_, selfIdCalls) := countOpen start { initDec with cookie := bCookieSelfId }
    let (_, selfDhtCalls) := countOpen start { initDec with cookie := bCookieSelfDht }
    let (_, mismatchMsg) ←
      (NoiseIk.createInitiationWith alice.jar start alice.identity bCookieCarol bId bDht (seed 80)).1
    let mismatch := countOpen start mismatchMsg
    let swappedCookieBad :=
      (NoiseIk.openInitiationWith bob.jar bob.identity bDht start { initDec with cookie := bCookie2 }).isNone
    -- openResponse guards.
    let respVerBad :=
      (NoiseIk.openResponseWith alice.jar alice.identity start bId bDht ni
        { respDec with version := 0 }).isNone
    let respExpBad :=
      (NoiseIk.openResponseWith alice.jar alice.identity (after 16000) bId bDht ni respDec).isNone
    let respIdBad :=
      (NoiseIk.openResponseWith alice.jar alice.identity start cId bDht ni respDec).isNone
    let respDhtBad :=
      (NoiseIk.openResponseWith alice.jar alice.identity start bId cDht ni respDec).isNone
    -- Monadic parity.
    let ctx77 := makeCtx start kr 77
    let (mInit, mInitIdx) := runPureWithIndex ctx77
      (NoiseIk.createInitiation alice.jar aIdH aId bCookie bId bDht)
    let pInitIdx :=
      (NoiseIk.createInitiationWith alice.jar start alice.identity bCookie bId bDht (seed 77)).2.index
    let mOpen := runPureHandler ctx77 (NoiseIk.openInitiation bob.jar bIdH bId bDht initDec)
    let mResp := runPureHandler (makeCtx start kr 78) (NoiseIk.respond bob.jar opened)
    let mCh := runPureHandler ctx77 (NoiseIk.openResponse alice.jar aIdH bId bDht ni respDec)
    let parity := mInit.map Prod.snd == some initMsg && mInitIdx == pInitIdx
      && mOpen.map OpenedNoise.identity == some aId
      && mResp.map Prod.fst == some respMsg
      && mCh.map Channel.handshake == some HandshakeKind.noise
    -- Channel.rekey is a no-op on Noise channels.
    let dummyShared := (seed 81).sharedKey.1
    let dummyNonce := (seed 82).nonce.1
    let (pkt0, aCh1) ← aCh.seal 0 0 64 (.mk #[1, 2, 3])
    let aChRekey := aCh1.rekey dummyShared dummyNonce
    let (pkt1, _) ← aChRekey.seal 0 1 64 (.mk #[4])
    let rekeyNoop := aChRekey.handshake == HandshakeKind.noise
      && aChRekey.nextNonce == aCh1.nextNonce
      && ((bCh.open pkt0) matches .ok ..)
      && ((bCh.open pkt1) matches .ok ..)
      && ((aCh.open pkt0) matches .bad)
    some
      ( (initWire.size, respWire.size, openOk, openCalls)
      , (selfRej, ownFreshRej, ownOldRej, respReflectRej)
      , (badVerCalls, expCalls, wrongJarCalls, selfIdCalls, selfDhtCalls, mismatch, swappedCookieBad)
      , (respVerBad, respExpBad, respIdBad, respDhtBad)
      , (parity, rekeyNoop) )
  [ equal "0x1c rejects wrong lengths"
      ([1, 161, 163, 200, 321, 323].all fun sz => (packets.decode (pad1c sz)).isNone) true
  , equal "0x1c wire sizes and valid open DH count"
      (res.map (·.1)) (some (322, 162, true, 2))
  , equal "Noise reflection and self-peer guards"
      (res.map (·.2.1)) (some (true, true, true, true))
  , equal "Noise openInitiation checks cookie before es and static before ss"
      (res.map (·.2.2.1)) (some (0, 0, 0, 0, 0, (false, 1), true))
  , equal "Noise openResponse rejects bad version, expiry, peerId, peerDht"
      (res.map (·.2.2.2.1)) (some (true, true, true, true))
  , equal "Noise monadic parity and rekey no-op"
      (res.map (·.2.2.2.2)) (some (true, true)) ]

/-- All checks using `FakeCrypto` (runnable directly under `lean --run`). -/
def fakeChecks : List Check :=
  let cookie := cookieFrom start
  let opened := handshake start
  let otherCookie := (cookieFrom (after 5000)).map (·.1)
  let baseNonce := (seed 11).nonce.1
  let ownFresh := (alice.jar.makeWith start bob.identity.publicKey bob.dht.publicKey (seed 13)).1
  let ownOld :=
    (alice.jar.makeWith (start - Duration.seconds 60)
      bob.identity.publicKey bob.dht.publicKey (seed 14)).1
  let reflectFresh := ownFresh.bind fun c =>
    (makeHandshakeWith alice.jar start alice.identity c baseNonce
      alice.session.publicKey bob.identity.publicKey bob.dht.publicKey (seed 15)).1
  let reflectOld := ownOld.bind fun c =>
    (makeHandshakeWith alice.jar start alice.identity c baseNonce
      alice.session.publicKey bob.identity.publicKey bob.dht.publicKey (seed 16)).1
  let selfPeer := cookie.bind fun (c, _) =>
    (makeHandshakeWith alice.jar start alice.identity c baseNonce
      alice.session.publicKey alice.identity.publicKey alice.dht.publicKey (seed 17)).1
  let selfQuery := (makeRequest bob.identity.publicKey 88).bind fun (req, _) =>
    (bob.jar.answerWith start bob.dht bob.identity.publicKey req (seed 18)).1
  let (mReflect, mSelfPeer, mSelfQuery, mValidQuery) := monadicChecks
  let nonce : Nonce ByteArray :=
    ⟨Fixed.ofConcrete ((Bytes.ofHex? "0000000000000000000000000000000000000000000000ff").getD default)⟩
  let top : Nonce ByteArray :=
    ⟨Fixed.ofConcrete ((Bytes.ofHex? "ffffffffffffffffffffffffffffffffffffffffffffffff").getD default)⟩
  let pad (tag : UInt8) (n : Nat) : ByteArray :=
    (ByteArray.empty.push tag) ++ ⟨Array.replicate (n - 1) 0⟩
  [ equal "cookie request size" (cookie.map (·.2.2.1)) (some 145)
  , equal "cookie response size" (cookie.map (·.2.2.2)) (some 161)
  , equal "echo comes back" (cookie.map (·.2.1)) (some 77)
  , equal "cookie names the peer" (cookie.bind fun (c, _) => bob.jar.open start c)
      (some (alice.identity.publicKey, alice.dht.publicKey))
  , equal "cookie valid for 15 s"
      (cookie.bind fun (c, _) => bob.jar.open (after 15000) c |>.map (·.1))
      (some alice.identity.publicKey)
  , equal "cookie too old"
      (cookie.bind fun (c, _) => bob.jar.open (after 16000) c |>.map (·.1)) none
  , equal "cookie from the future"
      (cookie.bind fun (c, _) => bob.jar.open (start - Duration.millis 2000) c |>.map (·.1))
      none
  , equal "cookie of another peer"
      (cookie.bind fun (c, _) => alice.jar.open start c |>.map (·.1)) none
  , equal "cookie request of the wrong length"
      ([1, 144, 146].any fun size => (packets.decode (pad 0x18 size)).isSome) false
  , equal "handshake size" (opened.map (·.2)) (some 385)
  , equal "handshake names the sender" (opened.map fun (o, _) => (o.identity, o.nodeId))
      (some (alice.identity.publicKey, alice.dht.publicKey))
  , equal "session key" (opened.map (·.1.sessionKey)) (some alice.session.publicKey)
  , equal "base nonce" (opened.map (·.1.baseNonce)) (some baseNonce)
  , equal "cookie for the answer"
      (opened.bind fun (o, _) => alice.jar.open start o.cookie)
      (some (bob.identity.publicKey, bob.dht.publicKey))
  , equal "handshake with an old cookie" (handshake (after 16000) |>.isSome) false
  , equal "handshake moved to another cookie"
      (otherCookie.bind fun c => handshake (after 5000) ({ · with cookie := c }) |>.map (·.2)) none
  , holds "own fresh cookie constructed" ownFresh.isSome
  , equal "rejects reflected fresh cookie" reflectFresh.isNone true
  , equal "rejects reflected expired cookie" reflectOld.isNone true
  , equal "rejects handshake to self" selfPeer.isNone true
  , equal "rejects cookie request claiming selfId" selfQuery.isNone true
  , equal "monadic rejects reflected cookie" mReflect true
  , equal "monadic rejects handshake to self" mSelfPeer true
  , equal "monadic rejects query claiming selfId" mSelfQuery true
  , equal "monadic answers valid query" mValidQuery true
  , equal "rejects handshake with self-naming cookie" forgedSelfCookieRejected true
  , equal "rejects oversized 0x18" (packets.decode (pad 0x18 146) |>.isNone) true
  , equal "rejects oversized 0x19" (packets.decode (pad 0x19 162) |>.isNone) true
  , equal "rejects oversized 0x1a" (packets.decode (pad 0x1a 386) |>.isNone) true
  , equal "rejects empty-body 0x1b" (packets.decode (pad 0x1b 27) |>.isNone) true
  , equal "rejects oversized 0x1b" (packets.decode (pad 0x1b 1401) |>.isNone) true
  , equal "nonce plus one" (nonce.add 1 |>.bytes.data |> toHex)
      "000000000000000000000000000000000000000000000100"
  , equal "nonce plus many" (nonce.add 65536 |>.tail) 0x00ff
  , equal "nonce wraps" (top.add 1 |>.bytes.data |> toHex)
      "000000000000000000000000000000000000000000000000"
  , equal "nonce tail" nonce.tail 0x00ff ] ++ parityChecks ++ noiseFakeChecks

end Fake

section SodiumChecks

open scoped Tox.Crypto.Sodium

private def sodiumSeed (n : UInt8) : Entropy ByteArray Sodium.Secret :=
  Sodium.entropyOfSeed ⟨⟨Array.replicate 32 n⟩, by simp [ByteArray.size]⟩

private def flipByte (b : ByteArray) (i : Nat) : ByteArray :=
  if h : i < b.size then b.set i (b[i] ^^^ 0x01) h else b

/-- End-to-end Noise IK handshake and `0x1b` transport over real libsodium. -/
private def sodiumNoiseRun : Option (Nat × Nat × Bool × Bool × Bool × Bool × Bool × Bool) := do
  let now := Time.ofMillis 1_700_000_000_000
  let codec : Codec ByteArray .toEnd (SessionPacket ByteArray) := Wire.codec
  let e := sodiumSeed 7
  let (aIdSec, e) := e.secretKey (role := .identity)
  let (aDhtSec, e) := e.secretKey (role := .node)
  let (aJarKey, e) := e.sharedKey
  let (bIdSec, e) := e.secretKey (role := .identity)
  let (bDhtSec, e) := e.secretKey (role := .node)
  let (bJarKey, e) := e.sharedKey
  let aJar := CookieJar.mk aJarKey
  let bJar := CookieJar.mk bJarKey
  let kr : KeyRing ByteArray Sodium.Secret := .empty
  let (aIdH, aIdPub, kr) := kr.insertBox .identity aIdSec
  let (bIdH, bIdPub, kr) := kr.insertBox .identity bIdSec
  let aDhtPub : PublicKey ByteArray .node := aDhtSec.publicKey
  let bDhtPub : PublicKey ByteArray .node := bDhtSec.publicKey
  -- 0x18 -> 0x19 cookie exchange.
  let dhtShared ← aDhtSec.shared bDhtPub
  let (qNonce, qBox, e) := dhtShared.sealFresh (CookieRequestContents.mk aIdPub 4242) e
  let (resp?, e) := bJar.answerWith now bDhtSec bIdPub ⟨aDhtPub, qNonce, qBox⟩ e
  let cResp ← resp?
  let cAns ← cResp.payload.open dhtShared cResp.nonce
  guard (cAns.echo == 4242)
  -- 0x1c initiation (pure and monadic parity).
  let ctxA : StepCtx ByteArray Sodium.Secret :=
    { clock := ⟨now, UnixTime.ofSeconds 1_700_000_000⟩, entropy := e, keys := kr }
  let (initRes?, e) :=
    NoiseIk.createInitiationWith aJar now aIdSec cAns.cookie bIdPub bDhtPub e
  let (ni, initMsg) ← initRes?
  let initMon := (Program.runPure (ε := Empty)
    (NoiseIk.createInitiation aJar aIdH aIdPub cAns.cookie bIdPub bDhtPub ()) ctxA).1.1
  let initWire := codec.encode (.noiseInit initMsg)
  let .noiseInit initDec ← codec.decode initWire | none
  -- Tampered initiation is rejected.
  let tamperedInitBad :=
    match codec.decode (flipByte initWire 200) with
    | some (.noiseInit bad) =>
      (NoiseIk.openInitiationWith bJar bIdSec bDhtPub now bad).isNone
    | _ => false
  -- Open initiation and respond (0x1c).
  let ctxB : StepCtx ByteArray Sodium.Secret := { ctxA with entropy := e }
  let opened ← (Program.runPure (ε := Empty)
    (NoiseIk.openInitiation bJar bIdH bIdPub bDhtPub initDec ()) ctxB).1.1
  let (respRes?, _) := NoiseIk.respondWith bJar opened e
  let (respMsg, bCh0) ← respRes?
  let respWire := codec.encode (.noiseResponse respMsg)
  let .noiseResponse respDec ← codec.decode respWire | none
  let tamperedRespBad :=
    match codec.decode (flipByte respWire 100) with
    | some (.noiseResponse bad) =>
      (NoiseIk.openResponseWith aJar aIdSec now bIdPub bDhtPub ni bad).isNone
    | _ => false
  let aCh0 ← (Program.runPure (ε := Empty)
    (NoiseIk.openResponse aJar aIdH bIdPub bDhtPub ni respDec ()) ctxB).1.1
  let zeroStart := aCh0.handshake == .noise && bCh0.handshake == .noise
    && aCh0.nextNonce == Nonce.zero && bCh0.nextNonce == Nonce.zero
  -- Bidirectional 0x1b transport over XChaCha20-Poly1305.
  let msgAB := "hello noise".toUTF8
  let msgBA := "hi back".toUTF8
  let (pktAB, aCh1) ← aCh0.seal 0 0 64 msgAB
  let wireAB := codec.encode (.data pktAB)
  let .data decAB ← codec.decode wireAB | none
  let .ok frameAB _ := bCh0.open decAB | none
  let (pktBA, bCh1) ← bCh0.seal 1 0 65 msgBA
  let wireBA := codec.encode (.data pktBA)
  let .data decBA ← codec.decode wireBA | none
  let .ok frameBA _ := aCh1.open decBA | none
  let dataOk := frameAB == ⟨0, 0, 64, msgAB⟩ && frameBA == ⟨1, 0, 65, msgBA⟩
    && pktAB.nonceTail == 0 && pktBA.nonceTail == 0
    && aCh1.nextNonce == (Nonce.zero : Nonce ByteArray).add 1
    && bCh1.nextNonce == (Nonce.zero : Nonce ByteArray).add 1
  -- Split keys are directional, and tampered 0x1b fails MAC.
  let selfOpenBad := ((aCh0.open decAB) matches .bad)
  let tamperedDataBad :=
    match codec.decode (flipByte wireAB 10) with
    | some (.data bad) => ((bCh0.open bad) matches .bad)
    | _ => false
  let parityOk := initMon.map Prod.snd == some initMsg
  some (initWire.size, respWire.size, parityOk, zeroStart, dataOk,
    tamperedInitBad && tamperedRespBad, selfOpenBad, tamperedDataBad)

/-- Real libsodium SHA-512 and Noise IK checks (executed when linked under Bazel). -/
def sodiumChecks : List Check :=
  [ equal "sha512 of nothing"
      (toHex ((Tox.Crypto.Sodium.inst.sha512 ByteArray.empty).data.extract 0 16))
      "cf83e1357eefb8bdf1542850d66d8007"
  , equal "sodium Noise IK handshake and 0x1b transport"
      sodiumNoiseRun (some (322, 162, true, true, true, true, true, true)) ]

end SodiumChecks

end CookieTest

def main : IO UInt32 :=
  run (CookieTest.fakeChecks ++ CookieTest.sodiumChecks)
