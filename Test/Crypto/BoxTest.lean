import Test.Check
import Tox.Crypto.Box
import Tox.Crypto.Noise
import Tox.Crypto.Sodium

/-! Unit tests for libsodium-backed `Tox.Crypto.Box`, `Tox.Crypto.Noise`,
nonces, and `AuthKey`. -/

open Tox Tox.Crypto Test
open scoped Tox.Crypto.Sodium

def bytes (s : String) : Bytes n :=
  (Bytes.ofHex? s).getD default

def fixed (s : String) : Fixed ByteArray n :=
  Fixed.ofConcrete (bytes s)

def flipAt (b : ByteArray) (i : Nat) : ByteArray :=
  if h : i < b.size then b.set i (b[i] ^^^ 1) h else b

def hex (s : String) : ByteArray :=
  (ofHex? s).getD .empty

def nonceHex (s : String) : Fixed ByteArray 24 :=
  fixed s

-- RFC 7748 section 6.1 test keys.
def aliceSecret : SecretKey Sodium.Secret .identity :=
  Sodium.secretOfBytes (bytes "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a")

def alicePublic : PublicKey ByteArray .identity :=
  ⟨fixed "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"⟩

def bobSecret : SecretKey Sodium.Secret .node :=
  Sodium.secretOfBytes (bytes "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb")

def bobPublic : PublicKey ByteArray .node :=
  ⟨fixed "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"⟩

def seed (byte : UInt8) : Entropy ByteArray Sodium.Secret :=
  Sodium.entropyOfSeed ⟨⟨Array.replicate 32 byte⟩, by simp [ByteArray.size]⟩

def message : UInt32 × UInt16 :=
  (0xdeadbeef, 33445)

def sealing : Option (List Check) := do
  let aliceShared ← aliceSecret.shared bobPublic
  let bobShared ← bobSecret.shared alicePublic
  let (nonce, box, e) := aliceShared.sealFresh message (seed 1)
  let (nonce2, _, e) := aliceShared.sealFresh message e
  let (emptyNonce, emptyCipher, e) := aliceShared.sealFreshRaw .empty e
  let (wrongKey, _) := e.sharedKey
  let flippedTag : Sealed ByteArray (UInt32 × UInt16) := ⟨flipAt box.cipher 0⟩
  let flippedBody : Sealed ByteArray (UInt32 × UInt16) :=
    ⟨flipAt box.cipher (box.cipher.size - 1)⟩
  let fixedSealed := Sealed.fixedCodec (β := ByteArray) (α := UInt32 × UInt16) (6 + macSize)
  some
    [ equal "cipher size" box.cipher.size (6 + macSize)
    , holds "sealFresh draws distinct nonces" (nonce != nonce2)
    , equal "open with peer key" (box.open bobShared nonce) (some message)
    , equal "open with sender key" (box.open aliceShared nonce) (some message)
    , equal "wrong key" (box.open wrongKey nonce) none
    , equal "wrong nonce" (box.open bobShared nonce2) none
    , equal "changed cipher tag" (flippedTag.open bobShared nonce) none
    , equal "changed cipher body" (flippedBody.open bobShared nonce) none
    , equal "short cipher empty" ((⟨.empty⟩ : Sealed ByteArray UInt8).open bobShared nonce) none
    , equal "short cipher 15 bytes"
        ((⟨⟨Array.replicate 15 0⟩⟩ : Sealed ByteArray UInt8).open bobShared nonce) none
    , equal "wrong type" ((⟨box.cipher⟩ : Sealed ByteArray UInt32).open bobShared nonce) none
    , equal "sealFreshRaw empty size" emptyCipher.size macSize
    , equal "sealFreshRaw empty open" (bobShared.openRaw emptyNonce emptyCipher) (some .empty)
    , equal "sealed on the wire"
        ((Wire.codec (β := ByteArray) (α := UInt8 × Sealed ByteArray UInt8)).decode
          (.mk #[1, 2, 3]) |>.map fun (x, s) => (x, s.cipher.size)) (some (1, 2))
    , equal "sealed fixedCodec round-trip"
        (fixedSealed.decode (fixedSealed.encode box)) (some box)
    , equal "sealed fixedCodec short" (fixedSealed.decode .empty) none ]

def channelChecks : Option (List Check) := do
  let aliceShared ← aliceSecret.shared bobPublic
  let bobShared ← bobSecret.shared alicePublic
  let (ns, e3) := (seed 3).nonceSeed
  let (otherShared, _) := e3.sharedKey
  let s0 := CounterSender.start aliceShared ns
  let (n0, c0, s1) := s0.sealRaw "first".toUTF8
  let (n1, c1, s2) := s1.sealRaw "second".toUTF8
  let (n2, box2, s3) := s2.sealWire message
  let r0 := CounterReceiver.start bobShared ns.base
  let (p0, r1) ← r0.openRaw c0
  let (p1, r2) ← r1.openRaw c1
  let (p2, r3) ← r2.openWire (α := UInt32 × UInt16) box2.cipher
  -- Out-of-order delivery within the window keeps the base nonce fixed.
  let w0 := WindowedReceiver.start bobShared ns.base
  let (wp2, w1) ← w0.openWire (α := UInt32 × UInt16) n2.tail box2.cipher
  let (wp0, w2) ← w1.openRaw n0.tail c0
  let (wp1, w3) ← w2.openRaw n1.tail c1
  -- Shift the receiver base behind n0 by exactly 2 * nonceWindowStep modulo 2^192
  -- so n0 sits on the boundary and n1 crosses it using CounterSender output.
  let threshold := nonceWindowStep.toNat * 2
  let shiftedBase := ns.base.add (2 ^ 192 - threshold)
  let ws0 := WindowedReceiver.start bobShared shiftedBase
  let (sp0, ws1) ← ws0.openRaw n0.tail c0
  let (sp1, ws2) ← ws1.openRaw n1.tail c1
  let (sp2, ws3) ← ws2.openWire (α := UInt32 × UInt16) n2.tail box2.cipher
  let (sp0Again, ws4) ← ws2.openRaw n0.tail c0
  let past := WindowedReceiver.start bobShared (ns.base.add 1)
  -- Rekeying A -> B -> A keeps the outgoing nonce counter moving forward.
  let sB := s3.rekey otherShared
  let (n3, c3, sB1) := sB.sealRaw "on-b".toUTF8
  let sA := sB1.rekey aliceShared
  let (n4, c4, sA1) := sA.sealRaw "back-on-a".toUTF8
  let (pb, _) ← (WindowedReceiver.start otherShared ns.base).openRaw n3.tail c3
  let (pa, _) ← w3.openRaw n4.tail c4
  some
    [ equal "counter-nonce n0" n0 ns.base
    , equal "counter-nonce n1" n1 (ns.base.add 1)
    , equal "counter-nonce n2" n2 (ns.base.add 2)
    , equal "counter-nonce sender next" s3.next (ns.base.add 3)
    , holds "counter-nonce rejects out of order" (r0.openRaw c1).isNone
    , holds "counter-nonce rejects tamper" (r0.openRaw (flipAt c0 0)).isNone
    , equal "counter-nonce open 0" (p0, r1.next) ("first".toUTF8, ns.base.add 1)
    , holds "counter-nonce rejects replay" (r1.openRaw c0).isNone
    , equal "counter-nonce open 1" (p1, r2.next) ("second".toUTF8, ns.base.add 2)
    , holds "counter-nonce openWire wrong type" (r2.openWire (α := UInt32) box2.cipher).isNone
    , equal "counter-nonce open 2" (p2, r3.next) (message, ns.base.add 3)
    , equal "windowed out of order 2" (wp2, w1.base) (message, ns.base)
    , equal "windowed out of order 0" (wp0, w2.base) ("first".toUTF8, ns.base)
    , equal "windowed out of order 1" (wp1, w3.base) ("second".toUTF8, ns.base)
    , holds "windowed rejects tamper" (w0.openRaw n0.tail (flipAt c0 0)).isNone
    , holds "windowed rejects wrong tail" (w0.openRaw n1.tail c0).isNone
    , equal "nonceWindowStep constant" nonceWindowStep 21845
    , equal "shifted base aligns with n0" (shiftedBase.add threshold) ns.base
    , equal "window stays at 2 * step" (sp0, ws1.base) ("first".toUTF8, shiftedBase)
    , equal "window advances past 2 * step"
        (sp1, ws2.base) ("second".toUTF8, shiftedBase.add nonceWindowStep.toNat)
    , equal "window stays after advance" (sp2, ws3.base) (message, ws2.base)
    , equal "window keeps recent packet after advance"
        (sp0Again, ws4.base) ("first".toUTF8, ws2.base)
    , holds "window rejects packet behind base" (past.openRaw n0.tail c0).isNone
    , equal "rekey keeps counter on B and back on A"
        (n3, n4, sA1.next) (ns.base.add 3, ns.base.add 4, ns.base.add 5)
    , equal "rekey seals under new and restored keys" (pb, pa) ("on-b".toUTF8, "back-on-a".toUTF8)
    , holds "rekey B packet rejected by key A" (w3.openRaw n3.tail c3).isNone ]

def nonceChecks : List Check :=
  let zero := nonceHex "000000000000000000000000000000000000000000000000"
  let one := nonceHex "000000000000000000000000000000000000000000000001"
  let ff := nonceHex "0000000000000000000000000000000000000000000000ff"
  let x100 := nonceHex "000000000000000000000000000000000000000000000100"
  let ffff := nonceHex "00000000000000000000000000000000000000000000ffff"
  let x10000 := nonceHex "000000000000000000000000000000000000000000010000"
  let x10002 := nonceHex "000000000000000000000000000000000000000000010002"
  let allFf := nonceHex "ffffffffffffffffffffffffffffffffffffffffffffffff"
  let four := nonceHex "000000000000000000000000000000000000000000000004"
  let x42 := nonceHex "000000000000000000000000000000000000000000000042"
  let x0102 := nonceHex "000000000000000000000000000000000000000000000102"
  let abcd := nonceHex "00000000000000000000000000000000000000000000abcd"
  [ equal "nonceAdd zero" (BitOps.byteArrayNonceAdd zero 0) zero
  , equal "nonceAdd one" (BitOps.byteArrayNonceAdd zero 1) one
  , equal "nonceAdd byte carry" (BitOps.byteArrayNonceAdd ff 1) x100
  , equal "nonceAdd multi-byte carry" (BitOps.byteArrayNonceAdd ffff 1) x10000
  , equal "nonceAdd wrap to zero" (BitOps.byteArrayNonceAdd allFf 1) zero
  , equal "nonceAdd wrap with remainder" (BitOps.byteArrayNonceAdd allFf 5) four
  , equal "nonceAdd exact 2^192" (BitOps.byteArrayNonceAdd x42 (2 ^ 192)) x42
  , equal "nonceAdd above 2^192" (BitOps.byteArrayNonceAdd zero (2 ^ 192 + 0x0102)) x0102
  , equal "nonceTail" (BitOps.byteArrayNonceTail abcd) 0xabcd
  , equal "reconstructNonce tail wrap"
      (reconstructNonce (⟨ffff⟩ : Nonce ByteArray) 0x0002) (⟨x10002⟩, 3)
  , equal "reconstructNonce full wrap"
      (reconstructNonce (⟨allFf⟩ : Nonce ByteArray) 0x0000) (⟨zero⟩, 1) ]

def onionChecks : Option (List Check) := do
  let e := seed 5
  let (k1, e) := e.sharedKey
  let (k2, e) := e.sharedKey
  let (k3, e) := e.sharedKey
  let step3 := "hop3-payload".toUTF8
  let wrap1 (c : ByteArray) := ByteArray.mk #[0x11] ++ c
  let wrap2 (c : ByteArray) := ByteArray.mk #[0x22] ++ c
  let (n2, o2, e) := sealOnion2 k2 k3 step3 wrap2 e
  let p2 ← k2.openRaw n2 o2
  let p2Inner ← k3.openRaw n2 (p2.extract 1 p2.size)
  let (n3, o3, e) := sealOnion3 k1 k2 k3 step3 wrap2 wrap1 e
  let q1 ← k1.openRaw n3 o3
  let q2 ← k2.openRaw n3 (q1.extract 1 q1.size)
  let q3 ← k3.openRaw n3 (q2.extract 1 q2.size)
  let (innerKey, e) := e.sharedKey
  let (t1, e) := e.secretKey (role := .data)
  let (t2, e) := e.secretKey (role := .data)
  let t1Pub : PublicKey ByteArray .data := t1.publicKey
  let t2Pub : PublicKey ByteArray .data := t2.publicKey
  let targets := #[t1Pub, PublicKey.zero .data, t2Pub]
  let (nd, boxes, _) :=
    sealOnionData innerKey "secret".toUTF8 (fun c => ByteArray.mk #[0x77] ++ c) targets e
  let (eph1, out1) ← (← boxes[0]?)
  let (eph2, out2) ← (← boxes[2]?)
  let ok1 ← t1.shared eph1
  let ok2 ← t2.shared eph2
  let cross ← t1.shared eph2
  let d1 ← ok1.openRaw nd out1
  let d2 ← ok2.openRaw nd out2
  let in1 ← innerKey.openRaw nd (d1.extract 1 d1.size)
  let in2 ← innerKey.openRaw nd (d2.extract 1 d2.size)
  some
    [ equal "sealOnion2 prefix" p2[0]? (some 0x22)
    , equal "sealOnion2 payload" p2Inner step3
    , equal "sealOnion2 wrong key" (k3.openRaw n2 o2) none
    , holds "sealOnion3 fresh nonce" (n2 != n3)
    , equal "sealOnion3 prefixes" (q1[0]?, q2[0]?) (some 0x11, some 0x22)
    , equal "sealOnion3 payload" q3 step3
    , equal "sealOnion3 wrong key" (k2.openRaw n3 o3) none
    , equal "sealOnionData box count" boxes.size 3
    , equal "sealOnionData zero target skipped" boxes[1]? (some none)
    , holds "sealOnionData distinct ephemeral keys" (eph1 != eph2)
    , equal "sealOnionData target 1" (d1[0]?, in1) (some 0x77, "secret".toUTF8)
    , equal "sealOnionData target 2" (d2[0]?, in2) (some 0x77, "secret".toUTF8)
    , equal "sealOnionData cross target rejected" (cross.openRaw nd out2) none ]

def authChecks : List Check :=
  let (ak1, e) := (seed 9).authKey
  let (ak2, _) := e.authKey
  let life := Duration.seconds 10
  let data := "ping-id".toUTF8
  let plainTag := ak1.sign data
  let tag1 := ak1.signTimed life (.ofSeconds 15) data
  let badTag : Tag32 ByteArray :=
    ⟨(Fixed.of? (flipAt tag1.bytes.data 0)).getD (Fixed.zero 32)⟩
  let tag0 := ak1.signTimed life (.ofSeconds 0) data
  [ holds "auth sign verifies" (ak1.verify plainTag data)
  , holds "auth rejects wrong data" (!ak1.verify plainTag "other".toUTF8)
  , holds "auth rejects wrong key" (!ak2.verify plainTag data)
  , holds "timed valid at period start" (ak1.verifyTimed life (.ofSeconds 10) tag1 data)
  , holds "timed valid when signed" (ak1.verifyTimed life (.ofSeconds 15) tag1 data)
  , holds "timed valid at period end" (ak1.verifyTimed life (.ofMicros 19_999_999) tag1 data)
  , holds "timed valid in next period start" (ak1.verifyTimed life (.ofSeconds 20) tag1 data)
  , holds "timed valid in next period end" (ak1.verifyTimed life (.ofMicros 29_999_999) tag1 data)
  , holds "timed expires after two periods" (!ak1.verifyTimed life (.ofSeconds 30) tag1 data)
  , holds "timed rejects earlier period" (!ak1.verifyTimed life (.ofMicros 9_999_999) tag1 data)
  , holds "timed rejects wrong data" (!ak1.verifyTimed life (.ofSeconds 15) tag1 "other".toUTF8)
  , holds "timed rejects wrong key" (!ak2.verifyTimed life (.ofSeconds 15) tag1 data)
  , holds "timed rejects tampered tag" (!ak1.verifyTimed life (.ofSeconds 15) badTag data)
  , holds "timed period 0 valid at 0" (ak1.verifyTimed life (.ofSeconds 0) tag0 data)
  , holds "timed period 0 valid at 19s" (ak1.verifyTimed life (.ofSeconds 19) tag0 data)
  , holds "timed period 0 expires at 20s" (!ak1.verifyTimed life (.ofSeconds 20) tag0 data) ]

private def advanceNoiseSender : Nat → NoiseSender ByteArray Sodium.Secret →
    NoiseSender ByteArray Sodium.Secret
  | 0, s => s
  | k + 1, s => advanceNoiseSender k (s.sealRaw .empty).2.2

-- Noise_IK_25519_ChaChaPoly_BLAKE2b vector from noise-c's
-- tests/vector/noise-c-basic.txt (copied from hs-toxcore NoiseSpec.hs and
-- cross-checked with c-toxcore noise_test.cc).
def noiseChecks : Option (List Check) := do
  let prologue ← ofHex? "50726f6c6f677565313233"
  let initStatic : SecretKey Sodium.Secret .identity :=
    Sodium.secretOfBytes (bytes "e61ef9919cde45dd5f82166404bd08e38bceb5dfdfded0a34c8df7ed542214d1")
  let initEphemeral : SecretKey Sodium.Secret .session :=
    Sodium.secretOfBytes (bytes "893e28b9dc6ca8d611ab664754b8ceb7bac5117349a4439a6b0569da977c464a")
  let respStatic : SecretKey Sodium.Secret .identity :=
    Sodium.secretOfBytes (bytes "4a3acbfdb163dec651dfa3194dece676d437029c62a408b4c5ea9114246e4893")
  let respEphemeral : SecretKey Sodium.Secret .session :=
    Sodium.secretOfBytes (bytes "bbdb4cdbd309f1a1f2e1456967fe288cadd6f712d65dc7b7793d5e63da6b375b")
  let initStaticPub : PublicKey ByteArray .identity := initStatic.publicKey
  let initEphPub : PublicKey ByteArray .session := initEphemeral.publicKey
  let respStaticPub : PublicKey ByteArray .identity := respStatic.publicKey
  let respEphPub : PublicKey ByteArray .session := respEphemeral.publicKey
  let wantPayload1 ← ofHex? "4c756477696720766f6e204d69736573"
  let wantPayload2 ← ofHex? "4d757272617920526f746862617264"
  let wantTransport1 ← ofHex? "462e20412e20486179656b"
  let wantTransport1Ct ← ofHex? "cd54383060e7a28434cca27fb1cc524cfbabeb18181589df219d07"
  let wantTransport2 ← ofHex? "4361726c204d656e676572"
  let wantTransport2Ct ← ofHex? "a856d3bf0246bfc476c655009cd1ed677b8dcc5b349ae8ef2a05f2"
  let wantHash : Fixed ByteArray 64 := fixed
    ("00e51d2aac81a9b8ebe441d6af3e1c8efc0f030cc608332edcb42588ff6a0ce2"
      ++ "6415ddc106e95277a5e6d54132f1e5245976b89caf96d262f1fe5a7f0c55c078")
  let ckBytes (ck : Noise.ChainKey Sodium.Secret) :=
    (Sodium.Secret.toBytes ck.parts.1, Sodium.Secret.toBytes ck.parts.2)
  -- -> e, es, s, ss
  let iInit := Noise.initialize prologue respStaticPub
  let i0 := Noise.mixHash initEphPub.bytes.data iInit
  let (i1, kEs) ← Noise.mixKey initEphemeral respStaticPub i0
  let (encryptedStatic, i2) := Noise.encryptAndHash kEs initStaticPub.bytes.data i1
  let (i3, kSs) ← Noise.mixKey initStatic respStaticPub i2
  let (encPayload1, i4) := Noise.encryptAndHash kSs wantPayload1 i3
  -- Responder opens message 1.
  let r0 := Noise.mixHash initEphPub.bytes.data (Noise.initialize prologue respStaticPub)
  let (r1, rEs) ← Noise.mixKey respStatic initEphPub r0
  let (peerStaticRaw, r2) ← Noise.decryptAndHash rEs encryptedStatic r1
  let peerStatic : PublicKey ByteArray .identity ← PublicKey.ofBytes? peerStaticRaw
  let (r3, rSs) ← Noise.mixKey respStatic peerStatic r2
  let (payload1, r4) ← Noise.decryptAndHash rSs encPayload1 r3
  -- <- e, ee, se
  let r5 := Noise.mixHash respEphPub.bytes.data r4
  let (r6, _) ← Noise.mixKey respEphemeral initEphPub r5
  let (r7, rSe) ← Noise.mixKey respEphemeral initStaticPub r6
  let (encPayload2, r8) := Noise.encryptAndHash rSe wantPayload2 r7
  -- Initiator opens message 2.
  let i5 := Noise.mixHash respEphPub.bytes.data i4
  let (i6, _) ← Noise.mixKey initEphemeral respEphPub i5
  let (i7, iSe) ← Noise.mixKey initStatic respEphPub i6
  let (payload2, i8) ← Noise.decryptAndHash iSe encPayload2 i7
  let (initSend, respSend) := Noise.split i8
  let (rInitSend, rRespSend) := Noise.split r8
  -- Standard Noise transport1 uses IETF ChaCha20-Poly1305, nonce 0, empty AD.
  let gotTransport1 := Primitives.aeadSeal initSend.secret .empty wantTransport1
  let gotTransport2 := Primitives.aeadSeal respSend.secret .empty wantTransport2
  -- Tamper and empty-plaintext checks on handshake AEAD.
  let (emptyCt, emptyS1) := Noise.encryptAndHash kEs .empty i1
  let (emptyPt, emptyS2) ← Noise.decryptAndHash rEs emptyCt r1
  let badAdState := Noise.mixHash "tamper".toUTF8 r1
  let wrongPrologue := Noise.mixHash initEphPub.bytes.data
    (Noise.initialize "other".toUTF8 respStaticPub)
  let (wrongPrologueS, _) ← Noise.mixKey respStatic initEphPub wrongPrologue
  let lowOrderOne : PublicKey ByteArray .identity :=
    ⟨fixed "0100000000000000000000000000000000000000000000000000000000000000"⟩
  -- XChaCha20-Poly1305 transport round-trip, out-of-order, tamper, and window.
  let zero : Nonce ByteArray := Nonce.zero
  let is0 := NoiseSender.start (β := ByteArray) initSend
  let rr0 := NoiseReceiver.start (β := ByteArray) rInitSend
  let rs0 := NoiseSender.start (β := ByteArray) rRespSend
  let ir0 := NoiseReceiver.start (β := ByteArray) respSend
  let (tn0, tc0, is1) := is0.sealRaw "first".toUTF8
  let (tn1, tc1, is2) := is1.sealRaw .empty
  let (tn2, tbox2, is3) := is2.sealWire message
  let (rn0, rc0, _) := rs0.sealRaw "reply".toUTF8
  let (tp2, rr1) ← rr0.openWire (α := UInt32 × UInt16) tn2.tail tbox2.cipher
  let (tp0, rr2) ← rr1.openRaw tn0.tail tc0
  let (tp1, rr3) ← rr2.openRaw tn1.tail tc1
  let (rp0, _) ← ir0.openRaw rn0.tail rc0
  -- Advance past 2 * nonceWindowStep (43690) to check window rotation.
  let threshold := nonceWindowStep.toNat * 2
  let isAt := advanceNoiseSender (threshold - 3) is3
  let (nEdge, cEdge, isPast) := isAt.sealRaw "edge".toUTF8
  let (nCross, cCross, isAfter) := isPast.sealRaw "cross".toUTF8
  let (nNext, cNext, _) := isAfter.sealRaw "next".toUTF8
  let (pEdge, rrEdge) ← rr3.openRaw nEdge.tail cEdge
  let (pCross, rrCross) ← rrEdge.openRaw nCross.tail cCross
  let (pNext, rrNext) ← rrCross.openRaw nNext.tail cNext
  let (pEdgeAgain, rrEdgeAgain) ← rrCross.openRaw nEdge.tail cEdge
  -- Unsigned byte order on PublicKey (for simultaneous-open tie-break).
  let pk7f : PublicKey ByteArray .identity :=
    ⟨fixed "7f00000000000000000000000000000000000000000000000000000000000000"⟩
  let pk80 : PublicKey ByteArray .identity :=
    ⟨fixed "8000000000000000000000000000000000000000000000000000000000000000"⟩
  some
    [ equal "noise protocolName size" Noise.protocolName.toUTF8.size 33
    , equal "noise protocolNameBytes prefix"
        (Noise.protocolNameBytes.data.extract 0 33) Noise.protocolName.toUTF8
    , equal "noise protocolNameBytes padding"
        (Noise.protocolNameBytes.data.extract 33 64) (Bytes.zero 31).data
    , equal "noise respStatic pub" respStaticPub.bytes
        (fixed "31e0303fd6418d2f8c0e78b91f22e8caed0fbe48656dcf4767e4834f701b8f62")
    , equal "noise initEphemeral pub" initEphPub.bytes
        (fixed "ca35def5ae56cec33dc2036731ab14896bc4c75dbb07a61f879f8e3afa4c7944")
    , equal "noise encryptedStatic" encryptedStatic
        (hex ("ba83a447b38c83e327ad936929812f624884847b7831e95e"
          ++ "197b2f797088efdd232fe541af156ec6d0657602902a8c3e"))
    , equal "noise encPayload1" encPayload1
        (hex "e64e470f4b6fcd9298ce0b56fe20f86e60d9d933ec6e103ffb09e6001d6abb64")
    , equal "noise peerStatic" peerStatic initStaticPub
    , equal "noise payload1" payload1 wantPayload1
    , equal "noise msg1 hash matches" r4.hash i4.hash
    , equal "noise msg1 ck matches" (ckBytes r4.ck) (ckBytes i4.ck)
    , equal "noise respEphemeral pub" respEphPub.bytes
        (fixed "95ebc60d2b1fa672c1f46a8aa265ef51bfe38e7ccb39ec5be34069f144808843")
    , equal "noise encPayload2" encPayload2
        (hex "9f069b267a06b3de3ecb1043bcb09807c6cd101f3826192a65f11ef3fe4317")
    , equal "noise payload2" payload2 wantPayload2
    , equal "noise handshake hash" i8.hash wantHash
    , equal "noise msg2 hash matches" r8.hash i8.hash
    , equal "noise msg2 ck matches" (ckBytes r8.ck) (ckBytes i8.ck)
    , equal "noise split initSend matches"
        (Sodium.Secret.toBytes rInitSend.secret) (Sodium.Secret.toBytes initSend.secret)
    , equal "noise split respSend matches"
        (Sodium.Secret.toBytes rRespSend.secret) (Sodium.Secret.toBytes respSend.secret)
    , holds "noise split keys differ"
        (Sodium.Secret.toBytes initSend.secret != Sodium.Secret.toBytes respSend.secret)
    , equal "noise transport1 init" gotTransport1 wantTransport1Ct
    , equal "noise transport1 resp" gotTransport2 wantTransport2Ct
    , equal "noise aeadOpen transport1"
        (Primitives.aeadOpen initSend.secret .empty wantTransport1Ct) (some wantTransport1)
    , equal "noise aeadOpen rejects wrong AD"
        (Primitives.aeadOpen initSend.secret "ad".toUTF8 wantTransport1Ct) none
    , equal "noise aeadOpen rejects wrong key"
        (Primitives.aeadOpen respSend.secret .empty wantTransport1Ct) none
    , holds "noise rejects zero point"
        (Noise.mixKey initStatic (PublicKey.zero (β := ByteArray) .identity) iInit).isNone
    , holds "noise rejects order-4 point"
        (Noise.mixKey initStatic lowOrderOne iInit).isNone
    , holds "noise decrypt rejects flipped body"
        (Noise.decryptAndHash rEs (flipAt encryptedStatic 0) r1).isNone
    , holds "noise decrypt rejects flipped tag"
        (Noise.decryptAndHash rEs (flipAt encryptedStatic (encryptedStatic.size - 1)) r1).isNone
    , holds "noise decrypt rejects tampered AD"
        (Noise.decryptAndHash rEs encryptedStatic badAdState).isNone
    , holds "noise decrypt rejects wrong prologue"
        (Noise.decryptAndHash rEs encryptedStatic wrongPrologueS).isNone
    , holds "noise decrypt rejects wrong key"
        (Noise.decryptAndHash rSs encryptedStatic r1).isNone
    , holds "noise decrypt rejects empty cipher"
        (Noise.decryptAndHash rEs .empty r1).isNone
    , holds "noise decrypt rejects 15-byte cipher"
        (Noise.decryptAndHash rEs ⟨Array.replicate 15 0⟩ r1).isNone
    , equal "noise empty plaintext round-trip"
        (emptyCt.size, emptyPt, emptyS1.hash == emptyS2.hash) (macSize, .empty, true)
    , equal "noise transport nonces start at 0"
        (tn0, tn1, tn2, is3.next, rn0) (zero, zero.add 1, zero.add 2, zero.add 3, zero)
    , equal "noise transport cipher sizes"
        (tc0.size, tc1.size) (5 + macSize, macSize)
    , equal "noise transport out of order 2" (tp2, rr1.base) (message, zero)
    , equal "noise transport out of order 0" (tp0, rr2.base) ("first".toUTF8, zero)
    , equal "noise transport empty 1" (tp1, rr3.base) (.empty, zero)
    , equal "noise transport reverse direction" rp0 "reply".toUTF8
    , holds "noise transport rejects cross direction" (ir0.openRaw tn0.tail tc0).isNone
    , holds "noise transport rejects flipped body" (rr0.openRaw tn0.tail (flipAt tc0 0)).isNone
    , holds "noise transport rejects flipped tag"
        (rr0.openRaw tn0.tail (flipAt tc0 (tc0.size - 1))).isNone
    , holds "noise transport rejects wrong tail" (rr0.openRaw tn1.tail tc0).isNone
    , holds "noise transport rejects empty cipher" (rr0.openRaw tn0.tail .empty).isNone
    , holds "noise transport rejects 15-byte cipher"
        (rr0.openRaw tn0.tail ⟨Array.replicate 15 0⟩).isNone
    , holds "noise transport openWire wrong type"
        (rr0.openWire (α := UInt32) tn2.tail tbox2.cipher).isNone
    , equal "noise window edge nonce" nEdge (zero.add threshold)
    , equal "noise window stays at 2 * step" (pEdge, rrEdge.base) ("edge".toUTF8, zero)
    , equal "noise window advances past 2 * step"
        (pCross, rrCross.base) ("cross".toUTF8, zero.add nonceWindowStep.toNat)
    , equal "noise window stays after advance" (pNext, rrNext.base) ("next".toUTF8, rrCross.base)
    , equal "noise window keeps recent packet"
        (pEdgeAgain, rrEdgeAgain.base) ("edge".toUTF8, rrCross.base)
    , holds "noise window rejects packet behind base" (rrCross.openRaw tn0.tail tc0).isNone
    , equal "PublicKey Ord is unsigned" (compare pk7f pk80, compare pk80 pk7f, compare pk7f pk7f)
        (.lt, .gt, .eq)
    , equal "blake2b of empty" (blake2b ByteArray.empty)
        ⟨fixed ("786a02f742015903c6c6fd852552d272912f4740e15847618a86e217f71f5419"
          ++ "d25e1031afee585313896444934eb04b903a685b1448b755d56f701afe9be2ce")⟩
    , equal "blake2b of abc" (blake2b "abc".toUTF8)
        ⟨fixed ("ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d1"
          ++ "7d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923")⟩ ]

def main : IO UInt32 := do
  let fresh ← Sodium.freshEntropy
  let again ← Sodium.freshEntropy
  let (first, entropy) := (seed 1).bytes 16
  let (second, _) := entropy.bytes 16
  let (key, _) := (seed 1).secretKey (role := .node)
  let (sameKey, _) := (seed 1).secretKey (role := .node)
  let (otherKey, _) := (seed 2).secretKey (role := .node)
  let keyPub : PublicKey ByteArray .node := key.publicKey
  let samePub : PublicKey ByteArray .node := sameKey.publicKey
  let otherPub : PublicKey ByteArray .node := otherKey.publicKey
  let (u1, eu) := (seed 1).u64
  let (u2, _) := eu.u64
  run <|
    [ equal "public key" aliceSecret.publicKey alicePublic
    , equal "public key of the peer" bobSecret.publicKey bobPublic
    , equal "secret bytes" (Sodium.secretToBytes aliceSecret)
        (bytes "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a")
    , holds "shared key" sealing.isSome
    , holds "channel checks ran" channelChecks.isSome
    , holds "onion checks ran" onionChecks.isSome
    , holds "noise checks ran" noiseChecks.isSome
    , holds "no shared key with a zero public key"
        (aliceSecret.shared (PublicKey.zero (β := ByteArray) .node)).isNone
    , equal "same seed, same bytes" ((seed 1).bytes 16).1 first
    , holds "next draw differs" (first != second)
    , holds "other seed differs" (((seed 2).bytes 16).1 != first)
    , equal "draw size" ((seed 1).bytes 100).1.data.size 100
    , holds "u64 draws differ" (u1 != u2)
    , holds "below limit" (((seed 1).below 10).1 < 10)
    , equal "below zero" ((seed 1).below 0).1 0
    , equal "same seed, same key" keyPub samePub
    , holds "other seed, other key" (keyPub != otherPub)
    , holds "fresh entropy differs" ((fresh.bytes 32).1 != (again.bytes 32).1) ]
    ++ sealing.getD []
    ++ channelChecks.getD []
    ++ nonceChecks
    ++ onionChecks.getD []
    ++ authChecks
    ++ noiseChecks.getD []
