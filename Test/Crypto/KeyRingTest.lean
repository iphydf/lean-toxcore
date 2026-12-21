import Test.Check
import Test.FakeCrypto
import Tox.Crypto.KeyRing

/-! Unit tests for `KeyRing` and `Test.FakeCrypto` parity. -/

open Tox Tox.Crypto Test
open scoped Test.FakeCrypto

abbrev Ring := KeyRing ByteArray FakeCrypto.Secret
abbrev Ent := Entropy ByteArray FakeCrypto.Secret

def peerKey (n : Nat) : PublicKey ByteArray .node :=
  let v := (n + 1).toUInt64
  let raw := (Codec.u64 (β := ByteArray)).encode v ++ (Bytes.zero 24).data
  ⟨(Fixed.of? raw).getD (Fixed.zero 32)⟩

def flipAt (b : ByteArray) (i : Nat) : ByteArray :=
  if h : i < b.size then b.set i (b[i] ^^^ 1) h else b

def basicChecks : Option (List Check) := do
  let e := FakeCrypto.entropyOfNat 1
  let (nodeSk, e) := e.secretKey (role := .node)
  let (idSk, e) := e.secretKey (role := .identity)
  let (otherSk, e) := e.secretKey (role := .node)
  let kr : Ring := .empty
  let (nh, nodePk, kr) := kr.insertBox .node nodeSk
  let (ih, idPk, kr) := kr.insertBox .identity idSk
  let (oh, otherPk, kr) := kr.insertBox .node otherSk
  let (gh, gSpk, gBpk, kr, e) := kr.createGroupKey e
  let (msh, mbh, mSpk, mBpk, kr, e) := kr.createMemberKey e
  let msg := "hello keyring".toUTF8
  let (sealed1?, kr, e) := kr.sealFresh nh idPk msg e
  let (n1, c1) ← sealed1?
  let sizeAfterFirst := kr.cacheSize
  let (sealed2?, kr, e) := kr.sealFresh nh idPk msg e
  let (n2, _) ← sealed2?
  let sizeAfterHit := kr.cacheSize
  let idxBeforeZero := e.index
  let (zeroSealed?, kr, e) := kr.sealFresh nh (PublicKey.zero .node) msg e
  let idxAfterZero := e.index
  let sizeAfterZero := kr.cacheSize
  let (opened, kr) := kr.openRaw ih nodePk n1 c1
  let sizeAfterOpen := kr.cacheSize
  let (wrongPeer, kr) := kr.openRaw ih otherPk n1 c1
  let (wrongHandle, kr) := kr.openRaw oh nodePk n1 c1
  let (wrongNonce, kr) := kr.openRaw ih nodePk n2 c1
  let (tampered, kr) := kr.openRaw ih nodePk n1 (flipAt c1 0)
  let (short, kr) := kr.openRaw ih nodePk n1 .empty
  let sizeAfterFailedOpens := kr.cacheSize
  let gSig ← kr.sign gh msg
  let mSig ← kr.sign msh msg
  let expNode ← kr.exportBox? nh
  let expGroup ← kr.exportSign? gh
  let expMemberSign ← kr.exportSign? msh
  let expMemberBox ← kr.exportBox? mbh
  let (gh2, gSpk2, gBpk2, kr2) := (KeyRing.empty : Ring).importGroupKey expGroup
  let (_, _, mSpk2, mBpk2, kr2) := kr2.importMemberKey expMemberSign
  let gSig2 ← kr2.sign gh2 msg
  let krNoGroup := kr.dropGroup gh
  -- Also exercise KeyRing.sealOnion3 and KeyRing.sealOnionData.
  let (k2, e) := e.sharedKey
  let (k3, e) := e.sharedKey
  let (on3?, kr, e) := kr.sealOnion3 nh otherPk k2 k3 "s3".toUTF8 id id e
  let (on3N, on3C) ← on3?
  let (on3P1, kr) := kr.openRaw oh nodePk on3N on3C
  let on3P2 ← (← on3P1) |> k2.openRaw on3N
  let on3P3 ← k3.openRaw on3N on3P2
  let (dataSk, e) := e.secretKey (role := .data)
  let (contactSk, e) := e.secretKey (role := .identity)
  let contactPk : PublicKey ByteArray .identity := contactSk.publicKey
  let (od?, _, _) := kr.sealOnionData ih contactPk "inner".toUTF8 id #[dataSk.publicKey] e
  let (odN, odBoxes) ← od?
  let (eph, odOuter) ← (← odBoxes[0]?)
  let odMid ← (← dataSk.shared eph).openRaw odN odOuter
  let odIn ← (← contactSk.shared idPk).openRaw odN odMid
  some
    [ equal "boxCount" kr.boxCount 4
    , equal "signCount" kr.signCount 2
    , equal "node boxPublic?" (kr.boxPublic? nh) (some nodePk)
    , equal "identity boxPublic?" (kr.boxPublic? ih) (some idPk)
    , equal "group signPublic?" (kr.signPublic? gh) (some gSpk)
    , equal "group box key matches" gSpk.boxKey (some gBpk)
    , equal "member signPublic?" (kr.signPublic? msh) (some mSpk)
    , equal "member boxPublic?" (kr.boxPublic? mbh) (some mBpk)
    , equal "member box key matches" mSpk.boxKey (some mBpk)
    , equal "cache grows on miss" sizeAfterFirst 1
    , equal "cache stable on hit" sizeAfterHit 1
    , holds "sealFresh draws distinct nonces" (n1 != n2)
    , holds "zero peer rejected" zeroSealed?.isNone
    , equal "zero peer keeps entropy" idxAfterZero idxBeforeZero
    , equal "zero peer not cached" sizeAfterZero sizeAfterHit
    , equal "openRaw round-trip" opened (some msg)
    , equal "openRaw caches on success" sizeAfterOpen 2
    , equal "openRaw failed attempts not cached" sizeAfterFailedOpens sizeAfterOpen
    , equal "openRaw wrong peer" wrongPeer none
    , equal "openRaw wrong handle" wrongHandle none
    , equal "openRaw wrong nonce" wrongNonce none
    , equal "openRaw tampered" tampered none
    , equal "openRaw short" short none
    , holds "group signature verifies" (gSpk.verify msg gSig)
    , holds "group signature rejects other msg" (!gSpk.verify "nope".toUTF8 gSig)
    , holds "member signature verifies" (mSpk.verify msg mSig)
    , holds "exportBox? node matches" (expNode.secret == nodeSk.secret)
    , equal "exportBox? member matches"
        (expMemberBox.publicKey : PublicKey ByteArray .member) mBpk
    , equal "re-imported group keys match" (gSpk2, gBpk2, gSig2) (gSpk, gBpk, gSig)
    , equal "re-imported member keys match" (mSpk2, mBpk2) (mSpk, mBpk)
    , equal "dropGroup clears signPublic?" (krNoGroup.signPublic? gh) none
    , equal "dropGroup clears sign" (krNoGroup.sign gh msg) none
    , holds "dropGroup clears exportSign?" (krNoGroup.exportSign? gh).isNone
    , equal "dropGroup decrements signCount" krNoGroup.signCount 1
    , equal "KeyRing sealOnion3 round-trip" on3P3 "s3".toUTF8
    , equal "KeyRing sealOnionData round-trip" odIn "inner".toUTF8 ]

def touchPeers (kr : Ring) (h : BoxHandle r) (start count : Nat) : Ring :=
  let (kr', _) := (List.range count).foldl (init := (kr, FakeCrypto.entropyOfNat 999))
    fun (kr, e) i =>
      let (_, kr', e') := kr.sealFresh h (peerKey (start + i)) .empty e
      (kr', e')
  kr'

def failOpenPeers (kr : Ring) (h : BoxHandle r) (start count : Nat) : Ring :=
  let dummy : Nonce ByteArray := ⟨Fixed.zero 24⟩
  (List.range count).foldl (init := kr) fun kr i =>
    (kr.openRaw h (peerKey (start + i)) dummy .empty).2

def cacheChecks : Option (List Check) := do
  let e := FakeCrypto.entropyOfNat 2
  let (nodeSk, e) := e.secretKey (role := .node)
  let (nh, _, kr0) := (KeyRing.empty : Ring).insertBox .node nodeSk
  let krFailed600 := failOpenPeers kr0 nh 0 600
  let kr600 := touchPeers kr0 nh 0 600
  let (reSeal?, kr601, e) := kr600.sealFresh nh (peerKey 0) "hi".toUTF8 e
  -- Observe LRU eviction through dropMember: bh1 holds the oldest entry.
  let (sh1, bh1, _, bpk1, krLru, e) := kr0.createMemberKey e
  let krLru := touchPeers krLru bh1 0 1
  let krLru := touchPeers krLru nh 1 (maxSharedCache - 1)
  let krAfterBadStranger := failOpenPeers krLru nh maxSharedCache 5
  let krAfterBadRefresh := touchPeers (failOpenPeers krLru bh1 0 1) nh maxSharedCache 1
  let peer0Sk : SecretKey FakeCrypto.Secret .node := ⟨⟨(peerKey 0).bytes⟩⟩
  let peer0Shared ← peer0Sk.shared bpk1
  let (goodN, goodC, e) := peer0Shared.sealFreshRaw "ping".toUTF8 e
  let (goodOpen?, krGoodHit) := krLru.openRaw bh1 (peerKey 0) goodN goodC
  let krGoodRefreshed := touchPeers krGoodHit nh maxSharedCache 1
  let krEvicted := touchPeers krLru nh maxSharedCache 1
  let krRefreshed := touchPeers (touchPeers krLru bh1 0 1) nh maxSharedCache 1
  -- Check that dropMember removes cached entries for the dropped member and keeps the rest.
  let (shA, bhA, _, bpkA, krDrop, e) := kr0.createMemberKey e
  let (shB, bhB, spkB, bpkB, krDrop, e) := krDrop.createMemberKey e
  let krDrop := touchPeers krDrop bhA 100 5
  let krDrop := touchPeers krDrop bhB 200 3
  let krDrop := touchPeers krDrop nh 300 2
  let beforeDrop := krDrop.cacheSize
  let krAfter := krDrop.dropMember shA bhA
  let afterDrop := krAfter.cacheSize
  let krRetouch := touchPeers (touchPeers krAfter bhB 200 3) nh 300 2
  let (deadSeal?, krDead, e) := krAfter.sealFresh bhA (peerKey 100) "x".toUTF8 e
  let (deadOpen?, _) := krDead.openRaw bhA (peerKey 100) ⟨Fixed.zero 24⟩ .empty
  let (liveSeal?, krLive, _) := krAfter.sealFresh bhB bpkA "ok".toUTF8 e
  let krRefilled := touchPeers krAfter nh 1000 520
  some
    [ equal "maxSharedCache is 512" maxSharedCache 512
    , equal "600 failed opens leave cache empty" krFailed600.cacheSize 0
    , equal "600 strangers bounded at 512" kr600.cacheSize 512
    , holds "evicted peer still usable" reSeal?.isSome
    , equal "re-derived peer keeps cap 512" kr601.cacheSize 512
    , equal "LRU full before overflow" krLru.cacheSize 512
    , equal "failed open does not evict oldest" (krAfterBadStranger.dropMember sh1 bh1).cacheSize 511
    , equal "failed open does not refresh oldest" (krAfterBadRefresh.dropMember sh1 bh1).cacheSize 512
    , equal "valid open on cached entry succeeds" goodOpen? (some "ping".toUTF8)
    , equal "valid open refreshes oldest" (krGoodRefreshed.dropMember sh1 bh1).cacheSize 511
    , equal "LRU evicts untouched oldest" (krEvicted.dropMember sh1 bh1).cacheSize 512
    , equal "LRU keeps refreshed entry" (krRefreshed.dropMember sh1 bh1).cacheSize 511
    , equal "cache before dropMember" beforeDrop 10
    , equal "dropMember evicts 5 member entries" afterDrop 5
    , equal "dropMember keeps other cached entries" krRetouch.cacheSize 5
    , equal "dropMember counts" (krAfter.boxCount, krAfter.signCount) (2, 1)
    , equal "dropMember clears boxPublic?" (krAfter.boxPublic? bhA) none
    , equal "dropMember clears signPublic?" (krAfter.signPublic? shA) none
    , holds "dropMember clears exportBox?" (krAfter.exportBox? bhA).isNone
    , holds "dropMember clears exportSign?" (krAfter.exportSign? shA).isNone
    , equal "dropMember clears sign" (krAfter.sign shA "x".toUTF8) none
    , holds "dropMember rejects sealFresh" deadSeal?.isNone
    , equal "dropMember rejects openRaw" deadOpen? none
    , equal "dropMember keeps other member"
        (krAfter.signPublic? shB, krAfter.boxPublic? bhB) (some spkB, some bpkB)
    , holds "other member still seals" liveSeal?.isSome
    , equal "other member cache entry added" krLive.cacheSize 6
    , equal "refill after dropMember stays at 512" krRefilled.cacheSize 512 ]

def fakeCryptoChecks : Option (List Check) := do
  let e1 := FakeCrypto.entropyOfNat 42
  let e1Again := FakeCrypto.entropyOfNat 42
  let e2 := FakeCrypto.entropyOfNat 43
  let (aSk, e1) := e1.secretKey (role := .node)
  let (bSk, e1) := e1.secretKey (role := .identity)
  let aPk : PublicKey ByteArray .node := aSk.publicKey
  let bPk : PublicKey ByteArray .identity := bSk.publicKey
  let ab ← aSk.shared bPk
  let ba ← bSk.shared aPk
  let zeroSk : SecretKey FakeCrypto.Secret .node := ⟨⟨Fixed.zero 32⟩⟩
  let (n, c, e1) := ab.sealFreshRaw "parity".toUTF8 e1
  let (nOther, e1) := e1.nonce
  let (wrong, e1) := e1.sharedKey
  let (ssk, e1) := e1.signSecretKey (role := .member)
  let spk : SignPublicKey ByteArray .member := ssk.publicKey
  let sig := ssk.sign "msg".toUTF8
  let badSig : Signature ByteArray := ⟨(Fixed.of? (flipAt sig.bytes.data 0)).getD default⟩
  let zeroSpk : SignPublicKey ByteArray .member := ⟨Fixed.zero 32⟩
  let (ak1, e1) := e1.authKey
  let (ak2, _) := e1.authKey
  let tag := ak1.sign "mac".toUTF8
  let badTag : Tag32 ByteArray := ⟨(Fixed.of? (flipAt tag.bytes.data 0)).getD default⟩
  let k0 : PublicKey ByteArray .node := ⟨Fixed.zero 32⟩
  let k1 : PublicKey ByteArray .node :=
    ⟨(Fixed.of? (ByteArray.mk #[0x01] ++ (Bytes.zero 31).data)).getD default⟩
  let k2 : PublicKey ByteArray .node :=
    ⟨(Fixed.of? (ByteArray.mk #[0x80] ++ (Bytes.zero 31).data)).getD default⟩
  let idA : PublicKey ByteArray .identity :=
    ⟨(Fixed.of? ((Codec.u64 (β := ByteArray)).encode 10 ++ (Bytes.zero 24).data)).getD default⟩
  let idB : PublicKey ByteArray .identity :=
    ⟨(Fixed.of? ((Codec.u64 (β := ByteArray)).encode 3 ++ (Bytes.zero 24).data)).getD default⟩
  let allFf : Nonce ByteArray := ⟨⟨⟨Array.replicate 24 0xff⟩, by simp [WireBytes.size, ByteArray.size]⟩⟩
  let seedBytes := Bytes.zero 32
  some
    [ holds "shared is commutative" (ab.secret == ba.secret)
    , holds "shared rejects zero public key"
        (aSk.shared (PublicKey.zero (β := ByteArray) .node)).isNone
    , holds "shared rejects zero secret key" (zeroSk.shared bPk).isNone
    , equal "seal adds macSize" c.size (6 + macSize)
    , equal "open with peer shared" (ba.openRaw n c) (some "parity".toUTF8)
    , equal "open rejects wrong key" (wrong.openRaw n c) none
    , equal "open rejects wrong nonce" (ba.openRaw nOther c) none
    , equal "open rejects tampered tag" (ba.openRaw n (flipAt c 0)) none
    , equal "open rejects tampered body" (ba.openRaw n (flipAt c (c.size - 1))) none
    , equal "open rejects short" (ba.openRaw n ⟨Array.replicate 15 0⟩) none
    , holds "sign verifies" (spk.verify "msg".toUTF8 sig)
    , holds "sign rejects wrong msg" (!spk.verify "other".toUTF8 sig)
    , holds "sign rejects tampered sig" (!spk.verify "msg".toUTF8 badSig)
    , equal "signBox parity"
        (some ((ssk.boxKey (β := ByteArray)).publicKey : PublicKey ByteArray .member)) spk.boxKey
    , equal "signBoxPublic rejects zero" zeroSpk.boxKey none
    , holds "sha256 distinguishes inputs" (sha256 "a".toUTF8 != sha256 "b".toUTF8)
    , holds "sha512 distinguishes inputs" (sha512 "a".toUTF8 != sha512 "b".toUTF8)
    , holds "mac verifies" (ak1.verify tag "mac".toUTF8)
    , holds "mac rejects wrong key" (!ak2.verify tag "mac".toUTF8)
    , holds "mac rejects wrong msg" (!ak1.verify tag "other".toUTF8)
    , holds "mac rejects tampered tag" (!ak1.verify badTag "mac".toUTF8)
    , equal "xorDistance" (k0.compareDistance k1 k2) .lt
    , equal "bucketIndex? equal" (k0.bucketIndex? k0) none
    , equal "bucketIndex? bit 0" (k0.bucketIndex? k2) (some 0)
    , equal "bucketIndex? bit 7" (k0.bucketIndex? k1) (some 7)
    , equal "firstByte" k2.firstByte 0x80
    , equal "keyXor" (Primitives.keyXor k1.bytes k2.bytes ⟨0, by decide⟩) 0x81
    , equal "xorChecksum" (xorChecksum (ByteArray.mk #[0x12, 0x34, 0x02, 0x04])) 0x3010
    , equal "fingerprint zero" k0.fingerprint 0
    , equal "prefix64" idA.prefix64 10
    , equal "ringDistance" (idA.ringDistance idB) 7
    , equal "nonceAdd wrap" (allFf.add 1) ⟨Fixed.zero 24⟩
    , equal "nonceTail" allFf.tail 0xffff
    , equal "entropyOfNat deterministic"
        (e1Again.bytes 16).1 ((FakeCrypto.entropyOfNat 42).bytes 16).1
    , holds "entropyOfNat distinct seeds"
        (((FakeCrypto.entropyOfNat 42).bytes 16).1 != (e2.bytes 16).1)
    , equal "entropyOfSeed deterministic"
        ((FakeCrypto.entropyOfSeed seedBytes).u64).1
        ((FakeCrypto.entropyOfSeed seedBytes).u64).1 ]

def noiseAndMaskChecks : Option (List Check) := do
  let e := FakeCrypto.entropyOfNat 77
  let (idSk, e) := e.secretKey (role := .identity)
  let (peerSk, e) := e.secretKey (role := .session)
  let (respSk, e) := e.secretKey (role := .identity)
  let (ih, idPk, kr) := (KeyRing.empty : Ring).insertBox .identity idSk
  let peerPk : PublicKey ByteArray .session := peerSk.publicKey
  let respPk : PublicKey ByteArray .identity := respSk.publicKey
  let s0 := Noise.initialize "prologue".toUTF8 respPk
  let (ckRing, kRing) ← kr.mixKey ih peerPk s0.ck
  let (ckDirect, kDirect) ← Noise.mixKeyWith idSk peerPk s0.ck
  let (sPeer, kPeer) ← Noise.mixKey peerSk idPk s0
  let sRing : Noise.Symmetric ByteArray FakeCrypto.Secret := { s0 with ck := ckRing }
  let (ct, sRing1) := Noise.encryptAndHash kRing "hello".toUTF8 sRing
  let (pt, sPeer1) ← Noise.decryptAndHash kPeer ct sPeer
  let (k1, k2) := Noise.split sRing1
  let (pk1, pk2) := Noise.split sPeer1
  let (tn, tct, _) := (NoiseSender.start (β := ByteArray) k1).sealRaw "data".toUTF8
  let (tpt, _) ← (NoiseReceiver.start (β := ByteArray) pk1).openRaw tn.tail tct
  -- Domain separation between seal, aeadSeal, and xchachaSeal.
  let boxShared : SharedKey FakeCrypto.Secret := ⟨k1.secret⟩
  let (bn, bct, _) := boxShared.sealFreshRaw "data".toUTF8 e
  let xAb ← Primitives.x25519 idSk.secret peerPk.bytes
  let xBa ← Primitives.x25519 peerSk.secret idPk.bytes
  let shAb ← Primitives.shared idSk.secret peerPk.bytes
  -- Byte 31 top-bit masking for X25519 keys (Ed25519 signPublic stays unmasked).
  let highOnlyBytes : Fixed ByteArray 32 :=
    ⟨(Bytes.zero 31).data.push 0x80, by simp [WireBytes.size, Bytes.zero, ByteArray.size]⟩
  let highOnlySk : SecretKey FakeCrypto.Secret .identity := ⟨⟨highOnlyBytes⟩⟩
  let highBytes : Fixed ByteArray 32 :=
    ⟨⟨Array.replicate 32 0xff⟩, by simp [WireBytes.size, ByteArray.size]⟩
  let highSk : SecretKey FakeCrypto.Secret .identity := ⟨⟨highBytes⟩⟩
  let highPk : PublicKey ByteArray .identity := highSk.publicKey
  let highSignSk : SignSecretKey FakeCrypto.Secret .member := ⟨⟨highBytes⟩⟩
  let highSignPk : SignPublicKey ByteArray .member := highSignSk.publicKey
  let highBoxPk ← highSignPk.boxKey
  let highAb ← highSk.shared peerPk
  let highBa ← peerSk.shared highPk
  let highXAb ← Primitives.x25519 highSk.secret peerPk.bytes
  let highXBa ← Primitives.x25519 peerSk.secret highPk.bytes
  let allMasked := (List.range 32).all fun i =>
    let (sk, _) := (FakeCrypto.entropyOfNat (100 + i)).secretKey (role := .identity)
    let pk : PublicKey ByteArray .identity := sk.publicKey
    Primitives.keyByte pk.bytes ⟨31, by decide⟩ < 128
  some
    [ holds "KeyRing.mixKey matches Noise.mixKeyWith"
        (ckRing.parts == ckDirect.parts && kRing.secret == kDirect.secret)
    , holds "KeyRing.mixKey matches peer Noise.mixKey"
        (ckRing.parts == sPeer.ck.parts && kRing.secret == kPeer.secret)
    , holds "KeyRing.mixKey rejects zero peer"
        (kr.mixKey ih (PublicKey.zero (β := ByteArray) .session) s0.ck).isNone
    , holds "KeyRing.mixKey rejects missing handle"
        ((KeyRing.empty : Ring).mixKey ih peerPk s0.ck).isNone
    , equal "KeyRing.mixKey leaves cache empty" kr.cacheSize 0
    , equal "fake noise handshake round-trip" (pt, sRing1.hash == sPeer1.hash) ("hello".toUTF8, true)
    , holds "fake noise decrypt rejects wrong AD"
        (Noise.decryptAndHash kPeer ct (Noise.mixHash "x".toUTF8 sPeer)).isNone
    , holds "fake noise decrypt rejects tamper"
        (Noise.decryptAndHash kPeer (flipAt ct 0) sPeer).isNone
    , holds "fake noise split matches and differs"
        (k1.secret == pk1.secret && k2.secret == pk2.secret && k1.secret != k2.secret)
    , equal "fake noise transport round-trip" tpt "data".toUTF8
    , holds "fake noise transport rejects wrong key"
        ((NoiseReceiver.start (β := ByteArray) pk2).openRaw tn.tail tct).isNone
    , holds "fake noise transport rejects wrong nonce"
        ((NoiseReceiver.start (β := ByteArray) pk1).openRaw (tn.tail + 1) tct).isNone
    , equal "fake xchachaOpen rejects box ciphertext"
        (Primitives.xchachaOpen k1.secret bn.bytes bct) none
    , equal "fake aeadOpen rejects box ciphertext"
        (Primitives.aeadOpen k1.secret bn.bytes.data bct) none
    , equal "fake aeadOpen rejects xchacha ciphertext"
        (Primitives.aeadOpen k1.secret tn.bytes.data tct) none
    , equal "fake box open rejects xchacha ciphertext"
        (boxShared.openRaw tn tct) none
    , holds "fake x25519 commutative and distinct from shared"
        (xAb == xBa && xAb != shAb)
    , holds "fake blake2b distinct from sha512"
        (blake2b "a".toUTF8 != sha512 "a".toUTF8 && blake2b "a".toUTF8 != blake2b "b".toUTF8)
    , equal "fake publicKey masks byte 31"
        (Primitives.keyByte highPk.bytes ⟨31, by decide⟩) 0x7f
    , equal "fake signPublic stays unmasked"
        (Primitives.keyByte highSignPk.bytes ⟨31, by decide⟩) 0xff
    , holds "fake signBoxPublic masks byte 31"
        (Primitives.keyByte highBoxPk.bytes ⟨31, by decide⟩ < 128)
    , equal "fake high-bit signBox parity"
        (some ((highSignSk.boxKey (β := ByteArray)).publicKey : PublicKey ByteArray .member))
        (some highBoxPk)
    , holds "fake high-bit-only secret rejected by shared"
        (highOnlySk.shared peerPk).isNone
    , holds "fake high-bit-only secret rejected by x25519"
        (Primitives.x25519 highOnlySk.secret peerPk.bytes).isNone
    , holds "fake shared commutative with high-bit secret" (highAb.secret == highBa.secret)
    , holds "fake x25519 commutative with high-bit secret" (highXAb == highXBa)
    , holds "fake random public keys all masked" allMasked ]

def main : IO UInt32 :=
  run <|
    [ holds "basic checks ran" basicChecks.isSome
    , holds "cache checks ran" cacheChecks.isSome
    , holds "fakeCrypto checks ran" fakeCryptoChecks.isSome
    , holds "noiseAndMask checks ran" noiseAndMaskChecks.isSome ]
    ++ basicChecks.getD []
    ++ cacheChecks.getD []
    ++ fakeCryptoChecks.getD []
    ++ noiseAndMaskChecks.getD []
