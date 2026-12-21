import Proof.Handshake
import Test.Check
import Test.FakeCrypto

/-!
Smoke tests for `CookieJar`, `Handshake`, `NoiseIk`, monadic `Cookie` handlers,
`isOurs` and `selfIdentity` guards, `Session.onHandshakeUnconfirmed` A-B-A
rekeying, mid-term signature slicing, `Messaging.contactRequestCodec`
cross-protocol decoding, `publicKey` byte 31 masking, and `CounterSender` /
`WindowedReceiver` on both `FakeCrypto` and `SymBytes`.
-/

namespace Test.Proof.SymbolicTest

open Tox Tox.Crypto Tox.Framework Tox.Session _root_.Proof

private def suite {β σ : Type} [WireBytes β] [Primitives β σ]
    (name : String) (e0 : Entropy β σ) : List Test.Check :=
  let (idA, e) := e0.secretKey (role := .identity)
  let (idB, e) := e.secretKey (role := .identity)
  let (idM, e) := e.secretKey (role := .identity)
  let (dhtA, e) := e.secretKey (role := .node)
  let (dhtB, e) := e.secretKey (role := .node)
  let (sessA, e) := e.secretKey (role := .session)
  let (sessB, e) := e.secretKey (role := .session)
  let (ckA, e) := e.sharedKey
  let (ckB, e) := e.sharedKey
  let (seedA, e) := e.nonceSeed
  let (seedB, e) := e.nonceSeed
  let (sigSk, e) := e.signSecretKey (role := .member)
  let (echo, e) := e.u64
  let now : Time := Time.ofSeconds 1000
  let jarA : CookieJar σ := ⟨ckA⟩
  let jarB : CookieJar σ := ⟨ckB⟩
  let pubIdA : PublicKey β .identity := idA.publicKey
  let pubIdB : PublicKey β .identity := idB.publicKey
  let pubDhtA : PublicKey β .node := dhtA.publicKey
  let pubDhtB : PublicKey β .node := dhtB.publicKey
  let pubSessA : PublicKey β .session := sessA.publicKey
  let pubSessB : PublicKey β .session := sessB.publicKey
  let msg := WireBytes.ofBytes (β := β) "hello tox".toUTF8

  -- Cookie request and response (A to B).
  let (req?, e) :=
    match dhtA.shared pubDhtB with
    | none => (none, e)
    | some sh =>
      let (n, sealed, e) := sh.sealFresh (CookieRequestContents.mk pubIdA echo) e
      (some (CookieRequest.mk pubDhtA n sealed), e)
  let (resp?, e) :=
    match req? with
    | none => (none, e)
    | some req => jarB.answerWith now dhtB pubIdB req e
  let cookieB? : Option (Cookie β) := do
    let resp ← resp?
    let sh ← dhtA.shared pubDhtB
    let ans ← resp.payload.open sh resp.nonce
    guard (ans.echo == echo)
    some ans.cookie

  -- Self-reflected cookie request (B to A, sender swapped to pubDhtA).
  let (selfResp?, e) :=
    match dhtB.shared pubDhtA with
    | none => (none, e)
    | some sh =>
      let (n, sealed, e) := sh.sealFresh (CookieRequestContents.mk pubIdB echo) e
      jarB.answerWith now dhtB pubIdB ⟨pubDhtA, n, sealed⟩ e

  -- Handshake (A to B) through full SessionPacket wire encoding.
  let (hs?, e) :=
    match cookieB? with
    | none => (none, e)
    | some ck => makeHandshakeWith jarA now idA ck seedA.base pubSessA pubIdB pubDhtB e
  let hsWire? := hs?.map fun hs => Wire.encode (β := β) (SessionPacket.handshake hs)
  let hsDec? : Option (Handshake β) := do
    let wire ← hsWire?
    match Wire.decode (β := β) (α := SessionPacket β) wire with
    | some (.handshake hs) => some hs
    | _ => none
  let opened? := hsDec?.bind (openHandshakeWith jarB idB now)
  let wrongId? := hsDec?.bind (openHandshakeWith jarB idM now)

  -- Self-cookie and self-peer guards on makeHandshakeWith and openHandshakeWith.
  let (ownBlocked?, e) :=
    match cookieB? with
    | none => (none, e)
    | some ck => makeHandshakeWith jarB now idB ck seedB.base pubSessB pubIdA pubDhtA e
  let (unguarded?, e) :=
    match cookieB? with
    | none => (none, e)
    | some ck => makeHandshakeUnguarded jarB now idB ck seedB.base pubSessB pubIdA pubDhtA e
  let unguardedOpened? := unguarded?.bind (openHandshakeWith jarB idB now)
  let (selfPeerBlocked?, e) :=
    match cookieB? with
    | none => (none, e)
    | some ck => makeHandshakeWith jarA now idA ck seedA.base pubSessA pubIdA pubDhtA e
  let (selfCookie?, e) := jarB.makeWith now pubIdB pubDhtA e
  let (selfHs?, e) :=
    match selfCookie? with
    | none => (none, e)
    | some ck => makeHandshakeUnguarded jarB now idB ck seedB.base pubSessB pubIdB pubDhtA e
  let selfHsOpened? := selfHs?.bind (openHandshakeWith jarB idB now)

  -- CountedSender and WindowedReceiver (sequential, plus wraparound and window advance).
  let dc : DataContents β := ⟨0, 1, WireBytes.push (WireBytes.empty (β := β)) 64 ++ msg⟩
  let seqOk : Bool :=
    match sessA.shared pubSessB, opened?.bind (fun o => sessB.shared o.sessionKey), opened? with
    | some shAB, some shBA, some o =>
      let sender := CounterSender.start shAB seedA
      let (n0, sealed0, sender1) := sender.sealWire dc
      let (n1, sealed1, _) := sender1.sealWire dc
      let recv := WindowedReceiver.start shBA o.baseNonce
      let wire0 := Wire.encode (β := β) (SessionPacket.data ⟨n0.tail, sealed0.cipher⟩)
      match Wire.decode (β := β) (α := SessionPacket β) wire0 with
      | some (.data pkt0) =>
        match recv.openWire (α := DataContents β) pkt0.nonceTail pkt0.cipher with
        | some (got0, recv1) =>
          match recv1.openWire (α := DataContents β) n1.tail sealed1.cipher with
          | some (got1, _) =>
            got0 == dc && got1 == dc && n0 != n1
              && (WindowedReceiver.start ckA o.baseNonce |>.openRaw n0.tail sealed0.cipher).isNone
          | none => false
        | none => false
      | _ => false
    | _, _, _ => false

  let wrapOk : Bool :=
    match sessA.shared pubSessB, sessB.shared pubSessA with
    | some shAB, some shBA =>
      let recvBase := seedA.base.add 65500
      let sendNonce := seedA.base.add (65500 + 50000)
      let cipher := Primitives.seal shAB.secret sendNonce.bytes (Wire.encode dc)
      let recv := WindowedReceiver.start shBA recvBase
      match recv.openWire (α := DataContents β) sendNonce.tail cipher with
      | some (got, recv') =>
        got == dc && recv'.base == recvBase.add nonceWindowStep.toNat
      | none => false
    | _, _ => false

  -- Mid-term signature slicing at byte 17 and Ed25519-to-X25519 key conversion.
  let sigPk : SignPublicKey β .member := sigSk.publicKey
  let sig := sigSk.sign msg
  let rejoined? := Fixed.of? (n := 64)
    (WireBytes.append (WireBytes.slice sig.bytes.data 0 17) (WireBytes.slice sig.bytes.data 17 64))
  let sigOk := rejoined?.any fun b => sigPk.verify msg ⟨b⟩
  let boxOk := sigPk.boxKey == some (sigSk.boxKey (β := β)).publicKey

  -- Contact request (227-byte message, 232-byte RequestBody) cross-protocol decode and open.
  let (frOk, e) :=
    match cookieB?, idA.shared pubIdB with
    | some ck, some idSh =>
      let nospam : Messaging.Nospam := Bytes.zero 4
      let pad19 : Fixed β 19 := Fixed.zero 19
      let fakeCk : Fixed β cookieSize := Fixed.zero cookieSize
      let frMsg :=
        WireBytes.append pad19.data
          (WireBytes.append pubSessA.bytes.data
            (WireBytes.append (sha512 ck.bytes.data).bytes.data fakeCk.data))
      let _addOp : Messaging.ClientOp β (Except Messaging.AddError Unit) :=
        .addContact ⟨pubIdB, nospam⟩ frMsg
      let frPayload := Messaging.contactRequestCodec.encode (nospam, frMsg)
      let frDecOk := Messaging.contactRequestCodec.decode frPayload == some (nospam, frMsg)
      let frPlain :=
        Wire.encode (⟨Messaging.onionContactRequest, frPayload⟩ : Wire.RequestBody β)
      let (nFr, frCt, e) := idSh.sealFreshRaw frPlain e
      let frOpened? := openHandshakeWith jarB idB now ⟨ck, nFr, ⟨frCt⟩⟩
      let ok := WireBytes.size frMsg == 227 && frDecOk
        && frOpened?.any fun (o : Opened β) => o.identity == pubIdA && o.sessionKey == pubSessA
      (ok, e)
    | _, _ => (false, e)

  -- Monadic Cookie handlers match pure counterparts under Program.runPure.
  let (nodeHB, _, krB0) := (KeyRing.empty (β := β) (σ := σ)).insertBox .node dhtB
  let (idHB, _, krB) := krB0.insertBox .identity idB
  let (idHA, _, krA) := (KeyRing.empty (β := β) (σ := σ)).insertBox .identity idA
  let clock : Clock := { now, unix := UnixTime.ofSeconds 1000 }
  let monadicOk : Bool :=
    match req?, cookieB? with
    | some req, some ck =>
      let ctxB : StepCtx β σ := { clock, entropy := e, keys := krB }
      let ctxA : StepCtx β σ := { clock, entropy := e, keys := krA }
      let ((mkRes, ()), ctxMk, evMk) :=
        Program.runPure (ε := Empty) (jarB.make pubIdA pubDhtA ()) ctxB
      let (mkPure, eMk) := jarB.makeWith now pubIdA pubDhtA e
      let ((ansRes, ()), ctxAns, evAns) :=
        Program.runPure (ε := Empty) (jarB.answer nodeHB pubIdB req ()) ctxB
      let (ansPure, eAns) := jarB.answerWith now dhtB pubIdB req e
      let ((hsRes, ()), ctxHs, evHs) :=
        Program.runPure (ε := Empty)
          (makeHandshake jarA idHA pubIdA ck seedA.base pubSessA pubIdB pubDhtB ()) ctxA
      let (hsPure, eHs) :=
        makeHandshakeWith jarA now idA ck seedA.base pubSessA pubIdB pubDhtB e
      let ((ownRes, ()), _, _) :=
        Program.runPure (ε := Empty)
          (makeHandshake jarB idHB pubIdB ck seedB.base pubSessB pubIdA pubDhtA ()) ctxB
      let openOk :=
        match hsRes with
        | some hs =>
          let ((opRes, ()), ctxOp, evOp) :=
            Program.runPure (ε := Empty) (openHandshake jarB idHB pubIdB hs ()) ctxB
          opRes == openHandshakeWith jarB idB now hs
            && ctxOp.entropy.index == e.index && evOp.isEmpty
        | none => false
      mkRes == mkPure && ctxMk.entropy.index == eMk.index && evMk.isEmpty
        && ansRes == ansPure && ctxAns.entropy.index == eAns.index && evAns.isEmpty
        && hsRes == hsPure && ctxHs.entropy.index == eHs.index && evHs.isEmpty
        && ownRes.isNone && openOk
    | _, _ => false

  -- Unconfirmed A-B-A rekeying keeps the outgoing nonce counter advancing.
  let (sessA2, e) := e.secretKey (role := .session)
  let (seedA2, e) := e.nonceSeed
  let pubSessA2 : PublicKey β .session := sessA2.publicKey
  let abaOk : Bool :=
    match sessB.shared pubSessA, hs?, opened? with
    | some shBA, some hs, some oA =>
      let u0 : Unconfirmed β σ :=
        { kind := .classic
            { sessionSecret := sessB
              sessionPub := pubSessB
              baseNonce := seedB.base
              peerSessionKey := pubSessA
              peerBaseNonce := seedA.base
              pending := { packet := hs } }
          channel := Channel.startClassic shBA seedB seedA.base
          lastRequest := now }
      let oA2 : Opened β := { oA with sessionKey := pubSessA2, baseNonce := seedA2.base }
      match u0.sealRequest with
      | some (pkt0, u1) =>
        match Session.onHandshakeUnconfirmed u1 jarB oA with
        | some (u1s, false) =>
          match Session.onHandshakeUnconfirmed u1s jarB oA2 with
          | some (u2, true) =>
            match Session.onHandshakeUnconfirmed u2 jarB oA with
            | some (u3, true) =>
              match u3.sealRequest with
              | some (pkt1, u4) =>
                u1s.channel.recvBase == u1.channel.recvBase
                  && u3.channel.nextNonce == seedB.base.add 1
                  && u4.channel.nextNonce == seedB.base.add 2
                  && pkt0.nonceTail != pkt1.nonceTail
              | none => false
            | _ => false
          | _ => false
        | _ => false
      | none => false
    | _, _, _ => false

  -- Noise IK handshake and two-way Channel transport through SessionPacket wire bytes.
  let (noiseInit?, e) :=
    match cookieB? with
    | none => (none, e)
    | some ck => NoiseIk.createInitiationWith jarA now idA ck pubIdB pubDhtB e
  let (noiseOwnBlocked?, e) :=
    match cookieB? with
    | none => (none, e)
    | some ck => NoiseIk.createInitiationWith jarB now idB ck pubIdA pubDhtA e
  let noiseInitWire? := noiseInit?.map fun (_, m) =>
    Wire.encode (β := β) (SessionPacket.noiseInit m)
  let noiseInitDec? : Option (NoiseInitiation β) := do
    let wire ← noiseInitWire?
    match Wire.decode (β := β) (α := SessionPacket β) wire with
    | some (.noiseInit m) => some m
    | _ => none
  let noiseOpened? := noiseInitDec?.bind (NoiseIk.openInitiationWith jarB idB pubDhtB now)
  let noiseWrongId? := noiseInitDec?.bind (NoiseIk.openInitiationWith jarB idM pubDhtB now)
  let (noiseResp?, _) :=
    match noiseOpened? with
    | none => (none, e)
    | some o => NoiseIk.respondWith jarB o e
  let noiseRespWire? := noiseResp?.map fun (r, _) =>
    Wire.encode (β := β) (SessionPacket.noiseResponse r)
  let noiseRespDec? : Option (NoiseResponse β) := do
    let wire ← noiseRespWire?
    match Wire.decode (β := β) (α := SessionPacket β) wire with
    | some (.noiseResponse r) => some r
    | _ => none
  let noiseChA? : Option (Channel β σ) := do
    let (initiator, _) ← noiseInit?
    let resp ← noiseRespDec?
    NoiseIk.openResponseWith jarA idA now pubIdB pubDhtB initiator resp
  let replyMsg := WireBytes.ofBytes (β := β) "reply tox".toUTF8
  let noiseTransportOk : Bool :=
    match noiseChA?, noiseResp?, opened? with
    | some chA, some (resp, chB), some oA =>
      let uNoise : Unconfirmed β σ :=
        { kind := .noise (some { packet := resp }), channel := chB, lastRequest := now }
      let rejectClassic := (Session.onHandshakeUnconfirmed uNoise jarB oA).isNone
      let rekeyNoop := (chA.rekey ckA seedA.base).handshake == .noise
        && (chA.rekey ckA seedA.base).nextNonce == Nonce.zero
      match chA.seal 0 0 64 msg with
      | some (pktAB, chA1) =>
        match Wire.decode (β := β) (α := SessionPacket β)
            (Wire.encode (β := β) (SessionPacket.data pktAB)) with
        | some (.data pktAB') =>
          match chB.open pktAB' with
          | .ok frameAB chB1 =>
            match chB1.seal 1 0 65 replyMsg with
            | some (pktBA, chB2) =>
              match Wire.decode (β := β) (α := SessionPacket β)
                  (Wire.encode (β := β) (SessionPacket.data pktBA)) with
              | some (.data pktBA') =>
                match chA1.open pktBA' with
                | .ok frameBA _ =>
                  rejectClassic && rekeyNoop
                    && chA.handshake == .noise && chB.handshake == .noise
                    && chA1.nextNonce == (Nonce.zero : Nonce β).add 1
                    && chB2.nextNonce == (Nonce.zero : Nonce β).add 1
                    && frameAB == ⟨0, 0, 64, msg⟩
                    && frameBA == ⟨1, 0, 65, replyMsg⟩
                | _ => false
              | _ => false
            | none => false
          | _ => false
        | _ => false
      | none => false
    | _, _, _ => false

  -- X25519 public keys have byte 31 < 128, while literal 0x80 stays 0x80.
  let idx31 : Fin 32 := ⟨31, by decide⟩
  let pubKeys : List (Fixed β 32) :=
    [ pubIdA.bytes, pubIdB.bytes, (idM.publicKey (β := β)).bytes
    , pubDhtA.bytes, pubDhtB.bytes, pubSessA.bytes, pubSessB.bytes, pubSessA2.bytes ]
  let pubByte31Ok : Bool :=
    pubKeys.all (fun k => Primitives.keyByte k idx31 < 128)
      && sigPk.boxKey.all (fun k => Primitives.keyByte k.bytes idx31 < 128)
  let highBitLit : Bytes 32 :=
    ⟨⟨Array.ofFn fun (i : Fin 32) => if i.val == 31 then 0x80 else 0⟩,
      by simp [ByteArray.size]⟩
  let litByte31Ok : Bool :=
    Primitives.keyByte (Fixed.ofLit (β := β) highBitLit) idx31 == 0x80

  -- Zero-copy trailed codec.
  let trailer : Fixed β 4 := Fixed.zero 4
  let tc : Codec β .toEnd (β × Fixed β 4) := Codec.trailed 4 Codec.rest (Codec.fixed 4)
  let trailedOk := tc.decode (tc.encode (msg, trailer)) == some (msg, trailer)

  [ Test.holds s!"{name}: low-order key rejected"
      (idA.shared (PublicKey.zero (β := β) .identity)).isNone
  , Test.holds s!"{name}: cookie issued" cookieB?.isSome
  , Test.holds s!"{name}: cookie isOurs matches jar"
      (cookieB?.any fun ck => jarB.isOurs ck && !jarA.isOurs ck)
  , Test.holds s!"{name}: cookie wrong jar rejected"
      (cookieB?.all fun ck => (jarA.open now ck).isNone)
  , Test.holds s!"{name}: cookie expired rejected"
      (cookieB?.all fun ck => (jarB.open (Time.ofSeconds 1016) ck).isNone)
  , Test.holds s!"{name}: cookie future rejected"
      (cookieB?.all fun ck => (jarB.open (Time.ofSeconds 999) ck).isNone)
  , Test.holds s!"{name}: answerWith rejects self identity" selfResp?.isNone
  , Test.equal s!"{name}: handshake wire size" (hsWire?.map WireBytes.size) (some 385)
  , Test.holds s!"{name}: handshake opens with expected fields"
      (opened?.any fun (o : Opened β) =>
        o.identity == pubIdA && o.nodeId == pubDhtA
          && o.baseNonce == seedA.base && o.sessionKey == pubSessA)
  , Test.holds s!"{name}: handshake wrong identity rejected" wrongId?.isNone
  , Test.holds s!"{name}: makeHandshakeWith rejects own cookie" ownBlocked?.isNone
  , Test.holds s!"{name}: unguarded reflection opens as A"
      (unguardedOpened?.any fun (o : Opened β) => o.identity == pubIdA)
  , Test.holds s!"{name}: makeHandshakeWith rejects self peer" selfPeerBlocked?.isNone
  , Test.holds s!"{name}: openHandshakeWith rejects self peer" selfHsOpened?.isNone
  , Test.holds s!"{name}: CountedSender and WindowedReceiver sequential" seqOk
  , Test.holds s!"{name}: WindowedReceiver wraparound and advance" wrapOk
  , Test.holds s!"{name}: sliced signature verifies" sigOk
  , Test.holds s!"{name}: signBox keys match" boxOk
  , Test.holds s!"{name}: ContactRequest opens as handshake" frOk
  , Test.holds s!"{name}: monadic Cookie handlers match pure" monadicOk
  , Test.holds s!"{name}: onHandshakeUnconfirmed A-B-A keeps nonce" abaOk
  , Test.equal s!"{name}: Noise initiation wire size" (noiseInitWire?.map WireBytes.size) (some 322)
  , Test.holds s!"{name}: Noise createInitiationWith rejects own cookie" noiseOwnBlocked?.isNone
  , Test.holds s!"{name}: Noise initiation opens with expected peer"
      (noiseOpened?.any fun o => o.identity == pubIdA && o.nodeId == pubDhtA)
  , Test.holds s!"{name}: Noise initiation wrong identity rejected" noiseWrongId?.isNone
  , Test.equal s!"{name}: Noise response wire size" (noiseRespWire?.map WireBytes.size) (some 162)
  , Test.holds s!"{name}: Noise two-way Channel transport" noiseTransportOk
  , Test.holds s!"{name}: publicKey byte 31 < 128" pubByte31Ok
  , Test.holds s!"{name}: literal byte 31 0x80 preserved" litByte31Ok
  , Test.holds s!"{name}: trailed codec round-trip" trailedOk
  ]

end Test.Proof.SymbolicTest

open scoped Test.FakeCrypto in
def main : IO UInt32 :=
  Test.run <|
    Test.Proof.SymbolicTest.suite (β := ByteArray) "FakeCrypto" (Test.FakeCrypto.entropyOfNat 42)
      ++ Test.Proof.SymbolicTest.suite (β := Proof.SymBytes) "SymBytes" ⟨Proof.SymKey.fresh 0, 0⟩
