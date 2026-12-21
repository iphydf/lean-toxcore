import Tox.Session.Channel
import Tox.Session.Cookie

/-!
Noise IK (`0x1c`, version 1) handshake messages for session setup.

The initiator sends `-> e, es, s, ss` with prologue `version || peerCookie` and
a fresh cookie for the responder to echo back. The responder checks the outer
cookie before any X25519, checks the decrypted static key against the cookie
before `ss`, and replies with `<- e, ee, se`. Both sides drop ephemeral secrets
once they split the transport keys.
-/

namespace Tox.Session

open Crypto Framework

universe u

/-- Initiator state kept while waiting for a `0x1c` Noise response. -/
structure NoiseInitiator (β σ : Type) [WireBytes β] where
  ephemeral : SecretKey σ .session
  symmetric : Crypto.Noise.Symmetric β σ

/-- Sender details and handshake state from a verified `0x1c` initiation. -/
structure OpenedNoise (β σ : Type) [WireBytes β] where
  identity : PublicKey β .identity
  nodeId : PublicKey β .node
  peerEphemeral : PublicKey β .session
  otherCookie : Cookie β
  symmetric : Crypto.Noise.Symmetric β σ

namespace NoiseIk

/-- Prologue bytes for a Noise IK handshake: `version || cookie` (113 bytes). -/
@[inline] def prologue [WireBytes β] (version : UInt8) (cookie : Cookie β) : β :=
  WireBytes.push WireBytes.empty version ++ cookie.bytes.data

section Generic

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Build a `0x1c` initiation (`-> e, es, s, ss`). Rejects self-peers and
cookies created by `jar`. -/
def createInitiationM {m : Type → Type u} [Monad m]
    (jar : CookieJar σ) (selfId : PublicKey β .identity) (peerCookie : Cookie β)
    (peerId : PublicKey β .identity) (peerDht : PublicKey β .node)
    (makeCookie : PublicKey β .identity → PublicKey β .node → m (Option (Cookie β)))
    (drawEph : m (SecretKey σ .session))
    (mixStatic : PublicKey β .identity → Crypto.Noise.Symmetric β σ →
      m (Option (Crypto.Noise.Symmetric β σ × Crypto.Noise.CipherKey σ))) :
    m (Option (NoiseInitiator β σ × NoiseInitiation β)) := do
  if peerId == selfId || jar.isOurs peerCookie then return none
  let some ourCookie ← makeCookie peerId peerDht | return none
  let eph ← drawEph
  let ephPub : PublicKey β .session := eph.publicKey
  let s0 := Crypto.Noise.mixHash ephPub.bytes.data
    (Crypto.Noise.initialize (prologue noiseVersion peerCookie) peerId)
  let some (s1, k1) := Crypto.Noise.mixKey eph peerId s0 | return none
  let (encStaticRaw, s2) := Crypto.Noise.encryptAndHash k1 selfId.bytes.data s1
  let some encryptedStatic := Fixed.of? (n := noiseStaticCipherSize) encStaticRaw | return none
  let some (s3, k2) ← mixStatic peerId s2 | return none
  let (encPayloadRaw, s4) := Crypto.Noise.encryptAndHash k2 ourCookie.bytes.data s3
  let some encryptedPayload := Fixed.of? (n := noisePayloadCipherSize) encPayloadRaw | return none
  return some (⟨eph, s4⟩, ⟨noiseVersion, peerCookie, ephPub, encryptedStatic, encryptedPayload⟩)

/-- Verify and open a `0x1c` initiation. Checks the version and cookie before
any X25519, and checks the static key against the cookie before running `ss`. -/
def openInitiationM {m : Type → Type u} [Monad m]
    (jar : CookieJar σ) (selfId : PublicKey β .identity) (selfDht : PublicKey β .node)
    (now : Time) (msg : NoiseInitiation β)
    (mixStatic : {r : KeyRole} → PublicKey β r → Crypto.Noise.Symmetric β σ →
      m (Option (Crypto.Noise.Symmetric β σ × Crypto.Noise.CipherKey σ))) :
    m (Option (OpenedNoise β σ)) := do
  if msg.version != noiseVersion then return none
  let some (cookieId, cookieDht) := jar.open now msg.cookie | return none
  if cookieId == selfId || cookieDht == selfDht then return none
  let s0 := Crypto.Noise.mixHash msg.ephemeral.bytes.data
    (Crypto.Noise.initialize (prologue msg.version msg.cookie) selfId)
  let some (s1, k1) ← mixStatic msg.ephemeral s0 | return none
  let some (staticRaw, s2) := Crypto.Noise.decryptAndHash k1 msg.encryptedStatic.data s1 | return none
  let some staticBytes := Fixed.of? (n := 32) staticRaw | return none
  let peerPk : PublicKey β .identity := ⟨staticBytes⟩
  if peerPk != cookieId then return none
  let some (s3, k2) ← mixStatic peerPk s2 | return none
  let some (cookieRaw, s4) := Crypto.Noise.decryptAndHash k2 msg.encryptedPayload.data s3 | return none
  let some otherCookie := Fixed.of? (n := cookieSize) cookieRaw | return none
  return some ⟨peerPk, cookieDht, msg.ephemeral, ⟨otherCookie⟩, s4⟩

/-- Build a `0x1c` response (`<- e, ee, se`) and the responder transport
channel. Rejects a reflected inner cookie created by `jar`. -/
def respondM {m : Type → Type u} [Monad m]
    (jar : CookieJar σ) (opened : OpenedNoise β σ) (drawEph : m (SecretKey σ .session)) :
    m (Option (NoiseResponse β × Channel β σ)) := do
  if jar.isOurs opened.otherCookie then return none
  let eph ← drawEph
  let ephPub : PublicKey β .session := eph.publicKey
  let s5 := Crypto.Noise.mixHash ephPub.bytes.data opened.symmetric
  let some (s6, _) := Crypto.Noise.mixKey eph opened.peerEphemeral s5 | return none
  let some (s7, k) := Crypto.Noise.mixKey eph opened.identity s6 | return none
  let (encPayloadRaw, s8) := Crypto.Noise.encryptAndHash k opened.otherCookie.bytes.data s7
  let some encryptedPayload := Fixed.of? (n := noisePayloadCipherSize) encPayloadRaw | return none
  let (initKey, respKey) := Crypto.Noise.split s8
  return some (⟨noiseVersion, ephPub, encryptedPayload⟩, Channel.startNoise respKey initKey)

/-- Verify and open a `0x1c` response, returning the initiator transport
channel. Checks that the echoed cookie is valid and names `peerId` and
`peerDht`. -/
def openResponseM {m : Type → Type u} [Monad m]
    (jar : CookieJar σ) (now : Time) (peerId : PublicKey β .identity)
    (peerDht : PublicKey β .node) (init : NoiseInitiator β σ) (msg : NoiseResponse β)
    (mixStatic : PublicKey β .session → Crypto.Noise.Symmetric β σ →
      m (Option (Crypto.Noise.Symmetric β σ × Crypto.Noise.CipherKey σ))) :
    m (Option (Channel β σ)) := do
  if msg.version != noiseVersion then return none
  let s5 := Crypto.Noise.mixHash msg.ephemeral.bytes.data init.symmetric
  let some (s6, _) := Crypto.Noise.mixKey init.ephemeral msg.ephemeral s5 | return none
  let some (s7, k) ← mixStatic msg.ephemeral s6 | return none
  let some (cookieRaw, s8) := Crypto.Noise.decryptAndHash k msg.encryptedPayload.data s7 | return none
  let some cookieBytes := Fixed.of? (n := cookieSize) cookieRaw | return none
  let some (cookieId, cookieDht) := jar.open now ⟨cookieBytes⟩ | return none
  if cookieId != peerId || cookieDht != peerDht then return none
  let (initKey, respKey) := Crypto.Noise.split s8
  return some (Channel.startNoise initKey respKey)

/-- Pure `0x1c` initiation builder for tests and proofs. -/
def createInitiationWith (jar : CookieJar σ) (now : Time) (identity : SecretKey σ .identity)
    (peerCookie : Cookie β) (peerId : PublicKey β .identity) (peerDht : PublicKey β .node)
    (e : Entropy β σ) : Option (NoiseInitiator β σ × NoiseInitiation β) × Entropy β σ :=
  (createInitiationM (m := StateM (Entropy β σ)) jar identity.publicKey peerCookie peerId peerDht
    (fun p d => jar.makeWith now p d)
    (fun e => e.secretKey (role := .session))
    (fun pk s => pure (Crypto.Noise.mixKey identity pk s))).run e

/-- Pure `0x1c` initiation verifier for tests and proofs. -/
def openInitiationWith (jar : CookieJar σ) (identity : SecretKey σ .identity)
    (selfDht : PublicKey β .node) (now : Time) (msg : NoiseInitiation β) :
    Option (OpenedNoise β σ) :=
  Id.run (openInitiationM (m := Id) jar identity.publicKey selfDht now msg
    (fun pk s => Crypto.Noise.mixKey identity pk s))

/-- Pure `0x1c` response builder for tests and proofs. -/
def respondWith (jar : CookieJar σ) (opened : OpenedNoise β σ) (e : Entropy β σ) :
    Option (NoiseResponse β × Channel β σ) × Entropy β σ :=
  (respondM (m := StateM (Entropy β σ)) jar opened
    (fun e => e.secretKey (role := .session))).run e

/-- Pure `0x1c` response verifier for tests and proofs. -/
def openResponseWith (jar : CookieJar σ) (identity : SecretKey σ .identity) (now : Time)
    (peerId : PublicKey β .identity) (peerDht : PublicKey β .node)
    (init : NoiseInitiator β σ) (msg : NoiseResponse β) : Option (Channel β σ) :=
  Id.run (openResponseM (m := Id) jar now peerId peerDht init msg
    (fun pk s => Crypto.Noise.mixKey identity pk s))

end Generic

section Monadic

variable {β σ : Type} [WireBytes β] [Primitives β σ] {below : Interface} {ε st : Type}

/-- Build a `0x1c` initiation using the identity key handle. -/
def createInitiation (jar : CookieJar σ) (idHandle : BoxHandle .identity)
    (selfId : PublicKey β .identity) (peerCookie : Cookie β)
    (peerId : PublicKey β .identity) (peerDht : PublicKey β .node) :
    Handler β σ below ε st (Option (NoiseInitiator β σ × NoiseInitiation β)) :=
  createInitiationM jar selfId peerCookie peerId peerDht
    jar.make (Handler.randSecret .session) (Handler.noiseMixKey idHandle)

/-- Verify and open a `0x1c` initiation using the identity key handle. -/
def openInitiation (jar : CookieJar σ) (idHandle : BoxHandle .identity)
    (selfId : PublicKey β .identity) (selfDht : PublicKey β .node) (msg : NoiseInitiation β) :
    Handler β σ below ε st (Option (OpenedNoise β σ)) := do
  let now ← Handler.now
  openInitiationM jar selfId selfDht now msg (Handler.noiseMixKey idHandle)

/-- Build a `0x1c` response and responder transport channel. -/
def respond (jar : CookieJar σ) (opened : OpenedNoise β σ) :
    Handler β σ below ε st (Option (NoiseResponse β × Channel β σ)) :=
  respondM jar opened (Handler.randSecret .session)

/-- Verify and open a `0x1c` response using the identity key handle. -/
def openResponse (jar : CookieJar σ) (idHandle : BoxHandle .identity)
    (peerId : PublicKey β .identity) (peerDht : PublicKey β .node)
    (init : NoiseInitiator β σ) (msg : NoiseResponse β) :
    Handler β σ below ε st (Option (Channel β σ)) := do
  let now ← Handler.now
  openResponseM jar now peerId peerDht init msg (Handler.noiseMixKey idHandle)

end Monadic

end NoiseIk

end Tox.Session
