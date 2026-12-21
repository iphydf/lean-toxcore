import Tox.Framework.Program
import Tox.Session.Wire

/-!
Stateless cookies and handshake helpers for session setup.

A connecting peer requests a cookie first. We reply without storing per-peer
state, and the peer echoes the cookie inside `0x1a` bound by its SHA-512 hash.
`makeHandshake` rejects cookies that decrypt under our own cookie key, blocking
cookie-reflection attacks even if a node secret key is compromised.

We answer every valid request. With a limit for all of them together, a stranger
could keep our contacts from connecting with a few packets per second. An answer
costs about as much as the one to a DHT ping, which has no limit either.
-/

namespace Tox.Session

open Crypto Framework

universe u

/-- How long a cookie stays valid (peer-enforced). -/
def cookieLifetime : Duration := .seconds 15

/-- Key that we use to make and open our cookies. -/
structure CookieJar (σ : Type) where
  key : SharedKey σ

/-- Sender details extracted from a verified `0x1a` handshake. -/
structure Opened (β : Type) [WireBytes β] where
  identity : PublicKey β .identity
  nodeId : PublicKey β .node
  baseNonce : Nonce β
  sessionKey : PublicKey β .session
  /-- Cookie to include in the reply handshake. -/
  cookie : Cookie β
  deriving DecidableEq, Repr

section PureCrypto

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Seal a `Wire` value with a shared key inside `StateM (Entropy β σ)`. -/
def sealSharedWith [Wire β α s] (key : SharedKey σ) (value : α) :
    StateM (Entropy β σ) (Nonce β × Sealed β α) := fun e =>
  let (nonce, sealed, e) := key.sealFresh value e
  ((nonce, sealed), e)

/-- Seal a `Wire` value to `peer` with a local secret key inside
`StateM (Entropy β σ)`. Draws no entropy when key agreement fails. -/
def sealPeerWith [Wire β α s] (secret : SecretKey σ r) (peer : PublicKey β r') (value : α) :
    StateM (Entropy β σ) (Option (Nonce β × Sealed β α)) := fun e =>
  match secret.shared peer with
  | none => (none, e)
  | some shared =>
    let (nonce, sealed, e) := shared.sealFresh value e
    (some (nonce, sealed), e)

/-- Open a sealed `Wire` value from `peer` using a local secret key. -/
def openPeerWith [Wire β α s] (secret : SecretKey σ r) (peer : PublicKey β r')
    (nonce : Nonce β) (box : Sealed β α) : Option α :=
  (secret.shared peer).bind fun shared => box.open shared nonce

end PureCrypto

namespace CookieJar

section Pure

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Split a 112-byte cookie into its 24-byte nonce and 88-byte ciphertext. -/
def split (cookie : Cookie β) : Option (Nonce β × β) := do
  let nonce ← Fixed.slice? cookie.bytes.data 0 24
  some (⟨nonce⟩, WireBytes.slice cookie.bytes.data 24 cookieSize)

/-- Assemble a 112-byte cookie from a nonce and sealed `CookieContents`. -/
def pack (nonce : Nonce β) (cipher : β) : Option (Cookie β) :=
  (Fixed.of? (nonce.bytes.data ++ cipher)).map Cookie.mk

/-- True when `cookie` decrypts under this jar's key (ignoring expiry). -/
def isOurs (jar : CookieJar σ) (cookie : Cookie β) : Bool :=
  match split cookie with
  | none => false
  | some (nonce, cipher) => (jar.key.openRaw nonce cipher).isSome

/-- Shared monadic cookie builder used by `makeWith` and `make`. -/
def makeM {m : Type → Type u} [Monad m]
    (sealJar : CookieContents β → m (Nonce β × Sealed β (CookieContents β)))
    (now : Time) (identity : PublicKey β .identity) (nodeId : PublicKey β .node) :
    m (Option (Cookie β)) := do
  let contents : CookieContents β := ⟨now.toSeconds.toUInt64, identity, nodeId⟩
  let (nonce, sealed) ← sealJar contents
  return pack nonce sealed.cipher

/-- Create an encrypted cookie using an explicit `Entropy` stream. -/
def makeWith (jar : CookieJar σ) (now : Time) (identity : PublicKey β .identity)
    (nodeId : PublicKey β .node) (e : Entropy β σ) : Option (Cookie β) × Entropy β σ :=
  (makeM (m := StateM (Entropy β σ)) (sealSharedWith jar.key) now identity nodeId).run e

/-- Decrypt and validate a cookie created by this jar. -/
def «open» (jar : CookieJar σ) (now : Time) (cookie : Cookie β) :
    Option (PublicKey β .identity × PublicKey β .node) := do
  let (nonce, cipher) ← split cookie
  let contents : CookieContents β ← jar.key.openWire nonce cipher
  let seconds := now.toSeconds
  let made := contents.time.toNat
  guard (made ≤ seconds && seconds ≤ made + cookieLifetime.toSeconds)
  some (contents.identity, contents.nodeId)

/-- Shared monadic `0x18` cookie-request handler used by `answerWith` and
`answer`. Rejects requests claiming `selfIdentity` to stop self-reflection
stalls. -/
def answerM {m : Type → Type u} [Monad m]
    (selfIdentity : PublicKey β .identity) (request : CookieRequest β)
    (openQuery : PublicKey β .node → Nonce β → Sealed β (CookieRequestContents β) →
      m (Option (CookieRequestContents β)))
    (makeCookie : PublicKey β .identity → PublicKey β .node → m (Option (Cookie β)))
    (sealAnswer : PublicKey β .node → CookieResponseContents β →
      m (Option (Nonce β × Sealed β (CookieResponseContents β)))) :
    m (Option (CookieResponse β)) := do
  if WireBytes.size request.payload.cipher != cookieRequestCipherSize then return none
  let some query ← openQuery request.sender request.nonce request.payload | return none
  if query.identity == selfIdentity then return none
  let some cookie ← makeCookie query.identity request.sender | return none
  let some (nonce, sealed) ← sealAnswer request.sender (CookieResponseContents.mk cookie query.echo)
    | return none
  return some ⟨nonce, sealed⟩

/-- Pure cookie-request reply given the local DHT secret key (for proofs/tests). -/
def answerWith (jar : CookieJar σ) (now : Time) (dhtSecret : SecretKey σ .node)
    (selfIdentity : PublicKey β .identity) (request : CookieRequest β) (e : Entropy β σ) :
    Option (CookieResponse β) × Entropy β σ :=
  (answerM (m := StateM (Entropy β σ)) selfIdentity request
    (fun sender nonce box => pure (openPeerWith dhtSecret sender nonce box))
    (fun id dht => jar.makeWith now id dht)
    (sealPeerWith dhtSecret)).run e

end Pure

section Monadic

variable {β σ : Type} [WireBytes β] [Primitives β σ] {below : Interface} {ε st : Type}

def make (jar : CookieJar σ) (identity : PublicKey β .identity) (nodeId : PublicKey β .node) :
    Handler β σ below ε st (Option (Cookie β)) := do
  makeM (Handler.sealShared jar.key) (← Handler.now) identity nodeId

/-- Answer a `0x18` cookie request using the node ID handle. Rejects requests
claiming our own identity key to stop self-reflection stalls. -/
def answer (jar : CookieJar σ) (nodeHandle : BoxHandle .node)
    (selfIdentity : PublicKey β .identity) (request : CookieRequest β) :
    Handler β σ below ε st (Option (CookieResponse β)) :=
  answerM selfIdentity request
    (Handler.keyOpen nodeHandle)
    (fun id dht => jar.make id dht)
    (Handler.keySeal nodeHandle)

end Monadic

end CookieJar

section HandshakeOps

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Build and verify the hash check on a decrypted `HandshakeContents`. -/
def finishOpenHandshake (peer : PublicKey β .identity) (nodeId : PublicKey β .node)
    (outerCookie : Cookie β) (contents : HandshakeContents β) : Option (Opened β) :=
  if contents.cookieHash == sha512 outerCookie.bytes.data then
    some ⟨peer, nodeId, contents.baseNonce, contents.sessionKey, contents.cookie⟩
  else none

/-- Shared monadic `0x1a` handshake builder used by `makeHandshakeWith` and
`makeHandshake`. Rejects cookies created by `jar` and handshakes addressed to
`selfIdentity`. Mints the reply cookie before sealing so both callers draw
entropy in the same order, even when key agreement with `peer` fails. -/
def makeHandshakeM {m : Type → Type u} [Monad m]
    (jar : CookieJar σ) (selfIdentity : PublicKey β .identity)
    (cookie : Cookie β) (baseNonce : Nonce β) (sessionKey : PublicKey β .session)
    (peer : PublicKey β .identity) (peerNodeId : PublicKey β .node)
    (makeCookie : PublicKey β .identity → PublicKey β .node → m (Option (Cookie β)))
    (sealBody : PublicKey β .identity → HandshakeContents β →
      m (Option (Nonce β × Sealed β (HandshakeContents β)))) :
    m (Option (Handshake β)) := do
  if jar.isOurs cookie || peer == selfIdentity then return none
  let some reply ← makeCookie peer peerNodeId | return none
  let body : HandshakeContents β := ⟨baseNonce, sessionKey, sha512 cookie.bytes.data, reply⟩
  let some (nonce, sealed) ← sealBody peer body | return none
  return some ⟨cookie, nonce, sealed⟩

/-- Shared monadic `0x1a` handshake verifier used by `openHandshakeWith` and
`openHandshake`. -/
def openHandshakeM {m : Type → Type u} [Monad m]
    (jar : CookieJar σ) (selfIdentity : PublicKey β .identity) (now : Time)
    (handshake : Handshake β)
    (openBody : PublicKey β .identity → Nonce β → Sealed β (HandshakeContents β) →
      m (Option (HandshakeContents β))) :
    m (Option (Opened β)) := do
  if WireBytes.size handshake.payload.cipher != handshakeCipherSize then return none
  let some (peer, nodeId) := jar.open now handshake.cookie | return none
  if peer == selfIdentity then return none
  let some contents ← openBody peer handshake.nonce handshake.payload | return none
  return finishOpenHandshake peer nodeId handshake.cookie contents

/-- Pure `0x1a` handshake builder (rejects our own cookies and self-peers). -/
def makeHandshakeWith (jar : CookieJar σ) (now : Time) (identity : SecretKey σ .identity)
    (cookie : Cookie β) (baseNonce : Nonce β) (sessionKey : PublicKey β .session)
    (peer : PublicKey β .identity) (peerNodeId : PublicKey β .node) (e : Entropy β σ) :
    Option (Handshake β) × Entropy β σ :=
  (makeHandshakeM (m := StateM (Entropy β σ)) jar identity.publicKey cookie baseNonce
    sessionKey peer peerNodeId
    (fun p d => jar.makeWith now p d)
    (sealPeerWith identity)).run e

/-- Pure `0x1a` handshake verifier (for proofs and unit tests). -/
def openHandshakeWith (jar : CookieJar σ) (identity : SecretKey σ .identity) (now : Time)
    (handshake : Handshake β) : Option (Opened β) :=
  Id.run (openHandshakeM (m := Id) jar identity.publicKey now handshake (openPeerWith identity))

/-- Build a `0x1a` handshake using the identity key handle. Rejects cookies
created by our own `jar` and handshakes addressed to our own identity key. -/
def makeHandshake {below : Interface} {ε st : Type} (jar : CookieJar σ)
    (idHandle : BoxHandle .identity) (selfIdentity : PublicKey β .identity)
    (cookie : Cookie β) (baseNonce : Nonce β) (sessionKey : PublicKey β .session)
    (peer : PublicKey β .identity) (peerNodeId : PublicKey β .node) :
    Handler β σ below ε st (Option (Handshake β)) :=
  makeHandshakeM jar selfIdentity cookie baseNonce sessionKey peer peerNodeId
    jar.make (Handler.keySeal idHandle)

/-- Verify and open a `0x1a` handshake using the identity key handle. -/
def openHandshake {below : Interface} {ε st : Type} (jar : CookieJar σ)
    (idHandle : BoxHandle .identity) (selfIdentity : PublicKey β .identity)
    (handshake : Handshake β) : Handler β σ below ε st (Option (Opened β)) := do
  let now ← Handler.now
  openHandshakeM jar selfIdentity now handshake (Handler.keyOpen idHandle)

end HandshakeOps

end Tox.Session
