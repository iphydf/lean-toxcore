import Std.Data.TreeSet
import Tox.Group.Delivery
import Tox.Group.Moderation
import Tox.Framework.Timed
import Tox.Messaging.Interface
import Tox.OnionRouter.Interface
import Tox.Overlay.Interface
import Tox.Rendezvous.Interface

/-!
Core state types, deadline declarations, and pure queries for the `Group` layer.
-/

namespace Tox.Group

open Crypto Framework Net Wire

/-- Combined lower-layer interface used by `Group`. -/
abbrev Below (β : Type) [WireBytes β] : Interface :=
  Overlay.memberInterface β ⊞ OnionRouter.interface β ⊞ Rendezvous.interface β ⊞ Messaging.internalInterface β

/-- Fixed configuration for the `Group` layer. -/
structure Config where
  udp : Bool := true
  lan : Bool := false
  maxPeers : Nat := maxPeersCap
  deriving DecidableEq, Repr

/-- Peer-enforced and local timing constants. -/
def pingInterval : Duration := .seconds 12
def pingSlack : Duration := .seconds 2
def unconfirmedTimeout : Duration := .seconds 12
def confirmedTimeout : Duration := .seconds 58
def handshakeInterval : Duration := .seconds 3
def keyRotationInterval : Duration := .seconds 300
def keyRotationCooldown : Duration := keyRotationInterval / 2
def keyRotationSlack : Duration := .seconds 2
def previousKeyGraceAfterNew : Duration := .seconds 5
def syncRequestLimit : Duration := .seconds 13
def syncPeerListLimit : Duration := .seconds 3
def syncRetryJitterMs : Nat := 6000
def maxSyncRetries : Nat := 4
def introducedTtl : Duration := .seconds 60
/-- Time without packets until a member can have missed something. -/
def silentTime : Duration := .seconds 5
/-- Maximum number of strangers that we ask about at once. -/
def maxStrangers : Nat := 8
/-- About how many members of a big group ask about a stranger. -/
def maxAsking : Nat := 8
/-- Maximum number of times a minute that we ask about strangers. New members need the lists more
than we do. -/
def maxQuestions : Nat := 3
def unsettledEarlyInterval : Duration := .seconds 10
def unsettledSettling : Duration := .seconds 180
def unsettledEarlySlack : Duration := .seconds 2
def relayShareInterval : Duration := .seconds 180
def relayShareSlack : Duration := .seconds 5
/-- If a kicked member contacts us, the founder has this long to tell us that it invited it again. -/
def returnDelay : Duration := .seconds 10
/-- Maximum number of kicked members that wait for this. -/
def maxReturning : Nat := 8
def loadPeersInterval : Duration := .seconds 22
def missingPeerInterval : Duration := .seconds 600
def missingPeerSlack : Duration := .seconds 60
def loadPeersSlack : Duration := .seconds 2
def reconnectFirstDelay : Duration := .seconds 2
def reconnectFirstSlack : Duration := .millis 500
def reconnectInterval : Duration := .seconds 36
def reconnectSlack : Duration := .seconds 3
def reconnectStale : Duration := .seconds 900
/-- Number of new peers that we answer in a second. Each one costs us several key exchanges. With a
low limit, strangers could keep others out. -/
def maxNewHandshakes : Nat := 30
/-- Room for new peers besides the members. Each one gets at least 3 seconds to introduce itself. -/
def maxNewPeers : Nat := 100
def maxSavedTimeouts : Nat := maxSavedPeers
def maxPeerRelays : Nat := 6

/-- We knock at this many addresses of a member at once. -/
def maxDoors : Nat := 4
def windowFlushLimit : Nat := 16
def maxPendingKicks : Nat := 32
/-- Members only take 32 handshakes at once. Everybody looks for everybody after an outage. -/
def maxReconnects : Nat := 12

/-- Category of a state update deferred while a send window is full. -/
inductive PendingSendKind where
  | inviteRequest
  | inviteResponse
  | peerInfo
  | sharedState
  | modList
  | sanctions
  | topic
  | nick
  | status
  | relayShare
  /-- The `dataSyncResponse` entries that answer a sync request. -/
  | syncPeers
  deriving DecidableEq, Repr

/-- Per-member record of state updates deferred while the send window was full. We only
send the latest value of each kind. -/
structure PendingSends (β : Type) [WireBytes β] where
  kinds : List PendingSendKind := []
  /-- Last member key sent in the current sync pass. -/
  syncPeerCursor : Option (PublicKey β .member) := none
  kicks : BoundedArray maxPendingKicks (PublicKey β .member) := .empty
  deriving DecidableEq, Repr

namespace PendingSends

variable {β : Type} [WireBytes β]

def isEmpty (o : PendingSends β) : Bool :=
  o.kinds.isEmpty && o.kicks.isEmpty

def get (o : PendingSends β) (kind : PendingSendKind) : Bool :=
  o.kinds.contains kind

def set (o : PendingSends β) (kind : PendingSendKind) (pending : Bool) : PendingSends β :=
  let others := o.kinds.erase kind
  { o with kinds := if pending then kind :: others else others }

/-- True when `kind` must wait behind an earlier pending prerequisite. -/
def blockedBy (o : PendingSends β) : PendingSendKind → Bool
  | .modList => o.get .sharedState
  | .sanctions => o.get .sharedState || o.get .modList
  | .topic => o.get .sharedState || o.get .modList || o.get .sanctions
  | .nick | .status => o.get .peerInfo
  | .inviteRequest | .inviteResponse | .peerInfo | .sharedState | .relayShare | .syncPeers => false

def addKick (o : PendingSends β) (target : PublicKey β .member) : PendingSends β :=
  if o.kicks.contains target then o
  else { o with kicks := (o.kicks.pushEvictOldest target).1 }

end PendingSends

/-- Group lifecycle mode mirrored onto each peer so `peerDeadlines` stays a pure
function of `Peer`. -/
inductive PeerMode where
  | connecting
  | active
  | leaving
  deriving DecidableEq, Repr

/-- Staged re-handshake for an already handshaked peer. We keep the active
session until a `dataHandshakeAck` opens under `shared`. -/
structure PendingRehandshake (β σ : Type) [WireBytes β] where
  session : SecretKey σ .session
  shared : SharedKey σ
  peerSession : PublicKey β .session
  sig : SignPublicKey β .member
  request : UInt8
  join : UInt8
  relay : Option (AnyNode β)
  route : Overlay.Route β .member
  createdAt : Time

/-- State of one tracked group member. -/
structure Peer (β σ : Type) [WireBytes β] where
  key : PublicKey β .member
  mode : PeerMode
  /-- Mirrors whether the owning chat has at least one connected endpoint relay. -/
  hasEndpointRelays : Bool := false
  sig : Option (SignPublicKey β .member) := none
  addr : Option SocketAddr := none
  route : Option Transport := none
  nick : ByteArray := .empty
  status : Status := .online
  role : Role := .user
  ignored : Bool := false
  delivery : Delivery β σ := {}
  /-- Ephemeral local session secret key for this member. -/
  session : SecretKey σ .session
  peerSession : Option (PublicKey β .session) := none
  shared : Option (SharedKey σ) := none
  /-- Previous session key and expiry time kept briefly across key rotation. -/
  previousShared : Option (SharedKey σ × Time) := none
  /-- The key from our answer to a key rotation. We use it once the peer does, because the answer
  can get lost. -/
  nextShared : Option (SharedKey σ) := none
  /-- Pending local session key while awaiting a key-rotation response. -/
  rotating : Option (SecretKey σ .session) := none
  /-- True when an initiated key rotation is waiting for send-window room. -/
  keyRotationWaitingWindow : Bool := false
  /-- Timestamp of the last failed key-rotation DH computation. Kept separate
  from `lastKeyRotation` so failed attempts do not delay rotation timeouts. -/
  lastKeyRotationAttempt : Option Time := none
  /-- Staged replacement session waiting for a verified `dataHandshakeAck`. -/
  pendingRehandshake : Option (PendingRehandshake β σ) := none
  /-- True when the head buffered packet is a key rotation blocked on send room. -/
  aheadBlockedByWindow : Bool := false
  handshaked : Bool := false
  confirmed : Bool := false
  /-- True if this member was kicked. We keep the connection until it has heard of that. -/
  kicked : Bool := false
  introduced : Bool := false
  /-- True if the peer has shown that it knows our current password. -/
  informed : Bool := false
  /-- True if we send our password to this peer even if it isn't `informed`. -/
  goFirst : Bool := false
  /-- True if we send an invite request once the peer is `informed`. -/
  inviteWithheld : Bool := false
  /-- True if the peer asked us to let it in before we were in the group. -/
  wantsIn : Bool := false
  /-- Settings version of this peer, if we know it. -/
  version : Option UInt32 := none
  /-- When we first saw newer settings here. We keep the version of our settings with it. -/
  newerSince : Option (UInt32 × Time) := none
  /-- When this peer started a session. We reset this once the peer introduces itself. -/
  awaitedSince : Option Time := none
  /-- Version of the last empty sanctions list that we refused from this peer. -/
  refusedCredentials : Option UInt32 := none
  peerInfoRequested : Bool := false
  pendingResponse : Bool := false
  /-- True once at least one handshake packet was accepted by a route. -/
  handshakeSent : Bool := false
  /-- True when a reliable send hit a full relay stream without direct UDP. -/
  sendBlocked : Bool := false
  /-- State updates deferred while the send window was full. -/
  pending : PendingSends β := {}
  request : UInt8 := requestInvite
  relays : BoundedArray maxPeerRelays (AnyNode β) := .empty
  /-- Subset of `relays` advertised by the peer, excluding local shared relays. -/
  ownRelays : BoundedArray maxPeerRelays (AnyNode β) := .empty
  relayShareIndex : Nat := 0
  /-- When we tell the peer our relays, for the first time or again. -/
  nextRelayShare : Time
  nextHandshake : Time
  lastReceived : Time
  nextPing : Time
  lastKeyRotation : Time
  /-- True when the local member key is XOR-closer to the chat ID, so this side
  initiates key rotations. -/
  closer : Bool
  /-- Number of knocks so far. -/
  knocks : UInt64 := 0
  /-- Number of the newest knock from this peer in this session. -/
  knocked : UInt64 := 0
  syncRequested : Bool := false
  /-- True once we requested state or topic sync from this peer in this session. -/
  awaitingSync : Bool := false
  syncResponses : Nat := 0
  lastSyncResponse : Option Time := none
  rolesRequested : Option UInt16 := none
  rolesExpectSanctions : Bool := false
  rolesSynced : Option UInt16 := none
  contact : Option (PublicKey β .identity) := none

namespace Peer

variable {β σ : Type} [WireBytes β]

/-- Maximum number of unacknowledged outgoing packets allowed for this peer. -/
@[inline] def sendCap (p : Peer β σ) : Nat :=
  if p.confirmed then deliveryWindow else unconfirmedUnacked

/-- True when a recent failed key-rotation attempt is still cooling down. -/
def keyRotationAttemptCooling (p : Peer β σ) (now : Time) : Bool :=
  p.lastKeyRotationAttempt.any (now < · + keyRotationCooldown)

/-- True when this peer may accept an incoming key-rotation request at `now`. -/
def canAcceptKeyRotation (p : Peer β σ) (now : Time) : Bool :=
  !p.closer && p.rotating.isNone
    && p.lastKeyRotation + keyRotationCooldown ≤ now
    && !p.keyRotationAttemptCooling now

/-- True when a buffered packet is ready to drain and not blocked on send room. -/
def hasDeliverableAhead (p : Peer β σ) : Bool :=
  p.handshaked && p.delivery.hasReadyAhead
    && !(p.aheadBlockedByWindow && !p.delivery.hasRoomFor 1 p.sendCap)

/-- Reset per-session state after a handshake starts or completes. -/
def resetSession (p : Peer β σ) (now : Time)
    (session : SecretKey σ .session) (shared : SharedKey σ)
    (peerSession : PublicKey β .session) (sig : SignPublicKey β .member)
    (addr : Option SocketAddr) (route : Option Transport)
    (handshaked pendingResponse handshakeSent : Bool)
    (delivery : Delivery β σ) (request : UInt8 := p.request)
    (clearSync : Bool := true) (clearLastSync : Bool := true) : Peer β σ :=
  { p with
    addr := addr <|> p.addr
    route
    lastReceived := now
    session
    shared := some shared
    previousShared := none
    nextShared := none
    peerSession := some peerSession
    sig := some sig
    rotating := none
    keyRotationWaitingWindow := false
    lastKeyRotation := now
    lastKeyRotationAttempt := none
    pendingRehandshake := none
    aheadBlockedByWindow := false
    handshaked
    pendingResponse
    handshakeSent
    introduced := false
    knocked := 0
    peerInfoRequested := false
    sendBlocked := false
    pending := {}
    request
    syncRequested := !clearSync && p.syncRequested
    awaitingSync := !clearSync && p.awaitingSync
    syncResponses := if clearSync then 0 else p.syncResponses
    lastSyncResponse := if clearLastSync then none else p.lastSyncResponse
    rolesRequested := if clearSync then none else p.rolesRequested
    rolesExpectSanctions := !clearSync && p.rolesExpectSanctions
    rolesSynced := if clearSync then none else p.rolesSynced
    delivery }

/-- We sent our info to the peer. It includes the nick and the status. -/
def sentInfo (p : Peer β σ) : Peer β σ :=
  let pending := ((p.pending.set .peerInfo false).set .nick false).set .status false
  { p with introduced := true, pending }

end Peer

/-- Per-member timer kinds, ordered so timeouts run before resends and work. -/
inductive PeerTimer where
  | timeout
  | deliveryTimeout
  | resend
  | handshake
  | ping
  | keyRotation
  | relayShare
  deriving DecidableEq, Ord, Repr

/-- Pure deadline specification for one `Peer`. -/
def peerDeadlines (β σ : Type) [WireBytes β] : Deadlines (Peer β σ) PeerTimer where
  kinds := [.timeout, .deliveryTimeout, .resend, .handshake, .ping, .keyRotation, .relayShare]
  due kind p :=
    match kind with
    | .timeout =>
      if p.mode == .leaving then none
      else
        let limit := if p.confirmed || p.kicked then confirmedTimeout else unconfirmedTimeout
        let silent := p.lastReceived + limit
        some (.at (p.awaitedSince.elim silent fun t => .min silent (t + confirmedTimeout)))
    | .deliveryTimeout =>
      if p.mode == .leaving then none
      else p.delivery.timeoutDue.map Interval.at
    | .resend =>
      if !p.handshaked then none
      else (Time.earliest p.delivery.resendDue p.delivery.requestDue).map Interval.at
    | .handshake =>
      -- After the handshake, we repeat our proof until we can send our password.
      if p.mode == .leaving || (p.handshaked && (p.confirmed || !p.inviteWithheld)) then none
      else some (.at p.nextHandshake)
    | .ping =>
      if p.mode == .active && p.confirmed && p.handshaked then
        some (Interval.before p.nextPing pingSlack)
      else none
    | .keyRotation =>
      if p.mode == .active && p.confirmed && p.handshaked then
        -- The other side of a late key change may be cut off for a moment. `timeout` finds out if
        -- it's gone.
        if !p.closer || p.keyRotationWaitingWindow then none
        else some (Interval.periodic p.lastKeyRotation keyRotationInterval keyRotationSlack)
      else none
    | .relayShare =>
      -- We may not know a relay of the peer. toxcore doesn't start then, so we have to.
      if p.mode != .leaving && p.confirmed && p.handshaked
          && p.hasEndpointRelays && !p.pending.get .relayShare then
        some (Interval.before p.nextRelayShare relayShareSlack)
      else none

/-- A timed-out confirmed member kept for reconnection in closed groups. -/
structure TimedOut (β : Type) [WireBytes β] where
  peer : SavedPeer β
  lastSeen : Time
  nextTry : Interval
  /-- True if it didn't acknowledge one of our kicks. -/
  missedKick : Bool := false
  deriving DecidableEq, Repr

/-- Combined reconnect and expiry window for one timed-out member. -/
def TimedOut.due [WireBytes β] (t : TimedOut β) : Interval :=
  Interval.merge t.nextTry (Interval.at (t.lastSeen + reconnectStale))

/-- State of one group chat. Long-term secret keys live in the `KeyRing`. -/
structure Chat (β σ : Type) [WireBytes β] where
  cfg : Config
  chatKey : ChatKey β
  chatSign : Option (SignHandle .group) := none
  selfKey : MemberKey β
  selfSign : SignHandle .member
  selfBox : BoxHandle .member
  /-- Per-group key used to tag outgoing data nonces so reflected own packets are rejected. -/
  nonceKey : AuthKey σ
  endpoint : Option (Overlay.EndpointId .member) := none
  selfAddr : Option SocketAddr := none
  endpointRelays : Array (NodeInfo β) := #[]
  /-- The last relays that our endpoint used. Others may still try to reach us there. -/
  lastRelays : BoundedArray sharedRelays (NodeInfo β) := .empty
  hasOnlineContact : Bool := false
  nick : ByteArray
  status : Status := .online
  role : Role := .user
  state : ChatState := .connecting
  /-- The join method for our handshakes before we get the settings. -/
  join : UInt8 := joinPrivate
  /-- Last valid signed shared settings. -/
  shared : Option (SignedShared β) := none
  /-- User-supplied password for joining or rejoining, kept separate from the
  signed `shared` record so `shared.signature` stays valid. -/
  joinPassword : Option β := none
  moderation : Moderation β := {}
  topic : Option (SignedTopic β) := none
  topicPrevious : UInt16 := 0
  topicSetAt : Option Time := none
  peers : BoundedTimerQueue maxPeersCap (PublicKey β .member) (Peer β σ) (peerDeadlines β σ) := .empty
  /-- Cached count of tracked peers with `!p.confirmed`. -/
  unconfirmedCount : Nat := 0
  /-- Handshaked peers with a buffered out-of-order packet ready to deliver. -/
  readyAhead : Std.TreeSet (PublicKey β .member) := {}
  saved : BoundedArray maxSavedPeers (SavedPeer β) := .empty
  /-- All members that we met, newest last. `saved` only has room for some of them. A closed group
  rejects strangers, so the others couldn't come back. -/
  members : BoundedArray maxMembers (PublicKey β .member) := .empty
  timedOut : BoundedArray maxSavedTimeouts (TimedOut β) := .empty
  invited : BoundedArray maxSavedInvites (PublicKey β .identity) := .empty
  /-- Recently introduced members (from sync responses or accepted invites)
  paired with the time they expire, so closed-group M2 still accepts a peer
  whose unconfirmed slot timed out before its sync retry arrived. The key of a
  contact who accepted our invite doesn't expire. -/
  introduced : BoundedArray maxIntroduced (GroupAnnounce β × Option Time) := .empty
  /-- The strangers that tried to connect. Each time is the last attempt. -/
  strangers : BoundedArray maxStrangers (PublicKey β .member × Time) := .empty
  /-- The strangers that we asked about. Each time is when we asked. -/
  questions : BoundedArray maxQuestions (PublicKey β .member × Time) := .empty
  /-- The members that we kicked. Each time is when we last told that member. -/
  kicked : BoundedArray maxKicked (PublicKey β .member × Time) := .empty
  /-- Kicked members that contacted us lately, and when they did it first. -/
  returning : BoundedArray maxReturning (PublicKey β .member × Time) := .empty
  /-- When we last told somebody about a kick that it can have missed. -/
  kickMissed : Option Time := none
  connectedAt : Option Time := none
  /-- First member that rejected us. Cleared when somebody accepts us. -/
  rejectedBy : Option (PublicKey β .member × Time) := none
  /-- When the password last changed. -/
  passwordAt : Option Time := none
  /-- Signatures of older settings with the same password, see `settingsProof`. -/
  signatures : BoundedArray maxOldSignatures (Signature β) := .empty
  /-- When we took the role from the last moderator. -/
  moderatedAt : Option Time := none
  /-- The contact that invited us. Unset once we are in the group. -/
  invitedBy : Option (PublicKey β .identity) := none
  /-- When we started or met the first member after that. The others can still be on their way. -/
  aloneUntil : Time
  /-- True if we are the founder and others told us a new password, because we restored a backup. We
  don't know then who was kicked in the meantime. A new password of our own ends that. -/
  restored : Bool := false
  lastSyncRequest : Option Time := none
  lastSyncPeerList : Option Time := none
  syncRetryPeer : Option (PublicKey β .member) := none
  /-- Ask for this in the next retry as well. We only send a request every 13 seconds, so the retries
  can take every turn. -/
  syncRetryFlags : UInt16 := 0
  nextSyncRetry : Option Interval := none
  syncRetries : Nat := 0
  unsettledSince : Option Time := none
  nextUnsettledReport : Option Interval := none
  lastProbeAt : Option Time := none
  nextLoadPeers : Interval
  /-- When we last tried a remembered member while others were here. -/
  missingPeerAt : Option Time := none
  announcedAddr : Option SocketAddr := none
  announcedRelay : Option (PublicKey β .node) := none
  exitAt : Option Time := none
  /-- Rate limit for handshakes of new peers. -/
  handshakeBucket : TokenBucket := {}
  searching : Bool := false
  /-- Reject reason held back when `unreliableReject` arrived with the client's window closed. -/
  pendingReject : Option RejectReason := none
  /-- Confirmed peer exits held back ahead of `pendingReject` for the client's window. -/
  pendingExited : BoundedArray maxPeersCap (ExitedPeer β) := .empty
  /-- Set when leaving completes and `Layer` must tear down and erase the chat. -/
  deleted : Bool := false
  /-- Transient peer-index deltas drained by `Layer` after each chat step. -/
  indexAdded : Array (PublicKey β .member) := #[]
  indexRemoved : Array (PublicKey β .member) := #[]

/-- Per-chat timer kinds. -/
inductive ChatTimer where
  | reconnect
  | loadPeers
  | missingPeer
  | leaving
  | syncRetry
  | unsettledReport
  deriving DecidableEq, Ord, Repr

namespace Chat

section Basic

variable {β σ : Type} [WireBytes β]

@[inline] def chatId (c : Chat β σ) : GroupId β := c.chatKey.signing
@[inline] def isFounder (c : Chat β σ) : Bool := c.role == .founder
@[inline] def hasShared (c : Chat β σ) : Bool := c.shared.isSome

def privacy (c : Chat β σ) : Privacy := c.shared.elim .open_ (·.state.privacy)
def isOpen (c : Chat β σ) : Bool := c.privacy == .open_
def voice (c : Chat β σ) : Voice := c.shared.elim .all (·.state.voice)
def topicLockValue (c : Chat β σ) : UInt32 := c.shared.elim 0 (·.state.topicLock)
def topicLocked (c : Chat β σ) : Bool := c.topicLockValue == 0
def topicVersion (c : Chat β σ) : UInt32 := c.topic.elim 0 (·.info.version)
def topicSum (c : Chat β σ) : UInt16 := c.topic.elim 0 (·.info.checksum)
def topicBytes (c : Chat β σ) : ByteArray := c.topic.elim .empty (·.info.topic)

/-- Replace the topic. Other members may still have the last one, so we remember it. The founder can
also sign the same topic again. Then we still need the one before it. -/
def takeTopic (c : Chat β σ) (signed : SignedTopic β) (now : Time) : Chat β σ :=
  let same := signed.info.checksum == c.topicSum
  { c with
    topic := some signed
    topicPrevious := if same then c.topicPrevious else c.topicSum
    topicSetAt := if same then c.topicSetAt.map fun _ => now else some now }

def effectiveStateVersion (c : Chat β σ) : UInt32 :=
  c.shared.elim 0 (·.state.version)

def sharedPassword (c : Chat β σ) : β := c.shared.elim WireBytes.empty (·.state.password)

/-- Get the password for joining and for checking others. -/
def password (c : Chat β σ) : β := c.joinPassword.getD c.sharedPassword

def isFounderKey (c : Chat β σ) (key : PublicKey β .member) : Bool :=
  c.shared.any (·.state.founder.encryption == key)

/-- Check if we can send our password to a peer. Anyone can handshake with us, so the peer has to be
`informed`. The founder knows all passwords. -/
def canSendPassword (c : Chat β σ) (p : Peer β σ) : Bool :=
  WireBytes.isEmpty c.password || p.informed || p.goFirst || c.isFounderKey p.key

/-- Check if a peer knows our password. Without a password, everybody does. -/
def isInformed (c : Chat β σ) (p : Peer β σ) : Bool :=
  WireBytes.isEmpty c.password || p.informed

/-- True if we lost a member a short while ago and only the founder could kick it since then. -/
def canTellLost (c : Chat β σ) (key : PublicKey β .member) (now : Time) : Bool :=
  !c.restored && c.moderation.moderators.isEmpty && c.moderatedAt.all (· + reconnectStale ≤ now)
    && c.timedOut.any fun t => t.peer.key == key && now < t.lastSeen + reconnectStale

/-- Check if we send our password to `key` even if it isn't `informed`. One of two peers has to go
first.

- Newcomers go first.
- We send a password from the user to all members that we remember. In an open group, we send
  it to all that we contact, like a newcomer.
- We go first with members that were `informed` when we last met.
- Everybody goes first with the founder. The founder tells some lost members its password anyway.
- If we are alone in an open group and don't remember any informed member, we try all strangers. -/
def goesFirst (c : Chat β σ) (key : PublicKey β .member) (weContact : Bool) (now : Time) : Bool :=
  let saved? := c.saved.find? (·.key == key)
  if !c.hasShared then true
  else if c.joinPassword.isSome then saved?.isSome || (weContact && c.isOpen)
  else if c.isFounder then saved?.any (·.informed) || c.canTellLost key now
  else saved?.any (·.informed)
    || (weContact && c.isOpen && saved?.isNone && c.unconfirmedCount == c.peers.size
      && !c.saved.any (·.informed))

/-- Check if we can tell our password to a peer that has another one. The settings contain it.

Only the founder tells a new password, because other members can miss that somebody was
kicked. It tells all members that it sees. Without moderators, nobody else can kick. Then
it also tells members that were away for a short while. All others need the new password.
Members that are together send their settings to a founder with an old backup. The founder
doesn't tell this password to others, because it doesn't know who was kicked since the backup.
We also send them to members that have shown that they know our password. A member can have lost
them in a crash. -/
def canSendSettings (c : Chat β σ) (p : Peer β σ) (now : Time) : Bool :=
  WireBytes.isEmpty c.sharedPassword
    || (c.joinPassword.isNone && (p.informed || c.saved.any fun s => s.key == p.key && s.informed))
    || (c.isFounder && ((p.confirmed && !c.restored) || c.canTellLost p.key now))
    || (c.isFounderKey p.key && c.unconfirmedCount < c.peers.size)

def active (c : Chat β σ) : Bool :=
  !c.deleted && (c.state == .connecting || c.state == .connected)

/-- We accepted an invite, but aren't in yet. If we were in this group before, we still have its old
state. -/
def isJoining (c : Chat β σ) : Bool :=
  !c.hasShared || (c.invitedBy.isSome && c.connectedAt.isNone)

/-- True while the group is connecting or has tracked unconfirmed members. -/
def isUnsettled (c : Chat β σ) : Bool :=
  c.active && (c.state == .connecting || c.unconfirmedCount > 0)

/-- Arm or clear the unsettled-group warning timer to match `isUnsettled`. -/
def syncUnsettled (c : Chat β σ) (now : Time) : Chat β σ :=
  if c.isUnsettled then
    if c.unsettledSince.isNone then
      { c with
        unsettledSince := some now
        nextUnsettledReport :=
          some (Interval.periodic now unsettledEarlyInterval unsettledEarlySlack) }
    else c
  else if c.unsettledSince.isSome || c.nextUnsettledReport.isSome then
    { c with unsettledSince := none, nextUnsettledReport := none }
  else c

/-- Clear any pending jittered `syncPeers` retry. -/
def clearSyncRetry (c : Chat β σ) : Chat β σ :=
  { c with syncRetryPeer := none, syncRetryFlags := 0, nextSyncRetry := none, syncRetries := 0 }

/-- Clear all state of the current connection. -/
def resetConnection (c : Chat β σ) : Chat β σ :=
  { c.clearSyncRetry with
    timedOut := .empty, introduced := c.introduced.filter (·.2.isNone), strangers := .empty, questions := .empty
    pendingReject := none, pendingExited := .empty }

def isWan (c : Chat β σ) : Bool :=
  c.selfAddr.any fun a => !a.ip.isLan

def hasValidSaved (c : Chat β σ) : Bool :=
  c.saved.any SavedPeer.valid

def localCap (c : Chat β σ) : Nat :=
  min c.cfg.maxPeers maxPeersCap

def sharedMaxPeers (c : Chat β σ) : UInt16 := c.shared.elim defaultMaxPeers (·.state.maxPeers)

def peerLimit (c : Chat β σ) : Nat :=
  let configured := if c.sharedMaxPeers > 0 then c.sharedMaxPeers.toNat else defaultMaxPeers.toNat
  min configured c.localCap

/-- Check if we have room for another peer. -/
def hasRoom (c : Chat β σ) : Bool :=
  c.peers.size < c.localCap && c.unconfirmedCount < c.peerLimit + maxNewPeers

/-- Get the peer that has tried to join for the longest time. -/
def oldestNewPeer? (c : Chat β σ) : Option (PublicKey β .member) :=
  let oldest := c.peers.foldl (init := none) fun best key p =>
    let since := p.awaitedSince.getD ⟨0⟩
    if p.confirmed || best.any (·.2 ≤ since) then best else some (key, since)
  oldest.map (·.1)

def peerModeOf : ChatState → PeerMode
  | .connected => .active
  | .leaving => .leaving
  | .connecting | .disconnected => .connecting

def peer? (c : Chat β σ) (key : PublicKey β .member) : Option (Peer β σ) :=
  c.peers.get? key

/-- True when `key` belongs to a contact who accepted our invite and hasn't
joined yet. -/
def acceptedInvite (c : Chat β σ) (key : PublicKey β .member) : Bool :=
  c.introduced.any fun (ann, expires) => ann.key == key && expires.isNone

/-- True when `key` is waiting to reconnect or when another member introduced it
recently. -/
def isExpected (c : Chat β σ) (key : PublicKey β .member) (now : Time) : Bool :=
  c.timedOut.any (·.peer.key == key)
    || c.introduced.any fun (ann, expires) => ann.key == key && expires.any (now < ·)

/-- True when we saved how to reach `key`, or met it as a member. -/
def isSaved (c : Chat β σ) (key : PublicKey β .member) : Bool :=
  c.saved.any (·.key == key) || c.members.contains key

/-- True when we remember `key` as a member. A contact that only accepted an invite isn't one. -/
def isRemembered (c : Chat β σ) (key : PublicKey β .member) : Bool :=
  !c.acceptedInvite key && c.isSaved key

/-- Remember that `key` is a member of our closed group. Everybody can enter an open group. -/
def addMember (c : Chat β σ) (key : PublicKey β .member) : Chat β σ :=
  if (c.hasShared && c.isOpen) || c.members.contains key then c
  else { c with members := (c.members.pushEvictOldest key).1 }

/-- Check if the founder or a member that we remember isn't here. We may be trying to reach it. -/
def missesMember (c : Chat β σ) : Bool :=
  let misses (key : PublicKey β .member) : Bool := !(c.peer? key).any (·.confirmed)
  (!c.isFounder && c.shared.any (misses ·.state.founder.encryption))
    || c.saved.any fun s => c.isRemembered s.key && misses s.key

/-- Replace the settings, and the password from our user with `joinPassword`. If our password
changes, only `sender` is `informed`, and only if it has the one that we have now. -/
def setShared (c : Chat β σ) (next : SignedShared β) (sender : Option (PublicKey β .member))
    (now : Time) (joinPassword : Option β) : Chat β σ :=
  let password := next.state.password
  let current := joinPassword.getD password
  let isNew := current != c.password
  let peers :=
    if isNew then
      c.peers.keys.foldl (init := c.peers) fun peers key =>
        peers.modify key fun p =>
          { p with informed := sender == some key && current == password, goFirst := false }
    -- Without a password from our user, we go first with fewer members.
    else if c.joinPassword.isSome && joinPassword.isNone then
      c.peers.keys.foldl (init := c.peers) fun peers key =>
        peers.modify key ({ · with goFirst := false })
    else c.peers
  let informed (key : PublicKey β .member) : Bool :=
    sender == some key || (peers.get? key).any (·.informed)
  { c with
    shared := some next
    joinPassword
    peers
    passwordAt := if isNew then some now else c.passwordAt
    signatures :=
      if password != c.sharedPassword then .empty
      else c.shared.elim c.signatures fun ss =>
        if ss.signature == next.signature then c.signatures
        else (c.signatures.pushEvictOldest ss.signature).1
    saved :=
      if password == c.sharedPassword then c.saved
      else c.saved.map fun s => { s with informed := informed s.key } }

/-- True when `key` is saved, invited or expected. -/
def isKnownPeer (c : Chat β σ) (key : PublicKey β .member) (now : Time) : Bool :=
  c.isSaved key || c.acceptedInvite key || c.isExpected key now

/-- True if we are alone, or were until a short while ago. We can have missed something then. -/
def wasAlone (c : Chat β σ) (now : Time) : Bool :=
  c.unconfirmedCount == c.peers.size || now < c.aloneUntil + confirmedTimeout

/-- Remember a recently introduced member, pruning expired entries first. -/
def recordIntroduced (c : Chat β σ) (ann : GroupAnnounce β) (now : Time)
    (ttl : Option Duration := some introducedTtl) : Chat β σ :=
  let key := ann.key
  if key == c.selfKey.encryption || (c.peer? key).any (·.confirmed) || c.acceptedInvite key then c
  else
    let kept := c.introduced.filter fun (old, expires) => old.key != key && expires.all (now < ·)
    { c with introduced := (kept.pushEvictOldest (ann, ttl.map (now + ·))).1 }

/-- Forget a recently introduced member. -/
def eraseIntroduced (c : Chat β σ) (key : PublicKey β .member) : Chat β σ :=
  { c with
    introduced := c.introduced.filter fun (ann, _) => ann.key != key
    strangers := c.strangers.filter (·.1 != key) }

/-- Members that others introduced lately. None of them is confirmed yet. -/
def unreached (c : Chat β σ) (now : Time) : Array (GroupAnnounce β) :=
  (c.introduced.items.filter fun (_, expires) => expires.any (now < ·)).map (·.1)

/-- Let a member contact us. It answered our handshake, but we can't send our password first.
c-toxcore only goes first if it contacts us. -/
def letContact (c : Chat β σ) (key : PublicKey β .member) : Chat β σ :=
  { c with introduced := c.introduced.map fun (ann, expires) =>
      (if ann.key == key then { key } else ann, expires) }

/-- Forget a kicked member key from `introduced`, `saved`, `members`, and `timedOut`. -/
def forgetKicked (c : Chat β σ) (key : PublicKey β .member) : Chat β σ :=
  { c.eraseIntroduced key with
    saved := c.saved.filter (·.key != key)
    members := c.members.erase key
    timedOut := c.timedOut.filter (·.peer.key != key) }

/-- Remember that we told a member that we kicked it. -/
def setKicked (c : Chat β σ) (key : PublicKey β .member) (now : Time) : Chat β σ :=
  { c with kicked := ((c.kicked.filter (·.1 != key)).pushEvictOldest (key, now)).1 }

def peerBySig? (c : Chat β σ) (sig : SignPublicKey β .member) : Option (Peer β σ) :=
  c.peers.foldl (init := none) fun found _ p =>
    if p.confirmed && p.sig == some sig then some p else found

def confirmed (c : Chat β σ) : Array (Peer β σ) :=
  c.peers.foldl (init := #[]) fun out _ p => if p.confirmed then out.push p else out

/-- Number of confirmed members, including the local member. -/
def confirmedCount (c : Chat β σ) : Nat :=
  c.peers.foldl (init := 1) fun n _ p => if p.confirmed then n + 1 else n

/-- Number of early packets that we keep for all members. -/
def aheadCount (c : Chat β σ) : Nat :=
  c.peers.foldl (init := 0) fun n _ p => n + p.delivery.ahead.size

def hasRoomFor (c : Chat β σ) (p : Peer β σ) : Bool :=
  p.confirmed
    || c.confirmedCount < c.peerLimit
    || c.isFounderKey p.key

def canSpeak (c : Chat β σ) : Bool :=
  c.role != .observer && c.voice.allows c.role

def hasReadyAhead (c : Chat β σ) : Bool :=
  c.active && !c.readyAhead.isEmpty

def hasWaiting (c : Chat β σ) : Bool :=
  !c.deleted && (c.hasReadyAhead || !c.pendingExited.isEmpty || c.pendingReject.isSome)

private def updateReady (ready : Std.TreeSet (PublicKey β .member)) (p : Peer β σ) :
    Std.TreeSet (PublicKey β .member) :=
  if p.hasDeliverableAhead then ready.insert p.key
  else ready.erase p.key

private def adjustUnconfirmed (count : Nat) (old? new? : Option (Peer β σ)) : Nat :=
  let drop := if old?.any (!·.confirmed) then 1 else 0
  let add := if new?.any (!·.confirmed) then 1 else 0
  count - drop + add

/-- Insert a new peer, recording the addition for `Layer` index maintenance. -/
def insertPeer (c : Chat β σ) (p : Peer β σ) : Option (Chat β σ) :=
  let old? := c.peers.get? p.key
  match c.peers.insert p.key p with
  | (peers, none) =>
    some
      { c with
        peers
        unconfirmedCount := adjustUnconfirmed c.unconfirmedCount old? (some p)
        readyAhead := updateReady c.readyAhead p
        indexAdded := if old?.isSome then c.indexAdded else c.indexAdded.push p.key }
  | (_, some _) => none

/-- Replace an existing peer and refresh its schedule and ready-ahead entry. -/
def setPeer (c : Chat β σ) (p : Peer β σ) : Chat β σ :=
  match c.peers.get? p.key with
  | none => c
  | some old =>
    match c.peers.insert p.key p with
    | (peers, none) =>
      { c with
        peers
        unconfirmedCount := adjustUnconfirmed c.unconfirmedCount (some old) (some p)
        readyAhead := updateReady c.readyAhead p }
    | (_, some _) => c

def modifyPeer (c : Chat β σ) (key : PublicKey β .member) (f : Peer β σ → Peer β σ) : Chat β σ :=
  match c.peers.get? key with
  | some p => c.setPeer (f p)
  | none => c

/-- Erase a peer locally and record the removal for `Layer` index maintenance. -/
def erasePeer (c : Chat β σ) (key : PublicKey β .member) : Chat β σ :=
  match c.peers.get? key with
  | none => c
  | some old =>
    let c := if c.syncRetryPeer == some key then c.clearSyncRetry else c
    { c with
      peers := c.peers.erase key
      unconfirmedCount := adjustUnconfirmed c.unconfirmedCount (some old) none
      readyAhead := c.readyAhead.erase key
      indexRemoved := c.indexRemoved.push key }

/-- Update `state` and mirror the matching `PeerMode` onto tracked peers. -/
def setState (c : Chat β σ) (state : ChatState) : Chat β σ :=
  if c.state == state then c
  else
    let mode := peerModeOf state
    let peers := c.peers.keys.foldl (init := c.peers) fun f k =>
      f.modify k ({ · with mode })
    { c with state, peers }

/-- Update `endpointRelays` and mirror whether it is non-empty onto tracked peers. Also remember
the relays in `lastRelays`. -/
def setEndpointRelays (c : Chat β σ) (relays : Array (NodeInfo β)) : Chat β σ :=
  let has := !relays.isEmpty
  let peers :=
    if has == !c.endpointRelays.isEmpty then c.peers
    else c.peers.keys.foldl (init := c.peers) fun f k =>
      f.modify k ({ · with hasEndpointRelays := has })
  let older := c.lastRelays.items.filter fun old => !relays.any (·.key == old.key)
  { c with endpointRelays := relays, lastRelays := .truncate (relays ++ older), peers }

/-- Get the role of a member from our lists. The founder can make somebody a moderator while a
moderator makes it an observer. It is a moderator then. -/
def rankOf (c : Chat β σ) (key : PublicKey β .member)
    (sig : Option (SignPublicKey β .member)) : Role :=
  if c.isFounderKey key then .founder
  else if sig.any c.moderation.moderators.contains then .moderator
  else if c.moderation.isObserver key then .observer
  else .user

/-- Recompute all member roles from the moderation lists. -/
def updateRoles (c : Chat β σ) : Chat β σ :=
  let peers := c.peers.foldl (init := c.peers) fun ps key p =>
    let role := c.rankOf key p.sig
    if !p.confirmed || p.role == role then ps else ps.modify key ({ · with role })
  { c with peers, role := c.rankOf c.selfKey.encryption (some c.selfKey.signing) }

def savedOf (p : Peer β σ) (pick : Nat) : SavedPeer β :=
  let relays := if p.ownRelays.isEmpty then p.relays else p.ownRelays
  { key := p.key, addr := p.addr, relay := relays.get? (pick % max relays.size 1)
    informed := p.informed }

/-- Mark a peer as `informed`. -/
def setInformed (c : Chat β σ) (key : PublicKey β .member) : Chat β σ :=
  { c.modifyPeer key ({ · with informed := true }) with
    saved :=
      if c.joinPassword.isSome then c.saved
      else c.saved.map fun s => { s with informed := s.informed || s.key == key } }

def peersInterval (c : Chat β σ) : Option Interval :=
  if c.deleted then none
  else
    match c.peers.earliest, c.peers.latest with
    | some e, some l => some (Interval.within e l)
    | _, _ => none

def toInfo (c : Chat β σ) : GroupInfo β :=
  { id := c.chatId
    name := c.shared.elim .empty (·.state.name)
    topic := c.topicBytes
    privacy := c.privacy
    peerLimit := c.sharedMaxPeers
    voice := c.voice
    topicLocked := c.topicLocked
    password := c.password
    self := c.selfKey.encryption
    nick := c.nick
    role := c.role
    status := c.status
    state := c.state }

def toMembers (c : Chat β σ) : Array (GroupMemberInfo β) :=
  c.confirmed.map fun p =>
    { key := p.key, nick := p.nick, role := p.role, status := p.status
      ignored := p.ignored, route := p.route }

def toSaved (c : Chat β σ) : Option (SavedGroup β) := do
  guard (!c.deleted && c.state != .leaving)
  let noSettings : SharedState β :=
    { version := 0, founder := ⟨PublicKey.zero .member, ⟨Fixed.zero 32⟩⟩
      maxPeers := defaultMaxPeers, name := .empty
      privacy := if c.join == joinPublic then .open_ else .closed
      password := c.password, modListHash := Hash32.zero, topicLock := 0, voice := .all }
  let noTopic : TopicInfo β :=
    { version := 0, checksum := 0, topic := .empty, setter := ⟨Fixed.zero 32⟩ }
  let unsigned : Signature β := ⟨Fixed.zero 64⟩
  some
    { disconnected := c.state == .disconnected
      shared := c.shared.elim noSettings (·.state)
      sharedSignature := c.shared.elim unsigned (·.signature)
      topic := c.topic.elim noTopic (·.info)
      topicSignature := c.topic.elim unsigned (·.signature)
      moderators := c.moderation.moderators
      chatKey := c.chatKey
      chatSign := c.chatSign
      selfKey := c.selfKey
      selfSign := c.selfSign
      selfBox := c.selfBox
      nick := c.nick
      role := c.role
      status := c.status
      savedPeers := c.saved.map ({ · with informed := true })
      memory :=
        { invitedBy := if c.hasShared then none else c.invitedBy
          invited := c.invited
          accepted := (c.introduced.filter (·.2.isNone)).map (·.1.key)
          kicked := c.kicked.map (·.1)
          members := c.members.filter fun key => !c.saved.any fun s => s.key == key && s.valid
          uninformed :=
            if WireBytes.isEmpty c.sharedPassword then .empty
            else (c.saved.filter (!·.informed)).map (·.key)
          password := if c.hasShared then c.joinPassword.getD WireBytes.empty else WireBytes.empty
          signatures := if WireBytes.isEmpty c.sharedPassword then .empty else c.signatures
          observers := c.moderation.credentials.elim WireBytes.empty fun creds =>
            SanctionList.packetCodec.encode ⟨c.moderation.sanctions, creds⟩ } }

private def stateLabel : ChatState → String
  | .connecting => "State.connecting"
  | .connected => "State.connected"
  | .disconnected => "State.disconnected"
  | .leaving => "State.leaving"

/-- Diagnostic status lines for this group and its tracked members. -/
def statusLines (c : Chat β σ) (now : Time) : String :=
  let id := c.chatId.shortHex
  let (peerLines, confirmedN, unansweredN) :=
    c.peers.foldl (init := ("", 0, 0)) fun (acc, cn, un) _ p =>
      let state :=
        if p.confirmed then "confirmed"
        else if p.handshaked then "handshaked"
        else "unanswered"
      let line := s!"\nmember of {id}: {p.key.shortHex} {state} addr {p.addr.isSome} "
        ++ s!"relays {p.relays.size} heard {(now.since p.lastReceived).toSeconds} s ago"
      (acc ++ line, if p.confirmed then cn + 1 else cn, if p.handshaked then un else un + 1)
  s!"\ngroup {id}: {stateLabel c.state} open {c.isOpen} searching {c.searching} "
    ++ s!"relays {c.endpointRelays.size} remembered {c.saved.size} "
    ++ s!"members {c.peers.size} confirmed {confirmedN} unanswered {unansweredN}{peerLines}"

end Basic

section CryptoQueries

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Check if the lock and the roles let the member with a signing key set the topic. -/
def maySetTopic (c : Chat β σ) (setter : SignPublicKey β .member) : Bool :=
  if c.topicLocked then c.moderation.canModerate setter
  else
    let observes (key : PublicKey β .member) : Bool := c.rankOf key (some setter) == .observer
    !(setter.boxKey.all observes || (c.peerBySig? setter).any (observes ·.key)
      || (setter == c.selfKey.signing && observes c.selfKey.encryption))

/-- True if we kicked a member from this closed group. It needs a new invite. In an open group,
everybody can come back. The others only listen to us if we are still a moderator, and if
nobody gave the member a role at the same moment. -/
def isKicked (c : Chat β σ) (key : PublicKey β .member) : Bool :=
  !c.isOpen && c.kicked.any (·.1 == key) && c.role.atLeast .moderator
    && !c.moderation.isObserver key && !c.moderation.moderators.any (·.boxKey == some key)

/-- Check if we tell a contact with these keys that we are in the group. We only tell members that
we know. -/
def mayAsk (c : Chat β σ) (asker : MemberKey β) (now : Time) : Bool :=
  let key := asker.encryption
  key != c.selfKey.encryption && !c.isKicked key
    && ((c.peer? key).any (·.confirmed) || c.isKnownPeer key now || c.isFounderKey key
      || c.moderation.moderators.contains asker.signing)

/-- Check if our moderators are the ones in the settings. We get them in another packet. -/
def moderatorsCurrent (c : Chat β σ) : Bool :=
  c.shared.all (·.state.modListHash == c.moderation.moderatorsHash)

/-- Check if other members accept our topic. It may have crossed a change of the lock
or of a role. -/
def topicAllowed (c : Chat β σ) : Bool :=
  c.topic.any fun t =>
    c.maySetTopic t.info.setter && (c.topicLocked || t.info.version == c.topicLockValue)

/-- Checksum of all confirmed member keys (including self). -/
def peersChecksum (c : Chat β σ) : UInt16 :=
  (c.peers.foldl (init := c.selfKey.encryption.fingerprint) fun sum _ p =>
    if p.confirmed then sum + p.key.fingerprint else sum).toUInt16

/-- Check if we know everybody that only the other member sees. We don't need a list then. -/
def seesUnreached (c : Chat β σ) (now : Time) (ping : Ping) : Bool :=
  let missing := ping.peersChecksum - c.peersChecksum
  let sums := ((c.unreached now).extract 0 6).foldl (init := #[0]) fun (sums : Array UInt16) ann =>
    sums ++ sums.map (· + ann.key.fingerprint.toUInt16)
  missing != 0 && sums.contains missing

/-- Checksum of all confirmed member roles (including self). -/
def rolesChecksum (c : Chat β σ) : UInt16 :=
  c.peers.foldl (init := roleValue c.role c.selfKey.encryption) fun sum _ p =>
    if p.confirmed then sum + roleValue p.role p.key else sum

/-- Combined sanctions and roles checksum sent in pings. -/
def pingRoles (c : Chat β σ) : UInt16 :=
  c.moderation.sanctionsChecksum + c.rolesChecksum

end CryptoQueries

end Chat

/-- Pure per-chat deadline specification. -/
def chatDeadlines (β σ : Type) [WireBytes β] : Deadlines (Chat β σ) ChatTimer where
  -- Keep `unsettledReport` last so timers that add unconfirmed peers run first.
  kinds :=
    [.leaving, .reconnect, .loadPeers, .missingPeer, .syncRetry, .unsettledReport]
  due kind c :=
    if c.deleted then none
    else
      match kind with
      | .leaving =>
        if c.state == .leaving then c.exitAt.map fun t => Interval.at (t + pingInterval)
        else none
      | .reconnect =>
        if c.state == .connected && !c.isOpen && !c.timedOut.isEmpty then
          c.timedOut.foldl (init := none) fun acc t => Interval.mergeOption acc (some t.due)
        else none
      | .loadPeers =>
        if c.active && c.peers.isEmpty && (c.hasValidSaved || c.hasOnlineContact) then
          some c.nextLoadPeers
        else none
      | .missingPeer =>
        if c.state == .connected && !c.isOpen && c.hasValidSaved && !c.peers.isEmpty then
          (c.missingPeerAt <|> c.connectedAt).map
            (Interval.periodic · missingPeerInterval missingPeerSlack)
        else none
      | .syncRetry =>
        if c.active && c.syncRetryPeer.isSome then c.nextSyncRetry
        else none
      | .unsettledReport =>
        if c.isUnsettled then c.nextUnsettledReport
        else none

/-- Single-kind deadline wrapper indexing each `Chat` inside `Layer`'s `TimerQueue`. -/
inductive OuterTimer where
  | step
  deriving DecidableEq, Ord, Repr

def outerChatDeadlines (β σ : Type) [WireBytes β] : Deadlines (Chat β σ) OuterTimer where
  kinds := [.step]
  due _ c := Interval.mergeOption ((chatDeadlines β σ).intervalOf c) c.peersInterval

/-- Handler running on one `Chat` with arbitrary emitted event type `ε`. -/
abbrev ChatH (β σ : Type) [WireBytes β] (ε : Type) :=
  Handler β σ (Below β) ε (Chat β σ)

/-- Quiet handler running on one `Chat` (usable from `call` and `handleEvent`). -/
abbrev ChatQ (β σ : Type) [WireBytes β] := ChatH β σ Empty

/-- Event-emitting handler running on one `Chat`. -/
abbrev ChatE (β σ : Type) [WireBytes β] := ChatH β σ (Event β)

end Tox.Group
