import Tox.Base.Time
import Tox.Crypto.Key
import Tox.Framework.Interface

/-!
Interface of the optional `Conference` layer (legacy ring-flooded group chats).
Invites travel only through online contacts via `Messaging`; conference traffic
uses `Session` directly.
-/

namespace Tox.Conference

open Crypto Framework

def maxTitleLength : Nat := 128
def maxMessageLength : Nat := 1363
def maxUnreliableLength : Nat := 1366
def maxPeers : Nat := 1024
def maxOffline : Nat := 128
def maxOfflineCap : Nat := 1024
def maxSessions : Nat := 16

inductive ConferenceType where
  | text
  | av
  deriving DecidableEq, Ord, Hashable, Repr

namespace ConferenceType

def toUInt8 : ConferenceType → UInt8
  | .text => 0
  | .av => 1

def ofUInt8? : UInt8 → Option ConferenceType
  | 0 => some .text
  | 1 => some .av
  | _ => none

end ConferenceType

/-- Persistent 33-byte conference identifier (type byte plus 32-byte ID). -/
structure Id where
  type : ConferenceType
  bytes : Bytes 32
  deriving DecidableEq, Ord, Hashable, Repr

namespace Id

def toBytes (id : Id) : ByteArray :=
  (ByteArray.empty.push id.type.toUInt8) ++ id.bytes.data

def ofBytes? (data : ByteArray) : Option Id := do
  guard (data.size == 33)
  let t ← data[0]? >>= ConferenceType.ofUInt8?
  let b ← Bytes.ofByteArray? (data.extract 1 33)
  some ⟨t, b⟩

/-- Get the first two bytes. -/
def prefix16 (id : Id) : UInt16 :=
  (id.bytes.get 0 (by decide)).toUInt16 <<< 8 ||| (id.bytes.get 1 (by decide)).toUInt16

end Id

instance [WireBytes β] : Wire β Id .bounded :=
  ⟨(Codec.u8 ×ᶜ Codec.bytes 32).filterMap
    (fun (t, b) => (ConferenceType.ofUInt8? t).map (⟨·, b⟩))
    (fun id => (id.type.toUInt8, id.bytes))⟩

structure MemberInfo (β : Type) [WireBytes β] where
  key : PublicKey β .identity
  name : ByteArray
  isSelf : Bool
  deriving DecidableEq

/-- Snapshot of an offline (offline) peer in a conference. -/
structure OfflinePeerInfo (β : Type) [WireBytes β] where
  key : PublicKey β .identity
  name : ByteArray
  lastActive : UnixTime
  deriving DecidableEq

inductive ConferenceError where
  | unknown
  | notConnected
  | contactNotOnline
  | badCookie
  | alreadyJoined
  | full
  | empty
  | tooLong
  | noOnlineSessions
  | sendFailed
  | wrongType
  deriving DecidableEq, Repr

structure SavedPeer (β : Type) [WireBytes β] where
  key : PublicKey β .identity
  nodeId : PublicKey β .node
  number : UInt16
  lastActive : UnixTime
  name : ByteArray
  deriving DecidableEq

structure SavedConference (β : Type) [WireBytes β] where
  id : Id
  messageSequence : UInt32
  unreliableSequence : UInt16
  ownNumber : UInt16
  title : ByteArray
  peers : Array (SavedPeer β)
  deriving DecidableEq

structure Saved (β : Type) [WireBytes β] where
  chats : Array (SavedConference β) := #[]
  unread : Option ByteArray := none
  deriving DecidableEq

/-- Client-facing operations of the `Conference` layer. -/
inductive ClientOp (β : Type) [WireBytes β] : Type → Type where
  | create (type : ConferenceType) : ClientOp β (Except ConferenceError Id)
  | invite (id : Id) (contact : PublicKey β .identity) : ClientOp β (Except ConferenceError Unit)
  | join (contact : PublicKey β .identity) (cookie : ByteArray) : ClientOp β (Except ConferenceError Id)
  | leave (id : Id) (permanent : Bool) : ClientOp β (Except ConferenceError Unit)
  | sendMessage (id : Id) (action : Bool) (text : β) : ClientOp β (Except ConferenceError Unit)
  | sendUnreliable (id : Id) (data : β) : ClientOp β (Except ConferenceError Unit)
  | setTitle (id : Id) (title : ByteArray) : ClientOp β (Except ConferenceError Unit)
  | peers (id : Id) : ClientOp β (Array (MemberInfo β))
  | offlinePeers (id : Id) : ClientOp β (Array (OfflinePeerInfo β))
  /-- Set the maximum number of offline peers to keep. We clamp `limit` to `maxOfflineCap`. -/
  | setMaxOffline (id : Id) (limit : Nat) : ClientOp β (Except ConferenceError Unit)
  /-- Return true if the conference is joined and not stopped. -/
  | isConnected (id : Id) : ClientOp β Bool
  | title (id : Id) : ClientOp β (Option ByteArray)
  | list : ClientOp β (Array Id)
  | saveOne (id : Id) : ClientOp β (Option (SavedConference β))

/-- Internal operations called by `Api`, hidden from clients. -/
inductive InternalOp (β : Type) [WireBytes β] : Type → Type where
  | setName (name : ByteArray) : InternalOp β Unit

/-- Full operation family answered by the `Conference` layer. -/
abbrev Op (β : Type) [WireBytes β] (α : Type) : Type :=
  ClientOp β α ⊕ InternalOp β α

/-- Result returned when the optional `Conference` layer is disabled. -/
def ClientOp.disabled {β : Type} [WireBytes β] : {α : Type} → ClientOp β α → α
  | _, .create _ => .error .unknown
  | _, .invite _ _ => .error .unknown
  | _, .join _ _ => .error .unknown
  | _, .leave _ _ => .error .unknown
  | _, .sendMessage _ _ _ => .error .unknown
  | _, .sendUnreliable _ _ => .error .unknown
  | _, .setTitle _ _ => .error .unknown
  | _, .peers _ => #[]
  | _, .offlinePeers _ => #[]
  | _, .setMaxOffline _ _ => .error .unknown
  | _, .isConnected _ => false
  | _, .title _ => none
  | _, .list => #[]
  | _, .saveOne _ => none

/-- Result returned for internal calls when `Conference` is disabled. -/
def InternalOp.disabled {β : Type} [WireBytes β] : {α : Type} → InternalOp β α → α
  | _, .setName _ => ()

/-- Result returned when the optional `Conference` layer is disabled. -/
def Op.disabled {β : Type} [WireBytes β] : {α : Type} → Op β α → α
  | _, .inl op => op.disabled
  | _, .inr op => op.disabled

inductive Event (β : Type) [WireBytes β] where
  | invite (contact : PublicKey β .identity) (type : ConferenceType) (cookie : ByteArray)
  | connected (id : Id)
  | message (id : Id) (peer : PublicKey β .identity) (action : Bool) (text : β)
  | peerName (id : Id) (peer : PublicKey β .identity) (name : ByteArray)
  | peersChanged (id : Id)
  | title (id : Id) (peer : Option (PublicKey β .identity)) (title : ByteArray)
  | unreliable (id : Id) (peer : PublicKey β .identity) (data : β)
  deriving DecidableEq

/-- Full conference interface implemented by `Conference.layer`. -/
def interface (β : Type) [WireBytes β] : Interface := ⟨Op β, Event β⟩

section InterfaceInstances

variable {β : Type} [WireBytes β]

instance : HasOp (interface β) (Op β) := ⟨id⟩
instance : HasOp (interface β) (ClientOp β) := ⟨Sum.inl⟩
instance : HasOp (interface β) (InternalOp β) := ⟨Sum.inr⟩

end InterfaceInstances

end Tox.Conference
