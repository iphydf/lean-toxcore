import Tox.Base.Time
import Tox.Crypto.Key
import Tox.Framework.Interface
import Tox.Net.Address

/-!
Interface of the `Messaging` layer: contact list, requests, profile, messages with
receipts, file transfers, custom/AV packets, and contact-gated packet forwarding
for `Conference` and `Group`.
-/

namespace Tox.Messaging

open Crypto Framework Net

def maxNameLength : Nat := 128
def maxStatusMessageLength : Nat := 1007
/-- Maximum outgoing contact request message length (peer-enforced by c-toxcore
and the onion data packet budget). -/
def maxSendContactRequestLength : Nat := 921
/-- Maximum incoming contact request message length (peer-enforced). -/
def maxRecvContactRequestLength : Nat := 1016
def maxMessageLength : Nat := 1372
def maxFileNameLength : Nat := 255
def maxFileChunk : Nat := 1371
def maxCustomPacket : Nat := 1373
def fileKindData : UInt32 := 0
def fileKindAvatar : UInt32 := 1

/-- Allowed reliable custom packet types: ToxAV MSI (69) and `160..191`. -/
def isAllowedReliableCustom (type : UInt8) : Bool :=
  type == 69 || (160 ≤ type && type ≤ 191)

/-- Allowed unreliable custom packet types: ToxAV (`192..198`) and `200..254`,
excluding conference unreliable (199). -/
def isAllowedUnreliableCustom (type : UInt8) : Bool :=
  (192 ≤ type && type ≤ 198) || (200 ≤ type && type ≤ 254)

abbrev Nospam := Bytes 4

/-- A 38-byte Tox ID (identity key and nospam, encoded with a 2-byte checksum). -/
structure Address (β : Type) [WireBytes β] where
  key : PublicKey β .identity
  nospam : Nospam
  deriving DecidableEq, Repr

namespace Address

/-- Encode a concrete 38-byte Tox ID. -/
def toBytes (a : Address ByteArray) : ByteArray :=
  let body := a.key.bytes.data ++ a.nospam.data
  let sum := BitOps.xorChecksumBytes body
  (body.push sum.toUInt8).push (sum >>> 8).toUInt8

/-- Parse and verify a concrete 38-byte Tox ID. -/
def ofBytes? (data : ByteArray) : Option (Address ByteArray) := do
  guard (data.size == 38)
  let key ← PublicKey.ofBytes? (role := .identity) (data.extract 0 32)
  let nospam ← Bytes.ofByteArray? (data.extract 32 36)
  let sum := BitOps.xorChecksumBytes (data.extract 0 36)
  guard (data[36]? == some sum.toUInt8 && data[37]? == some (sum >>> 8).toUInt8)
  some ⟨key, nospam⟩

end Address

inductive UserStatus where
  | none
  | away
  | busy
  deriving DecidableEq, Ord, Repr, Inhabited

namespace UserStatus

def toUInt8 : UserStatus → UInt8
  | .none => 0
  | .away => 1
  | .busy => 2

def ofUInt8? : UInt8 → Option UserStatus
  | 0 => some .none
  | 1 => some .away
  | 2 => some .busy
  | _ => Option.none

end UserStatus

/-- Packet types carried by `Messaging` strictly between online contacts for
upper layers. -/
inductive ContactPacketType where
  | group
  | conferenceInvite
  deriving DecidableEq, Repr

def ContactPacketType.wireId : ContactPacketType → UInt8
  | .group => 95
  | .conferenceInvite => 96

/-- Opaque identifier for a file transfer, unique within a contact session. -/
structure FileId where
  incoming : Bool
  id : UInt64
  deriving DecidableEq, Ord, Hashable, Repr

inductive FileControl where
  | accept
  | pause
  | cancel
  | seek (position : UInt64)
  deriving DecidableEq, Repr

inductive ContactState where
  | added
  | requested
  | offline
  | online (route : Transport)
  deriving DecidableEq, Repr

def ContactState.route? : ContactState → Option Transport
  | .online r => some r
  | _ => none

def ContactState.isOnline (s : ContactState) : Bool := s.route?.isSome

structure ContactInfo (β : Type) [WireBytes β] where
  key : PublicKey β .identity
  state : ContactState
  name : ByteArray
  statusMessage : ByteArray
  userStatus : UserStatus
  typing : Bool
  lastSeen : Option UnixTime
  deriving DecidableEq

inductive ProfileError where
  | tooLong
  deriving DecidableEq, Repr

inductive AddError where
  | tooLong
  | noMessage
  | ownKey
  | alreadySent
  | newNospam
  | badKey
  deriving DecidableEq, Repr

inductive SendError where
  | unknownContact
  | offline
  | empty
  | tooLong
  | badType
  | full
  | noRoute
  deriving DecidableEq, Repr

inductive FileSendError where
  | unknownContact
  | offline
  | nameTooLong
  | tooMany
  | full
  deriving DecidableEq, Repr

inductive FileControlError where
  | unknownContact
  | offline
  | unknownFile
  | invalidState
  | badPosition
  | full
  deriving DecidableEq, Repr

inductive ChunkError where
  | unknownContact
  | offline
  | unknownFile
  | notTransferring
  | badPosition
  | badLength
  | later
  deriving DecidableEq, Repr

inductive SavedContactStatus where
  | added
  | requested
  | confirmed
  deriving DecidableEq, Repr

structure SavedContact (β : Type) [WireBytes β] where
  status : SavedContactStatus
  key : PublicKey β .identity
  request : β := WireBytes.empty
  name : ByteArray := .empty
  statusMessage : ByteArray := .empty
  userStatus : UserStatus := .none
  nospam : Nospam := default
  lastSeen : Option UnixTime := none
  deriving DecidableEq

structure Saved (β : Type) [WireBytes β] where
  nospam : Nospam
  name : ByteArray := .empty
  statusMessage : ByteArray := .empty
  userStatus : UserStatus := .none
  contacts : Array (SavedContact β) := #[]
  deriving DecidableEq

/-- Reuse `saved`, or build a fresh saved state using `nospam` (drawing 4 random
bytes when omitted). -/
def Saved.orFresh {β σ : Type} [WireBytes β] [Primitives β σ]
    (saved : Option (Saved β)) (nospam : Option Nospam) (e : Entropy β σ) :
    Saved β × Entropy β σ :=
  match saved with
  | some ms => (ms, e)
  | none =>
    let (ns, e) := match nospam with
      | some ns => (ns, e)
      | none => e.bytes 4
    ({ nospam := ns }, e)

/-- Client-facing operations of the `Messaging` layer. -/
inductive ClientOp (β : Type) [WireBytes β] : Type → Type where
  | selfKeys : ClientOp β (PublicKey β .identity × PublicKey β .node)
  | address : ClientOp β (Address β)
  | nospam : ClientOp β Nospam
  | setNospam (nospam : Nospam) : ClientOp β Unit
  | name : ClientOp β ByteArray
  | statusMessage : ClientOp β ByteArray
  | userStatus : ClientOp β UserStatus
  | setName (name : ByteArray) : ClientOp β (Except ProfileError Unit)
  | setStatusMessage (message : ByteArray) : ClientOp β (Except ProfileError Unit)
  | setUserStatus (status : UserStatus) : ClientOp β Unit
  | selfConnection : ClientOp β (Option Transport)
  | addContact (address : Address β) (message : β) : ClientOp β (Except AddError Unit)
  | addContactNoRequest (key : PublicKey β .identity) : ClientOp β (Except AddError Unit)
  | deleteContact (key : PublicKey β .identity) : ClientOp β Bool
  | setTyping (key : PublicKey β .identity) (typing : Bool) : ClientOp β Bool
  | contactInfo (key : PublicKey β .identity) : ClientOp β (Option (ContactInfo β))
  | contacts : ClientOp β (Array (PublicKey β .identity))
  | sendMessage (key : PublicKey β .identity) (action : Bool) (text : β) :
      ClientOp β (Except SendError UInt32)
  /-- Send a custom or AV reliable packet (`data` includes the leading type byte). -/
  | sendReliable (key : PublicKey β .identity) (data : β) : ClientOp β (Except SendError Unit)
  /-- Send a custom or AV unreliable packet (`data` includes the leading type byte). -/
  | sendUnreliable (key : PublicKey β .identity) (data : β) : ClientOp β (Except SendError Unit)
  | sendFile (key : PublicKey β .identity) (kind : UInt32) (size : Option UInt64)
      (fileId : Bytes 32) (name : ByteArray) : ClientOp β (Except FileSendError FileId)
  | controlFile (key : PublicKey β .identity) (file : FileId) (control : FileControl) :
      ClientOp β (Except FileControlError Unit)
  | sendFileChunk (key : PublicKey β .identity) (file : FileId) (position : UInt64) (data : β) :
      ClientOp β (Except ChunkError Unit)
  /-- Return the 32-byte file ID of an active transfer, if it exists. -/
  | fileId (key : PublicKey β .identity) (file : FileId) : ClientOp β (Option (Bytes 32))
  /-- Return the number of paced reliable slots currently open for a contact. -/
  | contactWindow (key : PublicKey β .identity) : ClientOp β Nat

/-- Internal operations for `Conference` and `Group`, hidden by `Api`. -/
inductive InternalOp (β : Type) [WireBytes β] : Type → Type where
  /-- Get our identity key. -/
  | selfId : InternalOp β (PublicKey β .identity)
  | onlineContacts : InternalOp β (Array (PublicKey β .identity))
  | isContactOnline (key : PublicKey β .identity) : InternalOp β Bool
  | contactAddr (key : PublicKey β .identity) : InternalOp β (Option SocketAddr)
  | sendContactPacket (key : PublicKey β .identity) (kind : ContactPacketType) (data : β) :
      InternalOp β (Except SendError Unit)

/-- Full operation family answered by the `Messaging` layer. -/
abbrev Op (β : Type) [WireBytes β] (α : Type) : Type :=
  ClientOp β α ⊕ InternalOp β α

/-- Client-facing events emitted by the `Messaging` layer. -/
inductive ClientEvent (β : Type) [WireBytes β] where
  | selfConnection (route : Option Transport)
  | contactRequest (sender : PublicKey β .identity) (message : β)
  | contactConnection (key : PublicKey β .identity) (route : Option Transport)
  | contactName (key : PublicKey β .identity) (name : ByteArray)
  | contactStatusMessage (key : PublicKey β .identity) (message : ByteArray)
  | contactStatus (key : PublicKey β .identity) (status : UserStatus)
  | contactTyping (key : PublicKey β .identity) (typing : Bool)
  | contactMessage (key : PublicKey β .identity) (action : Bool) (text : β)
  | readReceipt (key : PublicKey β .identity) (messageId : UInt32)
  | fileOffer (key : PublicKey β .identity) (file : FileId) (kind : UInt32)
      (size : Option UInt64) (fileId : Bytes 32) (name : ByteArray)
  | fileControl (key : PublicKey β .identity) (file : FileId) (control : FileControl)
  | fileData (key : PublicKey β .identity) (file : FileId) (position : UInt64) (data : β)
  | fileChunkRequest (key : PublicKey β .identity) (file : FileId) (position : UInt64)
      (length : Nat)
  | contactReliable (key : PublicKey β .identity) (data : β)
  | contactUnreliable (key : PublicKey β .identity) (data : β)
  /-- Emitted once when send room returns after a client send was refused. -/
  | contactWindow (key : PublicKey β .identity)
  deriving DecidableEq

/-- Internal events for `Conference` and `Group`, hidden by `Api`. -/
inductive InternalEvent (β : Type) [WireBytes β] where
  | contactAddr (key : PublicKey β .identity) (addr : Option SocketAddr)
  | contactPacket (key : PublicKey β .identity) (kind : ContactPacketType) (data : β)
  /-- Emitted on the next wake-up after an online contact is deleted. -/
  | contactRemoved (key : PublicKey β .identity)
  deriving DecidableEq

/-- Full event family emitted by the `Messaging` layer. -/
inductive Event (β : Type) [WireBytes β] where
  | client (event : ClientEvent β)
  | internal (event : InternalEvent β)
  deriving DecidableEq

/-- Full messaging interface implemented by `Messaging.layer`. -/
def interface (β : Type) [WireBytes β] : Interface := ⟨Op β, Event β⟩

/-- Narrowed interface for `Conference` and `Group`, exposing only `InternalOp`. -/
abbrev internalInterface (β : Type) [WireBytes β] : Interface := ⟨InternalOp β, Event β⟩

section InterfaceInstances

variable {β : Type} [WireBytes β]

instance : HasOp (interface β) (Op β) := ⟨id⟩
instance : HasOp (interface β) (ClientOp β) := ⟨Sum.inl⟩
instance : HasOp (interface β) (InternalOp β) := ⟨Sum.inr⟩

end InterfaceInstances

end Tox.Messaging
