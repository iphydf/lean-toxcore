import Tox.Crypto.KeyRing
import Tox.Framework.Interface
import Tox.Wire.Common

/-!
Interface of the optional `Group` layer (new group chats, NGC). Groups are named by
the Ed25519 chat public key, and members are named by a per-group X25519 key.
-/

namespace Tox.Group

open Crypto Framework Net Wire

def maxName : Nat := 48
def maxNick : Nat := 128
def maxPassword : Nat := 32
def maxTopic : Nat := 512
def maxPartMessage : Nat := 128
def maxMessage : Nat := 1372
/-- Private messages carry a 5-byte prefix inside the 1372-byte broadcast body
(peer-enforced by c-toxcore). -/
def maxPrivateMessage : Nat := 1367
def maxCustom : Nat := 1373
def maxModerators : Nat := 100
def maxSanctions : Nat := 30
def maxSavedPeers : Nat := 100
/-- Local hard cap on tracked peers per group (guards against `maxPeers = 65535`). -/
def maxPeersCap : Nat := 4096
/-- Maximum number of members of a closed group that we remember. -/
def maxMembers : Nat := maxPeersCap
/-- Maximum number of invites that nobody accepted yet. -/
def maxSavedInvites : Nat := maxPeersCap
def maxIntroduced : Nat := 64
/-- Maximum number of members that we kicked and remember. -/
def maxKicked : Nat := 64
def maxOldSignatures : Nat := 8

inductive Role where
  | founder
  | moderator
  | user
  | observer
  deriving DecidableEq, Ord, Repr, Inhabited

namespace Role
def toUInt8 : Role → UInt8
  | .founder => 0 | .moderator => 1 | .user => 2 | .observer => 3
def ofUInt8? : UInt8 → Option Role
  | 0 => some .founder | 1 => some .moderator | 2 => some .user | 3 => some .observer
  | _ => none
end Role

inductive Status where
  | online
  | away
  | busy
  deriving DecidableEq, Ord, Repr, Inhabited

namespace Status
def toUInt8 : Status → UInt8
  | .online => 0 | .away => 1 | .busy => 2
def ofUInt8? : UInt8 → Option Status
  | 0 => some .online | 1 => some .away | 2 => some .busy
  | _ => none
end Status

inductive Privacy where
  | open_
  | closed
  deriving DecidableEq, Ord, Repr, Inhabited

namespace Privacy
def toUInt8 : Privacy → UInt8
  | .open_ => 0 | .closed => 1
def ofUInt8? : UInt8 → Option Privacy
  | 0 => some .open_ | 1 => some .closed
  | _ => none
def isClosed : Privacy → Bool
  | .closed => true | .open_ => false
end Privacy

inductive Voice where
  | all
  | moderators
  | founder
  deriving DecidableEq, Ord, Repr, Inhabited

namespace Voice
def toUInt8 : Voice → UInt8
  | .all => 0 | .moderators => 1 | .founder => 2
def ofUInt8? : UInt8 → Option Voice
  | 0 => some .all | 1 => some .moderators | 2 => some .founder
  | _ => none
end Voice

inductive Exit where
  | quit
  | timeout
  | disconnected
  | selfDisconnected
  | kicked
  | syncError
  deriving DecidableEq, Ord, Repr

def Exit.toUInt8 : Exit → UInt8
  | .quit => 0 | .timeout => 1 | .disconnected => 2
  | .selfDisconnected => 3 | .kicked => 4 | .syncError => 5

inductive Action where
  | kick
  | observer
  | user
  | moderator
  deriving DecidableEq, Ord, Repr

def Action.toUInt8 : Action → UInt8
  | .kick => 0 | .observer => 1 | .user => 2 | .moderator => 3

inductive RejectReason where
  | full
  | password
  | failed
  deriving DecidableEq, Ord, Repr

namespace RejectReason
def toUInt8 : RejectReason → UInt8
  | .full => 0 | .password => 1 | .failed => 2
def ofUInt8 : UInt8 → RejectReason
  | 0 => .full | 1 => .password | _ => .failed
end RejectReason

inductive ChatState where
  | connecting
  | connected
  | disconnected
  | leaving
  deriving DecidableEq, Ord, Repr

/-- Paired encryption and signing public keys for a group or a member. -/
structure KeyPairPub (β : Type) [WireBytes β] (role : SignRole) where
  encryption : PublicKey β role.toKeyRole
  signing : SignPublicKey β role
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (KeyPairPub β role) .bounded :=
  ⟨(Wire.codec ×ᶜ Wire.codec).map (fun (e, s) => ⟨e, s⟩) (fun k => (k.encryption, k.signing))⟩

def KeyPairPub.valid [WireBytes β] [Primitives β σ] (k : KeyPairPub β role) : Bool :=
  k.signing.boxKey == some k.encryption

abbrev MemberKey (β : Type) [WireBytes β] := KeyPairPub β .member
abbrev ChatKey (β : Type) [WireBytes β] := KeyPairPub β .group
abbrev GroupId (β : Type) [WireBytes β] := SignPublicKey β .group

/-- 64-byte invite payload (chat ID followed by the inviter's member key). -/
structure InviteData (β : Type) [WireBytes β] where
  chatId : GroupId β
  inviter : PublicKey β .member
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (InviteData β) .bounded :=
  ⟨(Wire.codec ×ᶜ Wire.codec).map (fun (c, i) => ⟨c, i⟩) (fun d => (d.chatId, d.inviter))⟩

structure ExitedPeer (β : Type) [WireBytes β] where
  key : PublicKey β .member
  exit : Exit
  nick : ByteArray
  message : ByteArray
  deriving DecidableEq

/-- Result of broadcasting a group message. If at least one confirmed peer fit
(or the group has no other confirmed peers), returns the message ID and any
peers skipped because their send window was full. -/
structure SendResult (β : Type) [WireBytes β] where
  id : UInt32
  skipped : Array (PublicKey β .member) := #[]
  deriving DecidableEq, Repr

/-- Result of leaving a group. `removed` is true when removal finished at once
without entering the async `.leaving` state. -/
structure LeaveResult (β : Type) [WireBytes β] where
  removed : Bool
  exited : Array (ExitedPeer β) := #[]
  deriving DecidableEq

structure GroupInfo (β : Type) [WireBytes β] where
  id : GroupId β
  name : ByteArray
  topic : ByteArray
  privacy : Privacy
  peerLimit : UInt16
  voice : Voice
  topicLocked : Bool
  password : β
  self : PublicKey β .member
  nick : ByteArray
  role : Role
  status : Status
  state : ChatState
  deriving DecidableEq

structure GroupMemberInfo (β : Type) [WireBytes β] where
  key : PublicKey β .member
  nick : ByteArray
  role : Role
  status : Status
  ignored : Bool := false
  route : Option Transport := none
  deriving DecidableEq

inductive GroupError where
  | unknownGroup
  | unknownMember
  | disconnected
  | notConnected
  | empty
  | tooLong
  | badNick
  | badPassword
  | badInvite
  | alreadyJoined
  | permissions
  | muted
  | noChange
  | invalidArg
  | full
  | contactNotOnline
  | sendFailed
  | keyError
  deriving DecidableEq, Repr

structure SavedPeer (β : Type) [WireBytes β] where
  key : PublicKey β .member
  addr : Option SocketAddr := none
  relay : Option (AnyNode β) := none
  /-- True if this member has shown that it knows our current password. -/
  informed : Bool := true
  deriving DecidableEq, Repr

/-- Shared group settings signed by the founder with the group key. -/
structure SharedState (β : Type) [WireBytes β] where
  /-- 0 in a save if we haven't connected to the group yet. Then only `privacy` and
  `password` are set. They say if we search for the group, and which password we join with. -/
  version : UInt32
  founder : MemberKey β
  maxPeers : UInt16
  name : ByteArray
  privacy : Privacy
  password : β
  modListHash : Hash32 β
  /-- 0 means locked (moderators and founder only). Otherwise holds the topic
  version recorded when the lock was lifted. -/
  topicLock : UInt32
  voice : Voice
  deriving DecidableEq

/-- Group topic and metadata, including the setter signing key. -/
structure TopicInfo (β : Type) [WireBytes β] where
  version : UInt32
  checksum : UInt16
  topic : ByteArray
  setter : SignPublicKey β .member
  deriving DecidableEq

/-- Saved fields of one group that c-toxcore doesn't save. -/
structure Memory (β : Type) [WireBytes β] where
  /-- The contact that invited us. Unset once we are in the group. -/
  invitedBy : Option (PublicKey β .identity) := none
  /-- Contacts that haven't answered our invite, newest last. -/
  invited : BoundedArray maxSavedInvites (PublicKey β .identity) := .empty
  /-- Contacts that accepted an invite, but haven't joined yet. -/
  accepted : BoundedArray maxIntroduced (PublicKey β .member) := .empty
  /-- Members that we kicked, newest last. -/
  kicked : BoundedArray maxKicked (PublicKey β .member) := .empty
  /-- Members of a closed group that aren't in `savedPeers`, newest last. -/
  members : BoundedArray maxMembers (PublicKey β .member) := .empty
  /-- Saved members that aren't `informed`. -/
  uninformed : BoundedArray maxSavedPeers (PublicKey β .member) := .empty
  /-- A password from the user that isn't in the settings. -/
  password : β := WireBytes.empty
  /-- Signatures of older settings with the same password. -/
  signatures : BoundedArray maxOldSignatures (Signature β) := .empty
  /-- The packet with the signed list of observers. Empty if there is no list. -/
  observers : β := WireBytes.empty
  deriving DecidableEq

/-- Saved fields of one group without secret keys or key-ring handles. -/
structure SavedGroupBody (β : Type) [WireBytes β] where
  disconnected : Bool
  shared : SharedState β
  sharedSignature : Signature β
  topic : TopicInfo β
  topicSignature : Signature β
  moderators : BoundedArray maxModerators (SignPublicKey β .member)
  chatKey : ChatKey β
  selfKey : MemberKey β
  nick : ByteArray
  role : Role
  status : Status
  savedPeers : BoundedArray maxSavedPeers (SavedPeer β)
  memory : Memory β := {}
  deriving DecidableEq

/-- Saved state of one group. Secret keys stay in the `KeyRing` and are
referenced by handle until the edge save converter exports them. -/
structure SavedGroup (β : Type) [WireBytes β] extends SavedGroupBody β where
  chatSign : Option (SignHandle .group)
  selfSign : SignHandle .member
  selfBox : BoxHandle .member

structure Saved (β : Type) [WireBytes β] where
  chats : Array (SavedGroup β) := #[]
  unread : Array ByteArray := #[]

inductive Op (β : Type) [WireBytes β] : Type → Type where
  | create (privacy : Privacy) (name nick : ByteArray) : Op β (Except GroupError (GroupId β))
  | join (id : GroupId β) (nick : ByteArray) (password : β) :
      Op β (Except GroupError Unit)
  | rejoin (id : GroupId β) (nick : ByteArray) (password : β) :
      Op β (Except GroupError (Array (ExitedPeer β)))
  | accept (contact : PublicKey β .identity) (invite : InviteData β) (nick : ByteArray)
      (password : β) : Op β (Except GroupError (GroupId β))
  | invite (id : GroupId β) (contact : PublicKey β .identity) : Op β (Except GroupError Unit)
  | disconnect (id : GroupId β) : Op β (Except GroupError (Array (ExitedPeer β)))
  | leave (id : GroupId β) (partMessage : ByteArray) : Op β (Except GroupError (LeaveResult β))
  | sendMessage (id : GroupId β) (action : Bool) (text : β) :
      Op β (Except GroupError (SendResult β))
  | sendPrivate (id : GroupId β) (member : PublicKey β .member) (action : Bool) (text : β) :
      Op β (Except GroupError UInt32)
  | sendCustom (id : GroupId β) (reliable : Bool) (data : β) :
      Op β (Except GroupError (Array (PublicKey β .member)))
  | sendCustomPrivate (id : GroupId β) (member : PublicKey β .member) (reliable : Bool)
      (data : β) : Op β (Except GroupError Unit)
  | setNick (id : GroupId β) (nick : ByteArray) : Op β (Except GroupError Unit)
  | setStatus (id : GroupId β) (status : Status) : Op β (Except GroupError Unit)
  | setIgnored (id : GroupId β) (member : PublicKey β .member) (ignored : Bool) :
      Op β (Except GroupError Unit)
  | setTopic (id : GroupId β) (topic : ByteArray) : Op β (Except GroupError Unit)
  | setRole (id : GroupId β) (member : PublicKey β .member) (role : Role) :
      Op β (Except GroupError Unit)
  | kick (id : GroupId β) (member : PublicKey β .member) :
      Op β (Except GroupError (Option (ExitedPeer β)))
  | setPeerLimit (id : GroupId β) (limit : UInt16) : Op β (Except GroupError Unit)
  /-- Returns `true` when the privacy value actually changed. -/
  | setPrivacy (id : GroupId β) (privacy : Privacy) : Op β (Except GroupError Bool)
  /-- Returns `notConnected` while members can still be on their way to us, or while we can be cut
  off from them. They would all need the new password. -/
  | setPassword (id : GroupId β) (password : β) : Op β (Except GroupError Unit)
  | setVoice (id : GroupId β) (voice : Voice) : Op β (Except GroupError Unit)
  | setTopicLock (id : GroupId β) (locked : Bool) : Op β (Except GroupError Unit)
  | list : Op β (Array (GroupId β))
  | info (id : GroupId β) : Op β (Option (GroupInfo β))
  | members (id : GroupId β) : Op β (Array (GroupMemberInfo β))
  | saveOne (id : GroupId β) : Op β (Option (SavedGroup β))

/-- Result returned when the optional `Group` layer is disabled. -/
def Op.disabled {β : Type} [WireBytes β] : {α : Type} → Op β α → α
  | _, .create .. | _, .join .. | _, .rejoin .. | _, .accept .. | _, .invite ..
  | _, .disconnect .. | _, .leave .. | _, .sendMessage .. | _, .sendPrivate ..
  | _, .sendCustom .. | _, .sendCustomPrivate .. | _, .setNick .. | _, .setStatus ..
  | _, .setIgnored .. | _, .setTopic .. | _, .setRole .. | _, .kick .. | _, .setPeerLimit ..
  | _, .setPrivacy .. | _, .setPassword .. | _, .setVoice .. | _, .setTopicLock .. =>
    .error .unknownGroup
  | _, .list | _, .members _ => #[]
  | _, .info _ | _, .saveOne _ => none

inductive Event (β : Type) [WireBytes β] where
  | invite (contact : PublicKey β .identity) (data : InviteData β) (name : ByteArray)
  | removed (group : GroupId β)
  | joined (group : GroupId β)
  | rejected (group : GroupId β) (reason : RejectReason)
  | peerJoined (group : GroupId β) (peer : PublicKey β .member)
  | peerExited (group : GroupId β) (peer : PublicKey β .member) (exit : Exit)
      (nick message : ByteArray)
  | peerNick (group : GroupId β) (peer : PublicKey β .member) (nick : ByteArray)
  | peerStatus (group : GroupId β) (peer : PublicKey β .member) (status : Status)
  | topic (group : GroupId β) (peer : Option (PublicKey β .member)) (topic : ByteArray)
  | message (group : GroupId β) (peer : PublicKey β .member) (action : Bool) (text : β)
      (id : UInt32)
  | privateMessage (group : GroupId β) (peer : PublicKey β .member) (action : Bool) (text : β)
      (id : UInt32)
  | custom (group : GroupId β) (peer : PublicKey β .member) (reliable : Bool) (data : β)
  | customPrivate (group : GroupId β) (peer : PublicKey β .member) (reliable : Bool) (data : β)
  | moderation (group : GroupId β) (source target : PublicKey β .member) (action : Action)
  | rolesChanged (group : GroupId β)
  | peerLimit (group : GroupId β) (limit : UInt16)
  | privacy (group : GroupId β) (privacy : Privacy)
  | password (group : GroupId β) (password : β)
  | topicLock (group : GroupId β) (locked : Bool)
  | voice (group : GroupId β) (voice : Voice)
  deriving DecidableEq

abbrev interface (β : Type) [WireBytes β] : Interface := ⟨Op β, Event β⟩

end Tox.Group
