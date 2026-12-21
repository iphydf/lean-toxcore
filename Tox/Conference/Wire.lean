import Tox.Base.Codec
import Tox.Base.Time
import Tox.Conference.Interface
import Tox.Crypto.Key
import Tox.Messaging.Interface
import Tox.Session.Interface

/-!
Wire formats and protocol constants for the `Conference` layer.

We send packet 96 (invites) only through `Messaging` using
`ContactPacketType.conferenceInvite`. The payload therefore starts at the invite
sub-type byte. Packets 97, 98, 99, 100, and 199 go directly through `Session`, and
the outer type byte is passed separately from the payload.
-/

namespace Tox.Conference

open Crypto

/-- Outer reliable packet type for invites (96, peer-enforced, via `Messaging`). -/
def dataInvite : UInt8 := 0x60
/-- Outer reliable packet type for session confirmation (97, peer-enforced). -/
def dataOnline : UInt8 := 0x61
/-- Outer reliable packet type for single-session packets (98, peer-enforced). -/
def dataDirect : UInt8 := 0x62
/-- Outer reliable packet type for flooded messages (99, peer-enforced). -/
def dataMessage : UInt8 := 0x63
/-- Outer reliable packet type for rejoin requests (100, peer-enforced). -/
def dataRejoin : UInt8 := 0x64
/-- Outer unreliable packet type for audio conferences (199, peer-enforced). -/
def dataUnreliable : UInt8 := 0xc7

/-- Invite sub-kinds inside packet 96 (peer-enforced). -/
def inviteNew : UInt8 := 0
def inviteAccept : UInt8 := 1
def inviteMember : UInt8 := 2

/-- Direct sub-kinds inside packet 98 (peer-enforced). -/
def directIntroduced : UInt8 := 1
def directPeerQuery : UInt8 := 8
def directPeerResponse : UInt8 := 9
def directTitle : UInt8 := 10

/-- Broadcast message sub-kinds inside packet 99 (peer-enforced). -/
def messagePing : UInt8 := 0
def messageNewPeer : UInt8 := 16
def messagePeerLeave : UInt8 := 17
def messagePeerOffline : UInt8 := 18
def messageName : UInt8 := 48
def messageTitle : UInt8 := 49
def messageText : UInt8 := 64
def messageAction : UInt8 := 65

/-- Maximum peer name length in bytes (peer-enforced). -/
def maxNameLength : Nat := Messaging.maxNameLength

/-- Maximum size of a direct packet body after the 2-byte chat number,
including the 1-byte sub-kind tag (peer-enforced). -/
def maxPeerResponse : Nat := Session.maxDataSize - 3

/-- Number of ring neighbours kept on each side of our own key. -/
def closestPerSide : Nat := 2

/-- Number of session slots reserved for incoming peer connections. -/
def freeSessions : Nat := 2

/-- Number of contacts that we remember because they want to rejoin a conference that we aren't
in. -/
def maxRejoining : Nat := 64

/-- Number of members that left a conference and that we remember. -/
def maxLeft : Nat := 64

/-- Number of recent reliable sequence numbers and kinds tracked per peer. -/
def recentMessages : Nat := 8

/-- Sliding window size for unreliable message deduplication (peer-enforced). -/
def unreliableWindow : Nat := 256

/-- The furthest that an unreliable number can be ahead of the window. -/
def unreliableAhead : Nat := 1 <<< 15

/-- The window of seen unreliable numbers moves ahead at most one number in this time. Sound
needs far less. -/
def unreliableInterval : Duration := .millis 1

/-- Wait this long for the peer list after we answered an invite. -/
def answerTimeout : Duration := .seconds 10

/-- Interval between conference keep-alive pings (peer-enforced against the 60 s offline
timeout). -/
def pingInterval : Duration := .seconds 20

/-- Slack allowing a scheduled ping to share an earlier wake-up. -/
def pingSlack : Duration := .seconds 2

/-- Inactivity timeout after which a remote peer is offline (peer-enforced). -/
def offlineTimeout : Duration := .seconds 60

/-- We answer a peer query once in this interval. Our list can be a thousand times longer. -/
def peerQueryInterval : Duration := .seconds 1

/-- Offset added to `messageSequence` on save to stay ahead of unsaved sends
(c-toxcore convention). -/
def savedMessageOffset : UInt32 := 65536

/-- Offset added to `unreliableSequence` on save to stay ahead of unsaved sends
(c-toxcore convention). -/
def savedUnreliableOffset : UInt16 := 8192

private def boundedRest [WireBytes β] (minLen maxLen : Nat) : EndCodec β β :=
  Codec.rest.filterMap
    (fun b =>
      let sz := WireBytes.size b
      if minLen ≤ sz && sz ≤ maxLen then some b else none)
    id

private def boundedLitRest [WireBytes β] (minLen maxLen : Nat) : EndCodec β ByteArray :=
  Codec.litRest.filterMap
    (fun b => if minLen ≤ b.size && b.size ≤ maxLen then some b else none)
    id

/-- 35-byte invite cookie: inviter's local chat number and conference ID. -/
structure Cookie where
  chat : UInt16
  id : Id
  deriving DecidableEq, Repr

/-- Encoded wire size of an invite cookie (2-byte chat, 1-byte type, 32-byte ID). -/
def Cookie.size : Nat := 35

instance [WireBytes β] : Wire β Cookie .bounded :=
  ⟨(Codec.u16 ×ᶜ Wire.codec).map
    (fun (chat, id) => ⟨chat, id⟩)
    (fun c => (c.chat, c.id))⟩

/-- Decode a concrete invite cookie, returning `.badCookie` for a wrong length
and `.wrongType` for an unrecognised conference type byte. -/
def Cookie.decode (raw : ByteArray) : Except ConferenceError Cookie :=
  if raw.size != Cookie.size then .error .badCookie
  else if (raw[2]? >>= ConferenceType.ofUInt8?).isNone then .error .wrongType
  else
    match Wire.decode (β := ByteArray) (α := Cookie) raw with
    | some cookie => .ok cookie
    | none => .error .badCookie

/-- Payload of packet 97 (online confirmation, 35 bytes). -/
structure Online where
  chat : UInt16
  id : Id
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β Online .bounded :=
  ⟨(Codec.u16 ×ᶜ Wire.codec).map
    (fun (chat, id) => ⟨chat, id⟩)
    (fun o => (o.chat, o.id))⟩

/-- Payload of packet 96 (invite, excluding the outer type byte 96). -/
inductive Invite where
  | new (cookie : Cookie)
  | accept (senderChat : UInt16) (cookie : Cookie)
  | member (senderChat : UInt16) (cookie : Cookie) (peerNumber : UInt16)
  deriving DecidableEq, Repr

def Invite.type : Invite → UInt8
  | .new _ => inviteNew
  | .accept .. => inviteAccept
  | .member .. => inviteMember

instance [WireBytes β] : Wire β Invite .toEnd :=
  ⟨.tagged .u8 Invite.type fun
    | 0 =>
      (Wire.codec (α := Cookie)).toEnd.case .new fun
        | .new c => some c
        | _ => none
    | 1 =>
      (Codec.u16 ×ᶜ Wire.codec (α := Cookie)).toEnd.case
        (fun (s, c) => .accept s c) fun
        | .accept s c => some (s, c)
        | _ => none
    | 2 =>
      (Codec.u16 ×ᶜ Wire.codec (α := Cookie) ×ᶜ Codec.u16).toEnd.case
        (fun (s, c, n) => .member s c n) fun
        | .member s c n => some (s, c, n)
        | _ => none
    | _ => .fail⟩

/-- Payload codec for packet 100 (rejoin). Encodes 33 bytes and accepts
trailing bytes on decode to match c-toxcore. -/
def rejoinCodec [WireBytes β] : EndCodec β Id :=
  (Wire.codec (α := Id) ×ᶜ Codec.rest).map (·.1) (·, WireBytes.empty)

/-- Outer framing of packets 98, 99, and 199: remote chat number and raw body. -/
structure ChatFrame (β : Type) where
  chat : UInt16
  body : β
  deriving DecidableEq

instance [WireBytes β] : Wire β (ChatFrame β) .toEnd :=
  ⟨(Codec.u16 ×ᶜ Codec.rest).map
    (fun (chat, body) => ⟨chat, body⟩)
    (fun f => (f.chat, f.body))⟩

/-- One entry in a `directPeerResponse` (packet 98, sub-kind 9). -/
structure PeerEntry (β : Type) [WireBytes β] where
  number : UInt16
  key : PublicKey β .identity
  nodeId : PublicKey β .node
  name : ByteArray
  deriving DecidableEq

private def nameField [WireBytes β] : BoundedCodec β ByteArray :=
  (Codec.lenPrefixed (Codec.u8.map UInt8.toNat Nat.toUInt8) maxNameLength).filterMap
    WireBytes.toBytes? WireBytes.ofBytes

instance [WireBytes β] : Wire β (PeerEntry β) .bounded :=
  ⟨(Codec.u16 ×ᶜ Wire.codec ×ᶜ Wire.codec ×ᶜ nameField).map
    (fun (n, k, d, name) => ⟨n, k, d, name⟩)
    (fun e => (e.number, e.key, e.nodeId, e.name))⟩

/-- Decode up to `maxPeers` valid peer entries, stopping before the first
truncated or oversized entry. -/
def decodePeerEntries [WireBytes β] (data : β) : BoundedArray maxPeers (PeerEntry β) :=
  Codec.decodePrefix maxPeers Wire.codec data

/-- Pack encoded peer entries into response chunks that fit within
`maxPeerResponse` once the 1-byte sub-kind tag is prepended. -/
def packPeerEntries [WireBytes β] (entries : Array (PeerEntry β)) : Array β :=
  let (chunks, cur) := entries.foldl (init := (#[], WireBytes.empty)) fun (acc, cur) entry =>
    let raw := Wire.encode (β := β) entry
    if !WireBytes.isEmpty cur && 1 + WireBytes.size cur + WireBytes.size raw > maxPeerResponse then
      (acc.push cur, raw)
    else
      (acc, WireBytes.append cur raw)
  if WireBytes.isEmpty cur then chunks else chunks.push cur

/-- Body of packet 98 (direct, after the 2-byte chat number). -/
inductive Direct (β : Type) where
  | introduced
  | peerQuery
  | peerResponse (entries : β)
  | title (title : ByteArray)
  deriving DecidableEq

def Direct.type : Direct β → UInt8
  | .introduced => directIntroduced
  | .peerQuery => directPeerQuery
  | .peerResponse _ => directPeerResponse
  | .title _ => directTitle

instance [WireBytes β] : Wire β (Direct β) .toEnd :=
  ⟨.tagged .u8 Direct.type fun
    | 1 =>
      Codec.rest.case (fun _ => .introduced) fun
        | .introduced => some WireBytes.empty
        | _ => none
    | 8 =>
      Codec.rest.case (fun _ => .peerQuery) fun
        | .peerQuery => some WireBytes.empty
        | _ => none
    | 9 =>
      (boundedRest 1 (maxPeerResponse - 1)).case .peerResponse fun
        | .peerResponse b => some b
        | _ => none
    | 10 =>
      -- Empty titles are rejected on the wire; saves allow them.
      (boundedLitRest 1 maxTitleLength).case .title fun
        | .title t => some t
        | _ => none
    | _ => .fail⟩

/-- Payload of a `messageNewPeer` broadcast (66 bytes). -/
structure NewPeer (β : Type) [WireBytes β] where
  number : UInt16
  key : PublicKey β .identity
  nodeId : PublicKey β .node
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (NewPeer β) .bounded :=
  ⟨(Codec.u16 ×ᶜ Wire.codec ×ᶜ Wire.codec).map
    (fun (n, k, d) => ⟨n, k, d⟩)
    (fun p => (p.number, p.key, p.nodeId))⟩

/-- Validated sub-kind and payload of a flooded conference message. -/
inductive MessageBody (β : Type) [WireBytes β] where
  | ping
  | newPeer (peer : NewPeer β)
  | peerLeave (number : UInt16)
  | peerOffline (number : UInt16)
  | name (name : ByteArray)
  | title (title : ByteArray)
  | text (text : β)
  | action (text : β)
  deriving DecidableEq

def MessageBody.type [WireBytes β] : MessageBody β → UInt8
  | .ping => messagePing
  | .newPeer _ => messageNewPeer
  | .peerLeave _ => messagePeerLeave
  | .peerOffline _ => messagePeerOffline
  | .name _ => messageName
  | .title _ => messageTitle
  | .text _ => messageText
  | .action _ => messageAction

instance [WireBytes β] : Wire β (MessageBody β) .toEnd :=
  ⟨.tagged .u8 MessageBody.type fun
    | 0 =>
      (boundedRest 0 maxMessageLength).case (fun _ => .ping) fun
        | .ping => some WireBytes.empty
        | _ => none
    | 16 =>
      (Wire.codec (α := NewPeer β)).toEnd.case .newPeer fun
        | .newPeer p => some p
        | _ => none
    | 17 =>
      Codec.u16.toEnd.case .peerLeave fun
        | .peerLeave n => some n
        | _ => none
    | 18 =>
      Codec.u16.toEnd.case .peerOffline fun
        | .peerOffline n => some n
        | _ => none
    | 48 =>
      (boundedLitRest 0 maxNameLength).case .name fun
        | .name n => some n
        | _ => none
    | 49 =>
      (boundedLitRest 1 maxTitleLength).case .title fun
        | .title t => some t
        | _ => none
    | 64 =>
      (boundedRest 1 maxMessageLength).case .text fun
        | .text t => some t
        | _ => none
    | 65 =>
      (boundedRest 1 maxMessageLength).case .action fun
        | .action t => some t
        | _ => none
    | _ => .fail⟩

/-- Body of packet 99 (flooded message, after the 2-byte chat number). -/
structure Message (β : Type) [WireBytes β] where
  peerNumber : UInt16
  messageSequence : UInt32
  body : MessageBody β
  deriving DecidableEq

instance [WireBytes β] : Wire β (Message β) .toEnd :=
  ⟨(Codec.u16 ×ᶜ Codec.u32 ×ᶜ Wire.codec).map
    (fun (p, m, b) => ⟨p, m, b⟩)
    (fun msg => (msg.peerNumber, msg.messageSequence, msg.body))⟩

/-- Body of packet 199 (unreliable packet, after the 2-byte chat number). -/
structure UnreliableBody (β : Type) where
  peerNumber : UInt16
  messageSequence : UInt16
  data : β
  deriving DecidableEq

instance [WireBytes β] : Wire β (UnreliableBody β) .toEnd :=
  ⟨(Codec.u16 ×ᶜ Codec.u16 ×ᶜ boundedRest 1 maxUnreliableLength).map
    (fun (p, m, d) => ⟨p, m, d⟩)
    (fun l => (l.peerNumber, l.messageSequence, l.data))⟩

end Tox.Conference
