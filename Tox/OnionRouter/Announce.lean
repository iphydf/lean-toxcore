import Tox.Framework.Program
import Tox.Overlay.Interface
import Tox.Wire.Announce
import Tox.Wire.Onion

/-!
Onion announce store and data forwarding for a DHT node.

Peers announce an identity key over circuits by echoing a timed cookie
issued by this node. Contacts query the same node and send small encrypted data
packets back along the stored return path. Public group announces travel as
optional extra data on `0x87` requests and are bounded with no bypass.
-/

namespace Tox.OnionRouter

open Crypto Framework Net Wire

/-- Maximum number of announced identity keys stored. -/
def maxEntries : Nat := 160

/-- Maximum number of public groups stored. -/
def maxGroups : Nat := 512

/-- Maximum number of member announces stored per group. -/
def maxGroupAnnounces : Nat := 16

/-- Minimum received announce request size including the 3-hop return path
(peer-enforced). Also the exact size of an old `0x83` request. -/
def minAnnounceRequestRecv : Nat :=
  1 + 24 + 32 + (32 + 32 + 32 + 8) + macSize + returnSize * 3

/-- Minimum received `0x85` data request overhead including the MAC and 3-hop
return path (peer-enforced). Valid packets are strictly longer. -/
def minDataRequestRecv : Nat :=
  1 + 32 + 24 + 32 + macSize + returnSize * 3

example : minAnnounceRequestRecv + maxPublicAnnounceSize = maxAnnounceRequestRecv := rfl

/-- Stored announce mapping an identity key to a return path and data key. -/
structure AnnounceEntry (β : Type) [WireBytes β] where
  key : PublicKey β .identity
  source : SocketAddr
  returnPath : Return β 3
  dataKey : PublicKey β .data
  time : Time
  deriving DecidableEq

/-- One stored group member announce with its last-seen time. -/
structure StoredGroupAnnounce (β : Type) [WireBytes β] where
  announce : GroupAnnounce β
  seenAt : Time
  deriving DecidableEq

/-- Stored public announces for members of one group. -/
structure GroupEntry (β : Type) [WireBytes β] where
  /-- Member announces ordered oldest first, deduplicated by member key. -/
  announces : BoundedArray maxGroupAnnounces (StoredGroupAnnounce β) := .empty
  /-- Monotonic time of the most recent announce for this group. -/
  time : Time
  deriving DecidableEq

/-- Bounded announce store and timed cookie key. -/
structure Announce (β σ : Type) [WireBytes β] where
  authKey : AuthKey σ
  announceLifetime : Duration := .seconds 300
  groupLifetime : Duration := .seconds 60
  entries : BoundedMap maxEntries (PublicKey β .identity) (AnnounceEntry β) := .empty
  groups : BoundedMap maxGroups (SignPublicKey β .group) (GroupEntry β) := .empty
  /-- Local public group announces, stored separately from `groups` so remote
  traffic cannot evict them. -/
  ownGroups : Std.TreeMap (SignPublicKey β .group) (GroupAnnounce β) := {}

namespace Announce

/-- True when `len` passes the pre-decrypt size check for an announce request of
the requested wire version. -/
def validAnnounceLen (version : AnnounceVersion) (len : Nat) : Bool :=
  match version with
  | .old => len == minAnnounceRequestRecv
  | .current => minAnnounceRequestRecv ≤ len && len ≤ maxAnnounceRequestRecv

/-- True when `len` passes the size check for a received `0x85` data request. -/
def validDataLen (len : Nat) : Bool :=
  minDataRequestRecv < len && len ≤ maxOnionPacket

/-- True when `kind` is an onion arrival kind and `len` passes its pre-decode
size bounds. -/
def validRawSize (type : UInt8) (len : Nat) : Bool :=
  if type == PacketType.announceRequestOld then validAnnounceLen .old len
  else if type == PacketType.announceRequest then validAnnounceLen .current len
  else if type == PacketType.onionDataRequest then validDataLen len
  else false

section Pure

variable {β σ : Type} [WireBytes β]

private def entryLive (a : Announce β σ) (now : Time) (e : AnnounceEntry β) : Bool :=
  now.since e.time < a.announceLifetime

private def groupLive (a : Announce β σ) (now : Time) (g : GroupEntry β) : Bool :=
  now.since g.time < a.groupLifetime

private def memberLive (a : Announce β σ) (now : Time) (m : StoredGroupAnnounce β) : Bool :=
  now.since m.seenAt < a.groupLifetime

private def packedAddrBytes (addr : SocketAddr) : Nat :=
  match addr.ip with
  | .v4 _ => 1 + 4 + 2
  | .v6 _ => 1 + 16 + 2

private def groupAnnounceBytes (ga : GroupAnnounce β) : Nat :=
  let addrBytes := (ga.addr.map packedAddrBytes).getD 0
  let relayBytes := (ga.relay.map fun r => packedAddrBytes r.addr + 32).getD 0
  32 + 2 + addrBytes + relayBytes

/-- Total packed wire bytes of all stored identity entries. -/
def entryBytes (a : Announce β σ) : Nat :=
  a.entries.foldl (init := 0) fun n _ e =>
    n + 32 + packedAddrBytes e.source + returnSize * 3 + 32

/-- Total count and packed wire bytes of all stored group member announces. -/
def groupAnnounceStats (a : Announce β σ) : Nat × Nat :=
  a.groups.foldl (init := (0, 0)) fun (cnt, bs) _ g =>
    let gBytes := g.announces.foldl (fun n m => n + groupAnnounceBytes m.announce) 0
    (cnt + g.announces.size, bs + gBytes)

/-- Total packed wire bytes of this node's own public group announces. -/
def ownGroupBytes (a : Announce β σ) : Nat :=
  a.ownGroups.foldl (init := 0) fun n _ ann => n + 32 + groupAnnounceBytes ann

/-- Store or clear the local public group announce for `chatId`. If the member
key changes or is cleared, drop the old entry from `groups` as well. -/
def setOwnGroup (a : Announce β σ) (chatId : SignPublicKey β .group)
    (announce : Option (GroupAnnounce β)) : Announce β σ :=
  let oldKey? := (a.ownGroups.get? chatId).map (·.key)
  let groups := match oldKey? with
    | none => a.groups
    | some oldKey =>
      let dropOld := match announce with
        | some ann => !ann.valid || ann.key != oldKey
        | none => true
      if dropOld then
        match a.groups.get? chatId with
        | some g =>
          let kept := g.announces.filter (·.announce.key != oldKey)
          if kept.isEmpty then a.groups.erase chatId
          else (a.groups.insert chatId { g with announces := kept }).1
        | none => a.groups
      else a.groups
  match announce with
  | some ann =>
    if ann.valid then { a with groups, ownGroups := a.ownGroups.insert chatId ann }
    else { a with groups, ownGroups := a.ownGroups.erase chatId }
  | none => { a with groups, ownGroups := a.ownGroups.erase chatId }

/-- Number of non-expired identity entries at `now`. -/
def liveEntryCount (a : Announce β σ) (now : Time) : Nat :=
  a.entries.foldl (init := 0) fun n _ e => if a.entryLive now e then n + 1 else n

/-- Number of non-expired groups at `now`. -/
def liveGroupCount (a : Announce β σ) (now : Time) : Nat :=
  a.groups.foldl (init := 0) fun n _ g => if a.groupLive now g then n + 1 else n

/-- Look up a non-expired announce entry for `key`. -/
def find? (a : Announce β σ) (now : Time) (key : PublicKey β .identity) :
    Option (AnnounceEntry β) :=
  match a.entries.get? key with
  | some e => if a.entryLive now e then some e else none
  | none => none

/-- Store a valid group member announce, deduplicating by member key and
evicting the oldest member when the group is full. Returns `none` if the
announce has neither an address nor a relay, or if the group is new (and not
one of our own groups) and the group store is full after dropping expired
groups. -/
def addGroupAnnounce (a : Announce β σ) (now : Time) (p : PublicAnnounce β) :
    Option (Announce β σ) :=
  if !p.announce.valid then none
  else
    let groups := a.groups.filter fun _ g => a.groupLive now g
    let prev := ((groups.get? p.chatId).map (·.announces)).getD .empty
    let kept := prev.filter fun m => a.memberLive now m && m.announce.key != p.announce.key
    let (announces, _) := kept.pushEvictOldest ⟨p.announce, now⟩
    let entry : GroupEntry β := { announces, time := now }
    match groups.insert p.chatId entry with
    | (groups', none) => some { a with groups := groups' }
    | (_, some _) =>
      if a.ownGroups.contains p.chatId then
        let victim := groups.foldl (init := none) fun (best : Option (SignPublicKey β .group × Time)) cid g =>
          if a.ownGroups.contains cid then best
          else match best with
            | none => some (cid, g.time)
            | some (_, bt) => if g.time < bt then some (cid, g.time) else best
        match victim with
        | some (cid, _) =>
          match (groups.erase cid).insert p.chatId entry with
          | (groups', none) => some { a with groups := groups' }
          | (_, some _) => some { a with groups }
        | none => some { a with groups }
      else none

/-- Return up to `maxSentAnnounces` newest member announces for `chatId`
excluding `asker`, ordered newest first. Includes this node's own announce for
`chatId` when present. -/
def groupAnnounces (a : Announce β σ) (now : Time) (chatId : SignPublicKey β .group)
    (asker : PublicKey β .member) : BoundedArray maxSentAnnounces (GroupAnnounce β) :=
  let own? := (a.ownGroups.get? chatId).filter fun ann => ann.valid && ann.key != asker
  let ownKey? := a.ownGroups.get? chatId |>.map (·.key)
  let ext : Array (GroupAnnounce β) :=
    match a.groups.get? chatId with
    | some g =>
      if a.groupLive now g then
        g.announces.items.filterMap fun m =>
          if a.memberLive now m && m.announce.key != asker && some m.announce.key != ownKey? then
            some m.announce
          else none
      else #[]
    | none => #[]
  let all := match own? with
    | some ann => ext.push ann
    | none => ext
  let newest := all.extract (all.size - maxSentAnnounces) all.size
  BoundedArray.truncate newest.reverse

/-- Store an announce entry after dropping expired entries. When full, a new key
replaces the furthest stored key only if it is strictly closer to `base`. -/
def store [Primitives β σ] (a : Announce β σ) (base : PublicKey β .node) (now : Time)
    (entry : AnnounceEntry β) : Announce β σ :=
  let entries := a.entries.filter fun _ e => a.entryLive now e
  match entries.insert entry.key entry with
  | (entries', none) => { a with entries := entries' }
  | (entries', some _) =>
    let furthest := entries'.foldl (init := none) fun (best : Option (PublicKey β .identity)) k _ =>
      match best with
      | some f => if base.compareDistance k f == .gt then some k else some f
      | none => some k
    match furthest with
    | some f =>
      if base.compareDistance entry.key f == .lt then
        match (entries'.erase f).insert entry.key entry with
        | (entries'', none) => { a with entries := entries'' }
        | (_, some _) => { a with entries := entries' }
      else { a with entries := entries' }
    | none => { a with entries := entries' }

private def pingData (key : PublicKey β .identity) (source : SocketAddr) : β :=
  key.bytes.data ++ (onionAddr (β := β)).encode source

private def announceRequestSize (r : AnnounceRequest β) : Nat :=
  1 + 24 + 32 + WireBytes.size r.payload.cipher + returnSize * 3

private def dataRequestSize (r : DataRequest β) : Nat :=
  1 + 32 + 24 + 32 + WireBytes.size r.payload + returnSize * 3

/-- Validate and apply optional `extra` bytes before mutating identity entries. -/
private def prepareExtra (a : Announce β σ) (now : Time) (version : AnnounceVersion)
    (extra : β) : Option (Announce β σ × β) :=
  match version with
  | .old =>
    if WireBytes.isEmpty extra then some (a, WireBytes.empty) else none
  | .current =>
    if WireBytes.isEmpty extra then
      some (a, WireBytes.empty)
    else if WireBytes.size extra > maxPublicAnnounceSize then
      none
    else do
      let pub : PublicAnnounce β ← Wire.decode extra
      let stored ← a.addGroupAnnounce now pub
      let peers := stored.groupAnnounces now pub.chatId pub.announce.key
      some (stored, GroupAnnounce.listCodec.encode peers)

end Pure

section Ops

variable {β σ : Type} [WireBytes β] {below : Interface} {ε st : Type}

/-- Create an empty announce store with a fresh authentication key. -/
def init (announceLifetime : Duration := .seconds 300)
    (groupLifetime : Duration := .seconds 60) :
    Handler β σ below ε st (Announce β σ) := do
  return { authKey := ← Handler.randAuth, announceLifetime, groupLifetime }

private def respond [HasOp below (Overlay.NetOp β)] (source : SocketAddr) (returnPath : Return β 3)
    (delivery : OnionDelivery β) : Handler β σ below ε st Bool := do
  let body : β := Wire.encode delivery
  if WireBytes.isEmpty body || 1 + returnSize * 3 + WireBytes.size body > maxOnionPacket then
    return false
  let wire : β := Wire.encode (OnionPacket.response3 ⟨returnPath, body⟩)
  Handler.ask (Overlay.NetOp.sendDatagram source wire)

/-- Handle an onion request delivered by `source`, the last hop of the path.
Returns the updated store and whether a response was sent. -/
def handle [Primitives β σ] [HasOp below (Overlay.NetOp β)] (a : Announce β σ)
    (nodeHandle : BoxHandle .node) (source : SocketAddr) :
    OnionArrival β → Handler β σ below ε st (Announce β σ × Bool)
  | ⟨.announce version request, returnPath⟩ => do
    if !validAnnounceLen version (announceRequestSize request) then return (a, false)
    let some query ← Handler.keyOpen nodeHandle request.key request.nonce request.payload
      | return (a, false)
    let some nodeId ← Handler.keyBoxPublic nodeHandle | return (a, false)
    let now ← Handler.now
    -- Validate extra data and group capacity before storing the identity key.
    let some (next, extra) := a.prepareExtra now version query.extra | return (a, false)
    let data := pingData request.key source
    let (next, entry) :=
      if next.authKey.verifyTimed next.announceLifetime now query.cookie data then
        let updated := next.store nodeId now ⟨request.key, source, returnPath, query.dataKey, now⟩
        (updated, updated.find? now request.key)
      else
        (next, next.find? now query.search)
    let cookie := next.authKey.signTimed next.announceLifetime now data
    let status : AnnounceStatus β :=
      match entry with
      | none => .absent cookie
      | some e =>
        if e.key != request.key then .found e.dataKey
        else if e.dataKey == query.dataKey then .announced cookie
        else .absent cookie
    let nodes ← Handler.ask (Overlay.NetOp.closest query.search.bytes source.ip.isLan)
    let delivery? : Option (OnionDelivery β) ←
      match version with
      | .current =>
        let answer : AnnounceAnswer β .current := ⟨status, nodes, extra⟩
        let sealed? ← Handler.keySeal nodeHandle request.key answer
        pure (sealed?.map fun (nonce, payload) => .announce ⟨query.transactionId, nonce, payload⟩)
      | .old =>
        let answer : AnnounceAnswer β .old := ⟨status, nodes, WireBytes.empty⟩
        let sealed? ← Handler.keySeal nodeHandle request.key answer
        pure (sealed?.map fun (nonce, payload) => .announceOld ⟨query.transactionId, nonce, payload⟩)
    let some delivery := delivery? | return (a, false)
    let sent ← respond source returnPath delivery
    return (next, sent)
  | ⟨.data request, _⟩ => do
    if WireBytes.size request.payload ≤ macSize || !validDataLen (dataRequestSize request) then
      return (a, false)
    let some entry := a.find? (← Handler.now) request.dest | return (a, false)
    let sent ← respond entry.source entry.returnPath (.data ⟨request.nonce, request.key, request.payload⟩)
    return (a, sent)

end Ops

end Announce

end Tox.OnionRouter
