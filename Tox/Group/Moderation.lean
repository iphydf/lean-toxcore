import Tox.Group.Wire

/-!
Group moderator and observer-sanction lists with signature verification.

The founder assigns moderators and signs the group settings holding the sorted
moderator-list hash. The founder and moderators can place observer sanctions;
the issuer signs each sanction and the last editor signs the list credentials.
-/

namespace Tox.Group

open Crypto

/-- Moderation state for one group. `credentials` is `none` until a sanction
list has been signed or received, keeping a wrapped version 0 distinct from an
absent list. -/
structure Moderation (β : Type) [WireBytes β] where
  founder : Option (SignPublicKey β .member) := none
  moderators : BoundedArray maxModerators (SignPublicKey β .member) := .empty
  sanctions : BoundedArray maxSanctions (Sanction β) := .empty
  credentials : Option (Credentials β) := none
  deriving DecidableEq

namespace Moderation

section Basic

variable {β : Type} [WireBytes β]

def hasCredentials (m : Moderation β) : Bool :=
  m.credentials.isSome

def credentialsVersion (m : Moderation β) : UInt32 :=
  (m.credentials.map (·.version)).getD 0

def sanctionsChecksum (m : Moderation β) : UInt16 :=
  (m.credentials.map (·.checksum)).getD 0

private def sortKeys (keys : BoundedArray maxModerators (SignPublicKey β .member)) :
    BoundedArray maxModerators (SignPublicKey β .member) :=
  keys.sort fun a b => compare a b != .gt

private def dedupKeys (keys : BoundedArray maxModerators (SignPublicKey β .member)) :
    BoundedArray maxModerators (SignPublicKey β .member) :=
  keys.foldl (init := .empty) fun acc k =>
    if acc.contains k then acc else (acc.push k).1

def hasDuplicateKeys (keys : BoundedArray maxModerators (SignPublicKey β .member)) : Bool :=
  (dedupKeys keys).size != keys.size

private def sortSanctions (sanctions : BoundedArray maxSanctions (Sanction β)) :
    BoundedArray maxSanctions (Sanction β) :=
  sanctions.sort fun a b => compare a.signature b.signature != .gt

private def dedupSanctions (sanctions : BoundedArray maxSanctions (Sanction β)) :
    BoundedArray maxSanctions (Sanction β) :=
  sanctions.foldl (init := .empty) fun acc s =>
    if acc.any (·.target == s.target) then acc else (acc.push s).1

def hasDuplicateTargets (sanctions : BoundedArray maxSanctions (Sanction β)) : Bool :=
  (dedupSanctions sanctions).size != sanctions.size

/-- True when `next` is strictly newer than `cur`, allowing 32-bit wrap from
`0xffffffff` to `0`. -/
def versionNewer (cur next : UInt32) : Bool :=
  (next == 0 && cur == 0xffffffff) || (next > cur && !(cur == 0 && next == 0xffffffff))

/-- True when `next` equals `cur` or is strictly newer (with 32-bit wrap). -/
def versionNewerOrEq (cur next : UInt32) : Bool :=
  next == cur || versionNewer cur next

/-- True when `key` belongs to the founder or a current moderator. -/
def canModerate (m : Moderation β) (key : SignPublicKey β .member) : Bool :=
  m.founder == some key || m.moderators.contains key

/-- Check if all signers of our sanctions can still moderate. Other members refuse the
list of a former moderator, even if it has a higher version. -/
def signedByModerators (m : Moderation β) : Bool :=
  m.credentials.all (m.canModerate ·.signer) && m.sanctions.all (m.canModerate ·.setter)

/-- True when `c` should replace the current credentials. On equal versions,
the higher checksum breaks ties between concurrent moderators. -/
def shouldReplace (m : Moderation β) (c : Credentials β) : Bool :=
  !m.signedByModerators || match m.credentials with
    | none => true
    | some cur =>
      if c.version == cur.version then c.checksum > cur.checksum
      else versionNewer cur.version c.version

/-- Replace the moderator list, deduplicating and sorting by signing key. -/
def setModerators (m : Moderation β)
    (moderators : BoundedArray maxModerators (SignPublicKey β .member)) : Moderation β :=
  { m with moderators := sortKeys (dedupKeys moderators) }

/-- Add a moderator without creating duplicates. Returns `none` when full. -/
def addModerator (m : Moderation β) (key : SignPublicKey β .member) : Option (Moderation β) :=
  if m.moderators.contains key then some m
  else
    match m.moderators.push key with
    | (mods, none) => some { m with moderators := sortKeys mods }
    | (_, some _) => none

/-- Remove a moderator. Returns `none` if absent. -/
def removeModerator (m : Moderation β) (key : SignPublicKey β .member) : Option (Moderation β) :=
  if m.moderators.contains key then
    some { m with moderators := m.moderators.filter (· != key) }
  else none

def isObserver (m : Moderation β) (target : PublicKey β .member) : Bool :=
  m.sanctions.any (·.target == target)

end Basic

section CryptoOps

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- SHA-256 hash of a sorted moderator list (all zeros when empty). -/
def hashOf (moderators : BoundedArray maxModerators (SignPublicKey β .member)) : Hash32 β :=
  if moderators.isEmpty then Hash32.zero
  else
    Crypto.sha256 ((sortKeys moderators).foldl (fun acc k => acc ++ k.bytes.data) WireBytes.empty)

def moderatorsHash (m : Moderation β) : Hash32 β :=
  hashOf m.moderators

/-- SHA-256 hash of sanction signatures followed by little-endian `version`
(matching c-toxcore on little-endian hosts), or all zeros when empty. -/
def sanctionsHash (sanctions : BoundedArray maxSanctions (Sanction β)) (version : UInt32)
    (sorted : Bool) : Hash32 β :=
  if sanctions.isEmpty then Hash32.zero
  else
    let items := if sorted then sortSanctions sanctions else sanctions
    let sigs := items.foldl (fun acc s => acc ++ s.signature.bytes.data) WireBytes.empty
    Crypto.sha256 (Codec.u32le.put version sigs)

/-- Return `some true` if `c.hash` matches the sorted list, `some false` if it
matches only the unsorted list, or `none` if neither matches. -/
private def matchHash (sanctions : BoundedArray maxSanctions (Sanction β)) (c : Credentials β) :
    Option Bool :=
  if c.hash == sanctionsHash sanctions c.version true then some true
  else if c.hash == sanctionsHash sanctions c.version false then some false
  else none

private def orderFor (sanctions : BoundedArray maxSanctions (Sanction β)) (c : Credentials β) :
    BoundedArray maxSanctions (Sanction β) :=
  match matchHash sanctions c with
  | some false => sanctions
  | _ => sortSanctions sanctions

/-- Verify credentials for `sanctions`. When `synced` is true, reject older
versions except on 32-bit wrap from `0xffffffff` to `0`. -/
def credentialsValid (m : Moderation β) (sanctions : BoundedArray maxSanctions (Sanction β))
    (c : Credentials β) (synced : Bool) : Bool :=
  let versionOk := !synced || !m.signedByModerators || match m.credentials with
    | none => true
    | some cur => versionNewerOrEq cur.version c.version
  m.canModerate c.signer
    && (matchHash sanctions c).isSome
    && c.checksum == c.hash.checksum
    && versionOk
    && c.signer.verify c.hash.bytes.data c.signature

/-- Verify one observer sanction. -/
def sanctionValid (m : Moderation β) (s : Sanction β) : Bool :=
  m.canModerate s.setter
    && s.time != 0
    && s.setter.verify (Sanction.signedBytes s.setter s.time s.target) s.signature

/-- Verify all sanctions (with unique targets) and the list credentials. -/
def listValid (m : Moderation β) (list : SanctionList β) (synced : Bool) : Bool :=
  !hasDuplicateTargets list.sanctions
    && list.sanctions.all m.sanctionValid
    && m.credentialsValid list.sanctions list.credentials synced

/-- Replace the sanction list with an already-verified list. Keeps the incoming
order when `credentials` verified only against the unsorted hash. -/
def setSanctions (m : Moderation β) (list : SanctionList β) : Moderation β :=
  let unique := dedupSanctions list.sanctions
  { m with sanctions := orderFor unique list.credentials, credentials := some list.credentials }

/-- Add a sanction issued by another peer using updated list credentials. -/
def addSanction (m : Moderation β) (s : Sanction β) (c : Credentials β) (synced : Bool) :
    Option (Moderation β) := do
  guard (!m.isObserver s.target && m.sanctionValid s)
  let (pushed, none) := m.sanctions.push s | none
  guard (m.credentialsValid pushed c synced)
  some { m with sanctions := orderFor pushed c, credentials := some c }

/-- Remove an observer sanction using updated list credentials from a peer. -/
def removeObserver (m : Moderation β) (target : PublicKey β .member) (c : Credentials β)
    (synced : Bool) : Option (Moderation β) := do
  guard (m.isObserver target)
  let kept := m.sanctions.filter (·.target != target)
  guard (m.credentialsValid kept c synced)
  some { m with sanctions := orderFor kept c, credentials := some c }

/-- Rebuild and sign the sanction-list credentials, incrementing the version. -/
def sign {M : Type → Type u} [Monad M] (m : Moderation β) (signer : SignPublicKey β .member)
    (signFn : β → M (Option (Signature β))) : M (Option (Moderation β)) := do
  let version : UInt32 := match m.credentials with
    | none => 1
    | some cur => cur.version + 1
  let sorted := sortSanctions m.sanctions
  let hash := sanctionsHash sorted version true
  let some signature ← signFn hash.bytes.data | return none
  let creds : Credentials β :=
    { version, hash, checksum := hash.checksum, signer, signature }
  return some { m with sanctions := sorted, credentials := some creds }

/-- Add an observer sanction and re-sign the list. Uses the fixed timestamp 1
to match c-toxcore for deterministic signatures and hashes. -/
def makeObserver {M : Type → Type u} [Monad M] (m : Moderation β)
    (signer : SignPublicKey β .member) (signFn : β → M (Option (Signature β)))
    (target : PublicKey β .member) : M (Option (Moderation β × Sanction β)) := do
  if m.sanctions.isFull || !m.canModerate signer || m.isObserver target then return none
  let time : UInt64 := 1
  let some signature ← signFn (Sanction.signedBytes signer time target) | return none
  let sanction : Sanction β := ⟨signer, time, target, signature⟩
  let (pushed, none) := m.sanctions.push sanction | return none
  let some signed ← ({ m with sanctions := pushed }).sign signer signFn | return none
  return some (signed, sanction)

/-- Remove an observer sanction and re-sign the list. Requires `signer` to be
the founder or a moderator. -/
def freeObserver {M : Type → Type u} [Monad M] (m : Moderation β)
    (signer : SignPublicKey β .member) (signFn : β → M (Option (Signature β)))
    (target : PublicKey β .member) : M (Option (Moderation β)) := do
  if !m.canModerate signer || !m.isObserver target then return none
  ({ m with sanctions := m.sanctions.filter (·.target != target) }).sign signer signFn

/-- Re-sign sanctions created by a demoted `setter`, and also re-sign the list
credentials if `setter` was the last credential signer. Returns `true` when the
credentials changed and must be broadcast. The signer is the founder, who is never an
observer. -/
def adopt {M : Type → Type u} [Monad M] (m : Moderation β) (signer : SignPublicKey β .member)
    (signFn : β → M (Option (Signature β))) (setter : SignPublicKey β .member) :
    M (Option (Moderation β × Bool)) := do
  if !m.canModerate signer then return none
  let hasSanction := m.sanctions.any (·.setter == setter)
  let credBySetter := m.credentials.any (·.signer == setter)
  if !hasSanction && !credBySetter then return some (m, false)
  let mut updated : BoundedArray maxSanctions (Sanction β) := .empty
  for s in m.sanctions.items do
    if signer.boxKey == some s.target then continue
    let s' ←
      if s.setter == setter then do
        let some sig ← signFn (Sanction.signedBytes signer s.time s.target) | return none
        pure { s with setter := signer, signature := sig }
      else pure s
    updated := (updated.push s').1
  let some signed ← ({ m with sanctions := updated }).sign signer signFn | return none
  return some (signed, true)

end CryptoOps

end Moderation

end Tox.Group
