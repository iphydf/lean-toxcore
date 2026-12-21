import Std.Data.TreeMap
import Tox.Crypto.Box
import Tox.Crypto.Noise

/-!
Key ring for long-term secret keys (node, identity, group, and member).

Layers receive opaque handles tagged with a role and cannot print, compare, or
export them. The key ring caches derived shared keys up to a fixed limit with
least-recently-used eviction, and removes all cached entries for a handle when
that handle is dropped. Only startup and save code at the edge may import or
export secret keys.
-/

namespace Tox.Crypto

/-- Roles of long-term X25519 keys held by the key ring. -/
inductive BoxRole where
  | node
  | identity
  | member
  deriving DecidableEq, Ord, Hashable, Repr

def BoxRole.toKeyRole : BoxRole → KeyRole
  | .node => .node
  | .identity => .identity
  | .member => .member

/-- Opaque handle to a long-term X25519 key. It cannot be printed or compared. -/
structure BoxHandle (role : BoxRole) where
  private mk ::
  private id : Nat

/-- Opaque handle to a long-term Ed25519 signing key. It cannot be printed or
compared. -/
structure SignHandle (role : SignRole) where
  private mk ::
  private id : Nat

/-- Maximum number of derived shared keys kept in the cache. -/
def maxSharedCache : Nat := 512

/-- Key identifying one cached shared key: local handle ID and peer public key. -/
structure CacheKey (β : Type) [WireBytes β] where
  handleId : Nat
  peer : Fixed β 32
  deriving DecidableEq

instance [WireBytes β] : Ord (CacheKey β) where
  compare a b := (compare a.handleId b.handleId).then (compare a.peer b.peer)

private structure BoxEntry (β σ : Type) [WireBytes β] where
  secret : σ
  pub : Fixed β 32

private structure SignEntry (β σ : Type) [WireBytes β] where
  seed : σ
  pub : Fixed β 32
  boxPub : Fixed β 32

/-- Store of long-term secret keys and a bounded cache of derived shared keys. -/
structure KeyRing (β σ : Type) [WireBytes β] where
  private mk ::
  private nextId : Nat := 1
  private boxKeys : Std.TreeMap Nat (BoxEntry β σ) := {}
  private signKeys : Std.TreeMap Nat (SignEntry β σ) := {}
  private cache : BoundedMap maxSharedCache (CacheKey β) (SharedKey σ × Nat) := .empty
  private lru : Std.TreeMap Nat (CacheKey β) := {}
  private stamp : Nat := 0

namespace KeyRing

section Basic

variable {β σ : Type} [WireBytes β]

def empty : KeyRing β σ := {}

def cacheSize (kr : KeyRing β σ) : Nat := kr.cache.size
def boxCount (kr : KeyRing β σ) : Nat := kr.boxKeys.size
def signCount (kr : KeyRing β σ) : Nat := kr.signKeys.size

def boxPublic? (kr : KeyRing β σ) (h : BoxHandle r) : Option (PublicKey β r.toKeyRole) :=
  kr.boxKeys[h.id]?.map fun e => ⟨e.pub⟩

def signPublic? (kr : KeyRing β σ) (h : SignHandle r) : Option (SignPublicKey β r) :=
  kr.signKeys[h.id]?.map fun e => ⟨e.pub⟩

private def evictHandle (kr : KeyRing β σ) (id : Nat) : KeyRing β σ :=
  let removed := kr.cache.foldl (init := #[]) fun acc ck (_, st) =>
    if ck.handleId == id then acc.push (ck, st) else acc
  let (cache, lru) := removed.foldl (init := (kr.cache, kr.lru)) fun (c, l) (ck, st) =>
    (c.erase ck, l.erase st)
  { kr with cache, lru }

/-- Remove a group signing key. -/
def dropGroup (kr : KeyRing β σ) (h : SignHandle .group) : KeyRing β σ :=
  { kr with signKeys := kr.signKeys.erase h.id }

/-- Remove a member signing key, its box key, and all cached shared keys for it. -/
def dropMember (kr : KeyRing β σ) (sh : SignHandle .member) (bh : BoxHandle .member) :
    KeyRing β σ :=
  let kr := kr.evictHandle bh.id
  { kr with signKeys := kr.signKeys.erase sh.id, boxKeys := kr.boxKeys.erase bh.id }

/-- Export a long-term box secret key (for save code at the edge only). -/
def exportBox? (kr : KeyRing β σ) (h : BoxHandle r) : Option (SecretKey σ r.toKeyRole) :=
  kr.boxKeys[h.id]?.map fun e => ⟨e.secret⟩

/-- Export a long-term signing key seed (for save code at the edge only). -/
def exportSign? (kr : KeyRing β σ) (h : SignHandle r) : Option (SignSecretKey σ r) :=
  kr.signKeys[h.id]?.map fun e => ⟨e.seed⟩

end Basic

section CryptoOps

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- Insert a long-term X25519 key (for node startup and save import). -/
def insertBox (kr : KeyRing β σ) (role : BoxRole) (key : SecretKey σ role.toKeyRole) :
    BoxHandle role × PublicKey β role.toKeyRole × KeyRing β σ :=
  let id := kr.nextId
  let pub := Primitives.publicKey key.secret
  let kr := { kr with nextId := id + 1, boxKeys := kr.boxKeys.insert id ⟨key.secret, pub⟩ }
  (⟨id⟩, ⟨pub⟩, kr)

/-- Import a group Ed25519 signing key (for save import). -/
def importGroupKey (kr : KeyRing β σ) (key : SignSecretKey σ .group) :
    SignHandle .group × SignPublicKey β .group × PublicKey β .group × KeyRing β σ :=
  let id := kr.nextId
  let pub := Primitives.signPublic key.secret
  let boxSec := Primitives.signBoxSecret (β := β) key.secret
  let boxPub := Primitives.publicKey boxSec
  let kr := { kr with nextId := id + 1, signKeys := kr.signKeys.insert id ⟨key.secret, pub, boxPub⟩ }
  (⟨id⟩, ⟨pub⟩, ⟨boxPub⟩, kr)

/-- Import a member Ed25519 signing key and cache its derived X25519 box key. -/
def importMemberKey (kr : KeyRing β σ) (key : SignSecretKey σ .member) :
    SignHandle .member × BoxHandle .member × SignPublicKey β .member × PublicKey β .member ×
      KeyRing β σ :=
  let sid := kr.nextId
  let bid := sid + 1
  let pub := Primitives.signPublic key.secret
  let boxSec := Primitives.signBoxSecret (β := β) key.secret
  let boxPub := Primitives.publicKey boxSec
  let kr :=
    { kr with
      nextId := bid + 1
      signKeys := kr.signKeys.insert sid ⟨key.secret, pub, boxPub⟩
      boxKeys := kr.boxKeys.insert bid ⟨boxSec, boxPub⟩ }
  (⟨sid⟩, ⟨bid⟩, ⟨pub⟩, ⟨boxPub⟩, kr)

/-- Generate and store a fresh group signing key. -/
def createGroupKey (kr : KeyRing β σ) (e : Entropy β σ) :
    SignHandle .group × SignPublicKey β .group × PublicKey β .group × KeyRing β σ × Entropy β σ :=
  let (key, e) := e.signSecretKey (role := .group)
  let (h, spk, bpk, kr) := kr.importGroupKey key
  (h, spk, bpk, kr, e)

/-- Generate and store a fresh member signing key and box-only handle. -/
def createMemberKey (kr : KeyRing β σ) (e : Entropy β σ) :
    SignHandle .member × BoxHandle .member × SignPublicKey β .member × PublicKey β .member ×
      KeyRing β σ × Entropy β σ :=
  let (key, e) := e.signSecretKey (role := .member)
  let (sh, bh, spk, bpk, kr) := kr.importMemberKey key
  (sh, bh, spk, bpk, kr, e)

private def remember (kr : KeyRing β σ) (ck : CacheKey β) (sk : SharedKey σ) : KeyRing β σ :=
  let st := kr.stamp + 1
  let (cache, lru) :=
    if kr.cache.isFull && !kr.cache.contains ck then
      match kr.lru.minEntry? with
      | some (oldSt, oldCk) => (kr.cache.erase oldCk, kr.lru.erase oldSt)
      | none => (kr.cache, kr.lru)
    else (kr.cache, kr.lru)
  match cache.insert ck (sk, st) with
  | (cache', none) => { kr with cache := cache', lru := lru.insert st ck, stamp := st }
  | _ => kr

private def sharedFor (kr : KeyRing β σ) (h : BoxHandle r) (peer : PublicKey β s) :
    Option (SharedKey σ) × KeyRing β σ :=
  let ck : CacheKey β := ⟨h.id, peer.bytes⟩
  match kr.cache.get? ck with
  | some (sk, oldSt) =>
    let st := kr.stamp + 1
    let (cache', _) := kr.cache.insert ck (sk, st)
    let lru' := (kr.lru.erase oldSt).insert st ck
    (some sk, { kr with cache := cache', lru := lru', stamp := st })
  | none =>
    match kr.boxKeys[h.id]? with
    | none => (none, kr)
    | some entry =>
      match Primitives.shared entry.secret peer.bytes with
      | none => (none, kr)
      | some raw =>
        let sk : SharedKey σ := ⟨raw⟩
        (some sk, kr.remember ck sk)

/-- Seal `plain` to `peer` with a freshly random nonce using handle `h`. -/
def sealFresh (kr : KeyRing β σ) (h : BoxHandle r) (peer : PublicKey β s) (plain : β)
    (e : Entropy β σ) : Option (Nonce β × β) × KeyRing β σ × Entropy β σ :=
  let (sk?, kr) := kr.sharedFor h peer
  match sk? with
  | none => (none, kr, e)
  | some sk =>
    let (nonce, cipher, e) := sk.sealFreshRaw plain e
    (some (nonce, cipher), kr, e)

/-- Open `cipher` from `peer` using handle `h`. Only update the cache when
decryption succeeds, so bad ciphertexts cannot churn it. -/
def openRaw (kr : KeyRing β σ) (h : BoxHandle r) (peer : PublicKey β s) (nonce : Nonce β)
    (cipher : β) : Option β × KeyRing β σ :=
  let (sk?, kr') := kr.sharedFor h peer
  match sk? with
  | none => (none, kr)
  | some sk =>
    match sk.openRaw nonce cipher with
    | some plain => (some plain, kr')
    | none => (none, kr)

/-- Mix the raw X25519 output of identity handle `h` and `peer` into a Noise
chaining key without touching the shared-key cache. -/
def mixKey (kr : KeyRing β σ) (h : BoxHandle .identity) (peer : PublicKey β r)
    (ck : Noise.ChainKey σ) : Option (Noise.ChainKey σ × Noise.CipherKey σ) := do
  let entry ← kr.boxKeys[h.id]?
  Noise.mixKeyWith (⟨entry.secret⟩ : SecretKey σ .identity) peer ck

/-- Sign `msg` using signing handle `h`. -/
def sign (kr : KeyRing β σ) (h : SignHandle r) (msg : β) : Option (Signature β) :=
  kr.signKeys[h.id]?.map fun entry => ⟨Primitives.sign entry.seed msg⟩

/-- Seal a 3-hop UDP onion packet using the node handle for hop 1. -/
def sealOnion3 (kr : KeyRing β σ) (h : BoxHandle .node) (hop1 : PublicKey β .node)
    (k2 k3 : SharedKey σ) (step3 : β) (wrap2 wrap1 : β → β) (e : Entropy β σ) :
    Option (Nonce β × β) × KeyRing β σ × Entropy β σ :=
  let (sk?, kr) := kr.sharedFor h hop1
  match sk? with
  | none => (none, kr, e)
  | some k1 =>
    let (nonce, cipher, e) := Crypto.sealOnion3 k1 k2 k3 step3 wrap2 wrap1 e
    (some (nonce, cipher), kr, e)

/-- Seal an onion data request using the identity handle for the inner box. -/
def sealOnionData (kr : KeyRing β σ) (h : BoxHandle .identity)
    (contact : PublicKey β .identity) (innerPlain : β) (wrapOuter : β → β)
    (targets : Array (PublicKey β .data)) (e : Entropy β σ) :
    Option (Nonce β × Array (Option (PublicKey β .onion × β))) × KeyRing β σ × Entropy β σ :=
  let (sk?, kr) := kr.sharedFor h contact
  match sk? with
  | none => (none, kr, e)
  | some innerKey =>
    let (nonce, boxes, e) := Crypto.sealOnionData innerKey innerPlain wrapOuter targets e
    (some (nonce, boxes), kr, e)

end CryptoOps

section Spec

variable {β σ : Type} [WireBytes β] [Primitives β σ]

/-- `kr` stores `sk` under `h` and every cached shared key for `h` matches `sk`. -/
def HoldsBox (kr : KeyRing β σ) (h : BoxHandle r) (sk : SecretKey σ r.toKeyRole) : Prop :=
  (∃ e, kr.boxKeys[h.id]? = some e ∧ e.secret = sk.secret)
    ∧ ∀ (peer : Fixed β 32) (shared : SharedKey σ) (st : Nat),
        kr.cache.get? ⟨h.id, peer⟩ = some (shared, st) →
          Primitives.shared sk.secret peer = some shared.secret

/-- No box key or cached shared key uses an ID at or above `nextId`. -/
def FreshIds (kr : KeyRing β σ) : Prop :=
  (∀ id, kr.nextId ≤ id → kr.boxKeys[id]? = none)
    ∧ ∀ id peer, kr.nextId ≤ id → kr.cache.get? ⟨id, peer⟩ = none

omit [Primitives β σ] in
theorem freshIds_empty [Std.TransOrd (CacheKey β)] :
    (empty (β := β) (σ := σ)).FreshIds := by
  refine ⟨fun _ _ => by simp [empty], fun _ _ _ => by simp [empty, BoundedMap.get?, BoundedMap.empty]⟩

private theorem sharedFor_fst_of_holds {kr : KeyRing β σ} {h : BoxHandle r}
    {sk : SecretKey σ r.toKeyRole} (hh : kr.HoldsBox h sk) (peer : PublicKey β s) :
    (kr.sharedFor h peer).1 = sk.shared peer := by
  rcases hh with ⟨⟨entry, hbox, hsec⟩, hcache⟩
  unfold sharedFor
  dsimp only
  cases hc : kr.cache.get? ⟨h.id, peer.bytes⟩ with
  | some p =>
    rcases p with ⟨shared, st⟩
    have hs := hcache peer.bytes shared st hc
    cases shared
    simp [SecretKey.shared, hs]
  | none =>
    simp only [hbox, hsec, SecretKey.shared]
    cases Primitives.shared sk.secret peer.bytes <;> rfl

theorem openRaw_of_holds {kr : KeyRing β σ} {h : BoxHandle r}
    {sk : SecretKey σ r.toKeyRole} (hh : kr.HoldsBox h sk) (peer : PublicKey β s)
    (nonce : Nonce β) (cipher : β) :
    (kr.openRaw h peer nonce cipher).1 =
      (sk.shared peer).bind (fun shared => shared.openRaw nonce cipher) := by
  unfold openRaw
  have hfst := sharedFor_fst_of_holds hh peer
  cases hsf : kr.sharedFor h peer with
  | mk sk? kr' =>
    rw [hsf] at hfst
    dsimp only at hfst
    rw [hfst]
    cases sk.shared peer with
    | none => rfl
    | some shared =>
      dsimp only [Option.bind]
      cases shared.openRaw nonce cipher <;> rfl

theorem openRaw_snd_of_none {kr : KeyRing β σ} {h : BoxHandle r}
    {peer : PublicKey β s} {nonce : Nonce β} {cipher : β}
    (hnone : (kr.openRaw h peer nonce cipher).1 = none) :
    (kr.openRaw h peer nonce cipher).2 = kr := by
  unfold openRaw at hnone ⊢
  cases hsf : kr.sharedFor h peer with
  | mk sk? kr' =>
    cases sk? with
    | none => rfl
    | some shared =>
      dsimp only
      cases ho : shared.openRaw nonce cipher with
      | none => rfl
      | some _ => simp [hsf, ho] at hnone

theorem mixKey_of_holds {kr : KeyRing β σ} {h : BoxHandle .identity}
    {sk : SecretKey σ .identity} (hh : kr.HoldsBox h sk) (peer : PublicKey β s)
    (ck : Noise.ChainKey σ) :
    kr.mixKey h peer ck = Noise.mixKeyWith sk peer ck := by
  rcases hh with ⟨⟨entry, hbox, hsec⟩, _⟩
  cases sk
  simp [mixKey, hbox, hsec]

theorem sealFresh_of_holds {kr : KeyRing β σ} {h : BoxHandle r}
    {sk : SecretKey σ r.toKeyRole} (hh : kr.HoldsBox h sk) (peer : PublicKey β s)
    (plain : β) (e : Entropy β σ) :
    ((kr.sealFresh h peer plain e).1, (kr.sealFresh h peer plain e).2.2) =
      match sk.shared peer with
      | none => (none, e)
      | some shared =>
        let (n, c, e') := shared.sealFreshRaw plain e
        (some (n, c), e') := by
  unfold sealFresh
  have hfst := sharedFor_fst_of_holds hh peer
  cases hsf : kr.sharedFor h peer with
  | mk sk? kr' =>
    rw [hsf] at hfst
    dsimp only at hfst
    rw [hfst]
    cases sk.shared peer <;> rfl

theorem holdsBox_insertBox_self {kr : KeyRing β σ} (hf : kr.FreshIds)
    (role : BoxRole) (sk : SecretKey σ role.toKeyRole) :
    (kr.insertBox role sk).2.2.HoldsBox (kr.insertBox role sk).1 sk := by
  refine ⟨⟨⟨sk.secret, Primitives.publicKey sk.secret⟩, by simp [insertBox], rfl⟩, ?_⟩
  intro peer shared st hc
  dsimp only [insertBox] at hc
  rw [hf.2 kr.nextId peer (Nat.le_refl _)] at hc
  cases hc

theorem holdsBox_insertBox_other {kr : KeyRing β σ} (hf : kr.FreshIds)
    {h : BoxHandle r} {sk : SecretKey σ r.toKeyRole} (hh : kr.HoldsBox h sk)
    (role : BoxRole) (other : SecretKey σ role.toKeyRole) :
    (kr.insertBox role other).2.2.HoldsBox h sk := by
  rcases hh with ⟨⟨entry, hbox, hsec⟩, hcache⟩
  have hne : kr.nextId ≠ h.id := by
    intro heq
    rw [← heq, hf.1 kr.nextId (Nat.le_refl _)] at hbox
    cases hbox
  refine ⟨⟨entry, ?_, hsec⟩, hcache⟩
  simp [insertBox, Std.TreeMap.getElem?_insert, hne, hbox]

theorem freshIds_insertBox {kr : KeyRing β σ} (hf : kr.FreshIds)
    (role : BoxRole) (sk : SecretKey σ role.toKeyRole) :
    (kr.insertBox role sk).2.2.FreshIds := by
  refine ⟨fun id hid => ?_, fun id peer hid => hf.2 id peer (Nat.le_of_succ_le hid)⟩
  dsimp only [insertBox] at hid ⊢
  have hne : kr.nextId ≠ id := by omega
  simp [Std.TreeMap.getElem?_insert, hne, hf.1 id (by omega)]

omit [Primitives β σ] in
private theorem boundedMap_get?_insert_of [Std.TransOrd (CacheKey β)] [Std.LawfulEqOrd (CacheKey β)]
    {m : BoundedMap maxSharedCache (CacheKey β) (SharedKey σ × Nat)}
    {k q : CacheKey β} {v w : SharedKey σ × Nat}
    (hq : (m.insert k v).1.get? q = some w) :
    (q = k ∧ w = v) ∨ m.get? q = some w := by
  unfold BoundedMap.insert at hq
  dsimp only at hq
  split at hq
  · simp only [BoundedMap.get?, Std.TreeMap.getElem?_insert] at hq
    split at hq
    · rename_i heq
      have hkq : k = q := Std.LawfulEqOrd.eq_of_compare heq
      exact .inl ⟨hkq.symm, Option.some.inj hq.symm⟩
    · exact .inr hq
  · exact .inr hq

omit [Primitives β σ] in
private theorem boundedMap_get?_erase_of [Std.TransOrd (CacheKey β)] [Std.LawfulEqOrd (CacheKey β)]
    {m : BoundedMap maxSharedCache (CacheKey β) (SharedKey σ × Nat)}
    {k q : CacheKey β} {w : SharedKey σ × Nat}
    (hq : (m.erase k).get? q = some w) :
    m.get? q = some w := by
  unfold BoundedMap.erase at hq
  dsimp only at hq
  split at hq
  · simp only [BoundedMap.get?, Std.TreeMap.getElem?_erase] at hq
    split at hq
    · cases hq
    · exact hq
  · exact hq

private theorem holdsBox_sharedFor [Std.TransOrd (CacheKey β)] [Std.LawfulEqOrd (CacheKey β)]
    {kr : KeyRing β σ} {h : BoxHandle r} {sk : SecretKey σ r.toKeyRole}
    (hh : kr.HoldsBox h sk) (peer : PublicKey β s) :
    (kr.sharedFor h peer).2.HoldsBox h sk := by
  rcases hh with ⟨hbox, hcache⟩
  unfold sharedFor
  dsimp only
  cases hc : kr.cache.get? ⟨h.id, peer.bytes⟩ with
  | some p =>
    rcases p with ⟨shared, oldSt⟩
    refine ⟨hbox, fun q sh st hq => ?_⟩
    rcases boundedMap_get?_insert_of hq with ⟨hkeq, hveq⟩ | hold
    · cases hkeq; cases hveq; exact hcache peer.bytes shared oldSt hc
    · exact hcache q sh st hold
  | none =>
    rcases hbox with ⟨entry, hbe, hsec⟩
    simp only [hbe]
    cases hs : Primitives.shared entry.secret peer.bytes with
    | none => exact ⟨⟨entry, hbe, hsec⟩, hcache⟩
    | some raw =>
      unfold remember
      dsimp only
      generalize hcache' :
        (if (kr.cache.isFull && !kr.cache.contains ⟨h.id, peer.bytes⟩) = true then
          match kr.lru.minEntry? with
          | some (oldSt, oldCk) => (kr.cache.erase oldCk, kr.lru.erase oldSt)
          | none => (kr.cache, kr.lru)
        else (kr.cache, kr.lru)).fst = cache'
      have hcacheSub : ∀ q sh st, cache'.get? ⟨h.id, q⟩ = some (sh, st) →
          kr.cache.get? ⟨h.id, q⟩ = some (sh, st) := by
        intro q sh st hq
        rw [← hcache'] at hq
        split at hq
        · split at hq
          · exact boundedMap_get?_erase_of hq
          · exact hq
        · exact hq
      cases hins : cache'.insert ⟨h.id, peer.bytes⟩ (⟨raw⟩, kr.stamp + 1) with
      | mk cache'' rej =>
        cases rej with
        | some _ => exact ⟨⟨entry, hbe, hsec⟩, hcache⟩
        | none =>
          refine ⟨⟨entry, hbe, hsec⟩, fun q sh st hq => ?_⟩
          have hins1 : (cache'.insert ⟨h.id, peer.bytes⟩ (⟨raw⟩, kr.stamp + 1)).1 = cache'' := by
            rw [hins]
          rw [← hins1] at hq
          rcases boundedMap_get?_insert_of hq with ⟨hkeq, hveq⟩ | hold
          · cases hkeq; cases hveq; simpa [hsec] using hs
          · exact hcache q sh st (hcacheSub q sh st hold)

theorem holdsBox_openRaw [Std.TransOrd (CacheKey β)] [Std.LawfulEqOrd (CacheKey β)]
    {kr : KeyRing β σ} {h : BoxHandle r} {sk : SecretKey σ r.toKeyRole}
    (hh : kr.HoldsBox h sk) (peer : PublicKey β s) (nonce : Nonce β) (cipher : β) :
    (kr.openRaw h peer nonce cipher).2.HoldsBox h sk := by
  unfold openRaw
  have h2 := holdsBox_sharedFor hh peer
  cases hsf : kr.sharedFor h peer with
  | mk sk? kr' =>
    rw [hsf] at h2
    cases sk? with
    | none => exact hh
    | some shared =>
      dsimp only
      cases shared.openRaw nonce cipher with
      | none => exact hh
      | some _ => exact h2

theorem holdsBox_sealFresh [Std.TransOrd (CacheKey β)] [Std.LawfulEqOrd (CacheKey β)]
    {kr : KeyRing β σ} {h : BoxHandle r} {sk : SecretKey σ r.toKeyRole}
    (hh : kr.HoldsBox h sk) (peer : PublicKey β s) (plain : β) (e : Entropy β σ) :
    (kr.sealFresh h peer plain e).2.1.HoldsBox h sk := by
  unfold sealFresh
  have h2 := holdsBox_sharedFor hh peer
  cases hsf : kr.sharedFor h peer with
  | mk sk? kr' =>
    rw [hsf] at h2
    cases sk? <;> exact h2

end Spec

end KeyRing

end Tox.Crypto
