import Tox.Base.Time
import Tox.Crypto.Key
import Tox.Crypto.KeyRing
import Tox.Crypto.Primitives
import Tox.Group.Interface
import Tox.Node.Node
import Tox.Save.Group
import Tox.Save.Save

/-!
Shared profile serialisation helpers bridging `Tox.Node` and `Tox.Save`.

Both `Tox.Engine` and `Tox.Client` call these functions with a `SecretCodec`,
keeping this module independent of libsodium.
-/

namespace Tox.Node.Save

open Crypto

/-- Serialise a node profile in c-toxcore savedata format. Returns empty bytes
when the identity secret or messaging section is missing. -/
def encodeNode {σ : Type} [Primitives ByteArray σ] (sc : Tox.Save.SecretCodec σ)
    (node : Node ByteArray σ) (unix : UnixTime) : ByteArray :=
  let s := node.save unix
  match node.exportIdentitySecret, s.messaging with
  | some sk, some messaging =>
    let group := Tox.Save.Group.exportSaved sc node.keys s.group s.unreadGroupSection
    Tox.Save.encode sc
      { identitySecret := sc.toBytes sk.secret
        overlay := s.overlay
        rendezvous := s.rendezvous
        messaging
        conference := s.conference
        group
        others := s.others }
  | _, _ => .empty

/-- Decode a c-toxcore savedata profile and import group signing keys into a
fresh key ring. -/
def decodeNode? {σ : Type} [Primitives ByteArray σ] (sc : Tox.Save.SecretCodec σ)
    (raw : ByteArray) :
    Option (SecretKey σ .identity × Node.Saved ByteArray × KeyRing ByteArray σ) := do
  let profile ← Tox.Save.decode? sc raw
  let (group, keys) := Tox.Save.Group.importSaved sc KeyRing.empty profile.group
  let saved : Node.Saved ByteArray :=
    { overlay := profile.overlay
      rendezvous := profile.rendezvous
      messaging := some profile.messaging
      conference := profile.conference
      group
      others := profile.others
      unreadGroupSection := profile.group.unreadSection }
  some (⟨sc.ofBytes profile.identitySecret⟩, saved, keys)

/-- Export and encode one saved group using signing keys from `keys`. Returns
`none` when a referenced signing handle is missing. -/
def encodeGroup? {σ : Type} [Primitives ByteArray σ] (sc : Tox.Save.SecretCodec σ)
    (keys : KeyRing ByteArray σ) (g : Tox.Group.SavedGroup ByteArray) : Option ByteArray :=
  (Tox.Save.Group.exportGroup sc keys g).map (Tox.Save.encodeGroup sc)

end Tox.Node.Save
