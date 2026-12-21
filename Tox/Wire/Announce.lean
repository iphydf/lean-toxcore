import Tox.Wire.Common

/-!
Public group announce wire formats shared by `OnionRouter`, `Rendezvous`, and
`Group`. Keeping them separate lets a bootstrap node omit the `Group` layer.
-/

namespace Tox.Wire

open Crypto Net

/-- Maximum number of relays in one group announce (peer-enforced). -/
def maxAnnouncedRelays : Nat := 1

/-- Maximum number of group announces in one `0x88` response (peer-enforced). -/
def maxSentAnnounces : Nat := 4

/-- Maximum encoded size of a `PublicAnnounce` (peer-enforced). -/
def maxPublicAnnounceSize : Nat := 136

/-- Contact info for reaching one group member. -/
structure GroupAnnounce (β : Type) [WireBytes β] where
  key : PublicKey β .member
  addr : Option SocketAddr := none
  relay : Option (AnyNode β) := none
  deriving DecidableEq, Repr

namespace GroupAnnounce

variable {β : Type} [WireBytes β]

/-- True when the announce carries an address or a relay. -/
def valid (a : GroupAnnounce β) : Bool :=
  a.addr.isSome || a.relay.isSome

private def optionalAddrCodec (present : Bool) : Codec β .bounded (Option SocketAddr) :=
  if present then
    (SocketAddr.packed .udp).case some id
  else
    Codec.unit none

private def optionalRelayCodec (present : Bool) : Codec β .bounded (Option (AnyNode β)) :=
  if present then
    (Wire.codec (β := β) (α := AnyNode β)).case some id
  else
    Codec.unit none

def codec : Codec β .bounded (GroupAnnounce β) :=
  let tail : Codec β .bounded (Option SocketAddr × Option (AnyNode β)) :=
    Codec.tagged (Codec.u8 ×ᶜ Codec.u8)
      (fun (a, r) => (if a.isSome then 1 else 0, if r.isSome then 1 else 0))
      fun (hasAddr, count) =>
        if count.toNat ≤ maxAnnouncedRelays then
          optionalAddrCodec (hasAddr != 0) ×ᶜ optionalRelayCodec (count == 1)
        else .fail
  (Wire.codec ×ᶜ tail).map
    (fun (k, a, r) => ⟨k, a, r⟩)
    (fun a => (a.key, a.addr, a.relay))

instance : Wire β (GroupAnnounce β) .bounded := ⟨codec⟩

/-- Sequence of up to `maxSentAnnounces` announces extending to the end. -/
def listCodec : Codec β .toEnd (BoundedArray maxSentAnnounces (GroupAnnounce β)) :=
  Codec.untilEndBounded maxSentAnnounces codec

end GroupAnnounce

/-- Public announce for a group, carried in `0x87` onion announce requests. -/
structure PublicAnnounce (β : Type) [WireBytes β] where
  chatId : SignPublicKey β .group
  announce : GroupAnnounce β
  deriving DecidableEq, Repr

instance [WireBytes β] : Wire β (PublicAnnounce β) .bounded :=
  ⟨(Wire.codec ×ᶜ GroupAnnounce.codec).map
    (fun (c, a) => ⟨c, a⟩) (fun p => (p.chatId, p.announce))⟩

end Tox.Wire
