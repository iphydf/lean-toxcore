import Tox.Base.Codec

/-! Network addresses, transports, and TCP stream identifiers. -/

namespace Tox.Net

inductive Ip where
  | v4 (addr : Bytes 4)
  | v6 (addr : Bytes 16)
  deriving DecidableEq, Hashable, Repr

instance : Ord Ip where
  compare
    | .v4 a, .v4 b => compare a b
    | .v4 _, .v6 _ => .lt
    | .v6 _, .v4 _ => .gt
    | .v6 a, .v6 b => compare a b

namespace Ip

private def v4IsLocal (a : Bytes 4) : Bool :=
  a.get 0 == 127

private def v4IsLan (a : Bytes 4) : Bool :=
  let b0 := a.get 0
  let b1 := a.get 1
  v4IsLocal a
    || b0 == 10
    || (b0 == 172 && b1 >= 16 && b1 <= 31)
    || (b0 == 192 && b1 == 168)
    || (b0 == 169 && b1 == 254)
    || (b0 == 100 && b1 &&& 0xc0 == 0x40)

/-- The IPv4 address inside an IPv4-mapped IPv6 address (`::ffff:a.b.c.d`). -/
def mapped? (a : Bytes 16) : Option (Bytes 4) :=
  if (List.range 10).all (fun i => a.data[i]? == some 0)
      && a.get 10 == 0xff && a.get 11 == 0xff then
    some (Bytes.slice a.data 12 4 (by rw [a.size_eq]; decide))
  else none

/-- Check whether an address is on this host or the local network: loopback,
RFC 1918 private, CGNAT (`100.64.0.0/10`), link-local (`169.254.0.0/16` and
`fe80::/10`), and IPv6 ULA (`fc00::/7`), including IPv4-mapped forms. Excludes
unspecified (`0.0.0.0/8`, `::`), broadcast, and multicast ranges. -/
def isLan : Ip → Bool
  | v4 a => v4IsLan a
  | v6 a =>
    match mapped? a with
    | some a4 => v4IsLan a4
    | none =>
      ((List.range 15).all (fun i => a.data[i]? == some 0) && a.get 15 == 1)
        || (a.get 0 == 0xfe && a.get 1 &&& 0xc0 == 0x80)
        || (a.get 0 &&& 0xfe == 0xfc)

/-- Check whether an address is link-local: `169.254.0.0/16` or `fe80::/10`. -/
def isLinkLocal : Ip → Bool
  | v4 a => a.get 0 == 169 && a.get 1 == 254
  | v6 a =>
    match mapped? a with
    | some a4 => a4.get 0 == 169 && a4.get 1 == 254
    | none => a.get 0 == 0xfe && a.get 1 &&& 0xc0 == 0x80

/-- Check if two addresses can belong to one host. With IPv6, a host usually has a whole `/64`. -/
def sameHost (a b : Ip) : Bool :=
  match a, b with
  | v6 x, v6 y =>
    let isMapped := (List.range 8).all fun i => x.data[i]? == some 0
    (List.range (if isMapped then 16 else 8)).all fun i => x.data[i]? == y.data[i]?
  | _, _ => a == b

def localhost : Ip := .v4 ⟨⟨#[127, 0, 0, 1]⟩, rfl⟩

/-- Check whether an address is a loopback address. -/
def isLoopback : Ip → Bool
  | v4 a => v4IsLocal a
  | v6 a =>
    match mapped? a with
    | some a4 => v4IsLocal a4
    | none => (List.range 15).all (fun i => a.data[i]? == some 0) && a.get 15 == 1

/-- Fold an IPv4-mapped IPv6 address (`::ffff:a.b.c.d`) to plain IPv4. -/
def unmap : Ip → Ip
  | v4 a => v4 a
  | v6 a => (mapped? a).elim (v6 a) v4

private def v4IsNonPublic (a : Bytes 4) : Bool :=
  v4IsLan a || a.get 0 == 0 || a.get 0 >= 224

/-- Check whether a peer-supplied relay address is non-public (H4): loopback,
private, link-local, CGNAT, unspecified, IPv6 ULA (`fc00::/7`), and multicast
or reserved IPv4 (`224.0.0.0/3`), including IPv4-mapped IPv6 forms. Keeps
benchmark and documentation ranges (`198.18.0.0/15`, `192.0.2.0/24`,
`198.51.100.0/24`) allowed for simulated networks. -/
def isNonPublic : Ip → Bool
  | v4 a => v4IsNonPublic a
  | v6 a =>
    match mapped? a with
    | some a4 => v4IsNonPublic a4
    | none =>
      isLan (v6 a)
        || (List.range 16).all (fun i => a.data[i]? == some 0)
        || a.get 0 == 0xff

def isV4 : Ip → Bool
  | v4 _ => true
  | v6 _ => false

end Ip

structure SocketAddr where
  ip : Ip
  port : UInt16
  deriving DecidableEq, Ord, Hashable, Repr

/-- Transport used by a route or packed node address. -/
inductive Transport where
  | udp
  | tcp
  deriving DecidableEq, Ord, Hashable, Repr

namespace SocketAddr

/-- Fold an IPv4-mapped IPv6 address inside `addr` to plain IPv4. -/
def unmap (addr : SocketAddr) : SocketAddr :=
  { addr with ip := addr.ip.unmap }

/-- True when `addr` has a non-zero port and a unicast IP allowed by `allowLan`
(public addresses always; local/private unicast only when `allowLan` is true).
Always rejects port 0, unspecified (`0.0.0.0/8`, `::`), broadcast, and multicast
addresses. -/
def isRoutable (allowLan : Bool) (addr : SocketAddr) : Bool :=
  let ip := addr.ip.unmap
  addr.port != 0 && (!ip.isNonPublic || (allowLan && ip.isLan))

/-- First byte of a packed address: transport in the top bit, then family
(2 for IPv4, 10 for IPv6). -/
def ipType (transport : Transport) (addr : SocketAddr) : UInt8 :=
  (match transport with | .udp => 0 | .tcp => 128)
    + (match addr.ip with | .v4 _ => 2 | .v6 _ => 10)

/-- Packed format for an address using `transport`. Fails if the wire tag names
the other transport. -/
def packed [WireBytes β] (transport : Transport) : Codec β .bounded SocketAddr :=
  .tagged .u8 (ipType transport) fun tag =>
    if tag = ipType transport ⟨.v4 default, 0⟩ then
      (Codec.bytes 4 ×ᶜ Codec.u16).map (fun (a, p) => ⟨.v4 a, p⟩) fun
        | ⟨.v4 a, p⟩ => (a, p)
        | ⟨.v6 _, p⟩ => (default, p)
    else if tag = ipType transport ⟨.v6 default, 0⟩ then
      (Codec.bytes 16 ×ᶜ Codec.u16).map (fun (a, p) => ⟨.v6 a, p⟩) fun
        | ⟨.v6 a, p⟩ => (a, p)
        | ⟨.v4 _, p⟩ => (default, p)
    else .fail

end SocketAddr

/-- Identifier for a TCP connection. The core numbers outgoing connections and
I/O numbers accepted ones. Numbers are never reused. -/
structure StreamId where
  accepted : Bool
  number : UInt64
  deriving DecidableEq, Ord, Hashable, Repr

end Tox.Net
