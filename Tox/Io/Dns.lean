import Std.Async
import Std.Net
import Tox.Base.Bytes
import Tox.Net.Address

/-!
IP address conversion, endpoint parsing, and asynchronous DNS lookup.
-/

namespace Tox.Io

open Std.Async Std.Net
open Tox.Net (Ip SocketAddr)

private def bytesOfVector {n : Nat} (v : Vector UInt8 n) : Bytes n :=
  ⟨⟨v.toArray⟩, v.size_toArray⟩

private def bytes16OfSegments (s : Vector UInt16 8) : Bytes 16 :=
  let arr := Array.ofFn fun (i : Fin 16) =>
    let seg := s[i.val / 2]'(by omega)
    if i.val % 2 == 0 then (seg >>> 8).toUInt8 else seg.toUInt8
  ⟨⟨arr⟩, by simp [ByteArray.size, arr]⟩

private def segment {n : Nat} (b : Bytes n) (i : Nat) (h : 2 * i + 1 < n := by omega) : UInt16 :=
  (b.get (2 * i)).toUInt16 <<< 8 ||| (b.get (2 * i + 1)).toUInt16

/-- Convert a standard-library IP address. Mapped IPv4 addresses become IPv4. -/
def ofIPAddr : IPAddr → Ip
  | .v4 a => .v4 (bytesOfVector a.octets)
  | .v6 a => (Ip.v6 (bytes16OfSegments a.segments)).unmap

/-- Convert an IP address without mapping IPv4 into IPv6. -/
def toIPAddr : Ip → IPAddr
  | .v4 a => .v4 (.ofParts (a.get 0) (a.get 1) (a.get 2) (a.get 3))
  | .v6 a =>
    .v6 (.ofParts (segment a 0) (segment a 1) (segment a 2) (segment a 3)
      (segment a 4) (segment a 5) (segment a 6) (segment a 7))

/-- Convert an address from a socket. Mapped IPv4 addresses become IPv4. -/
def ofSocketAddress (addr : SocketAddress) : SocketAddr :=
  ⟨ofIPAddr addr.ipAddr, addr.port⟩

/-- Convert an address keeping IPv4 and IPv6 in separate socket families. -/
def toNativeSocketAddress (addr : SocketAddr) : SocketAddress :=
  match toIPAddr addr.ip with
  | .v4 a => .v4 ⟨a, addr.port⟩
  | .v6 a => .v6 ⟨a, addr.port⟩

/-- Convert an address for a dual-stack IPv6 socket. IPv4 addresses become
IPv6-mapped addresses. -/
def toSocketAddress (addr : SocketAddr) : SocketAddress :=
  match addr.ip with
  | .v4 a => .v6 ⟨.ofParts 0 0 0 0 0 0xffff (segment a 0) (segment a 1), addr.port⟩
  | .v6 _ => toNativeSocketAddress addr

/-- Format an IPv4 or IPv6 address as text. -/
def formatIp (ip : Ip) : String :=
  (toIPAddr ip).toString

/-- Parse an IPv4 or IPv6 literal. Mapped IPv4 addresses become IPv4. -/
def parseIp (s : String) : Option Ip :=
  -- Reject embedded NUL bytes because libuv parses a C string.
  if s.contains '\x00' then none
  else if let some a := IPv4Addr.ofString s then some (ofIPAddr (.v4 a))
  else if let some a := IPv6Addr.ofString s then some (ofIPAddr (.v6 a))
  else none

/-- Parse a decimal port number in `0..65535`. -/
def parsePort (s : String) : Option UInt16 := do
  let n ← s.toNat?
  guard (n ≤ 65535)
  return n.toUInt16

private def splitHost (s : String) : Option (String × List String) :=
  if s.contains '\x00' then none
  else
    match s.toList with
    | '[' :: rest =>
      let (hostChars, after) := rest.span (· != ']')
      match after with
      | ']' :: ':' :: tail =>
        let host := String.ofList hostChars
        if (IPv6Addr.ofString host).isSome then
          some (host, (String.ofList tail).splitOn ":")
        else
          none
      | _ => none
    | _ =>
      if s.contains '[' || s.contains ']' then none
      else
        match s.splitOn ":" with
        | host :: tail => if host.isEmpty then none else some (host, tail)
        | [] => none

/-- Parse `host:port` or `[ipv6]:port` with a non-zero port. -/
def parseHostPort (s : String) : Option (String × UInt16) := do
  let (host, [portStr]) ← splitHost s | none
  let port ← parsePort portStr
  guard (port != 0)
  return (host, port)

/-- Parse `host:port:key` or `[ipv6]:port:key` with a non-zero port and a
non-empty key. -/
def parseNodeInfo (s : String) : Option (String × UInt16 × String) := do
  let (host, [portStr, key]) ← splitHost s | none
  let port ← parsePort portStr
  guard (port != 0 && !key.isEmpty)
  return (host, port, key)

/-- Resolve a hostname or IP literal to unique socket addresses on `port`. IP
literals skip DNS. When `ipv6` is false, only IPv4 addresses are returned. -/
def resolveHost (host : String) (port : UInt16) (ipv6 : Bool := true) :
    Async (Array SocketAddr) := do
  if host.isEmpty || host.contains '\x00' then
    return #[]
  if let some ip := parseIp host then
    if ipv6 || ip.isV4 then return #[⟨ip, port⟩]
    else return #[]
  let family : Option AddressFamily := if ipv6 then none else some .ipv4
  let resolved ← DNS.getAddrInfo host (toString port) family
  let mut out : Array SocketAddr := #[]
  for raw in resolved do
    let ip := ofIPAddr raw
    if ipv6 || ip.isV4 then
      let addr : SocketAddr := ⟨ip, port⟩
      if !out.contains addr then
        out := out.push addr
  return out

end Tox.Io
