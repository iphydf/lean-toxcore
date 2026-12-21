import Std.Async
import Tox.Base.Bytes
import Tox.Net.Address
import Tox.Io.Dns
import Tox.Io.Runtime

/-!
UDP socket for a node. By default it opens a dual-stack IPv6 socket that also
handles IPv4 by converting IPv4 addresses to IPv6-mapped form
(`::ffff:a.b.c.d`). Passing `ipv6 := false` binds an IPv4-only socket instead.
-/

namespace Tox.Io

open Std.Async Std.Net
open Tox.Net (SocketAddr Ip)

/-- Maximum datagram size to read in bytes. All Tox packets are smaller. -/
def maxDatagram : UInt64 := 2048

private def bytes4 (a b c d : UInt8) : Bytes 4 :=
  ⟨⟨#[a, b, c, d]⟩, rfl⟩

private def limitedBroadcast : Bytes 4 :=
  bytes4 255 255 255 255

private def allNodesV6 : Bytes 16 :=
  ⟨⟨#[0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩, rfl⟩

structure Udp where
  private socket : UDP.Socket
  private ipv6 : Bool

namespace Udp

/-- Open a UDP socket on `port`. Port 0 picks a free port. When `ipv6` is true,
the socket binds `::` for dual-stack IPv6 and IPv4; otherwise it binds
`0.0.0.0`. -/
def «open» (port : UInt16) (ipv6 : Bool := true) : IO Udp := do
  let socket ← UDP.Socket.mk
  let bindAddr : SocketAddress :=
    if ipv6 then .v6 ⟨.ofParts 0 0 0 0 0 0 0 0, port⟩
    else .v4 ⟨.ofParts 0 0 0 0, port⟩
  socket.bind bindAddr
  socket.setBroadcast true
  return ⟨socket, ipv6⟩

def port (udp : Udp) : IO UInt16 :=
  return (← udp.socket.getSockName).port

/-- Send a datagram (best effort). Send errors and IPv6 targets on an IPv4-only
socket are ignored because UDP may drop packets. -/
def send (udp : Udp) (to : SocketAddr) (data : ByteArray) : Async Unit := do
  let target? : Option SocketAddress :=
    if udp.ipv6 then some (toSocketAddress to)
    else if to.ip.isV4 then some (toNativeSocketAddress to)
    else none
  let some target := target? | return
  try udp.socket.send data (some target) catch _ => pure ()

/-- Broadcast addresses for all local networks. This includes the limited IPv4
broadcast address (`255.255.255.255`), the IPv6 link-local all-nodes address
(`ff02::1`), and the broadcast address of each non-loopback IPv4 interface. Some systems don't
let us list the interfaces. Then we only use the first two. -/
def broadcastIps (interfaces : IO (Array InterfaceAddress) := interfaceAddresses) :
    IO (Array Ip) := do
  let mut ips : Array Ip := #[.v4 limitedBroadcast, .v6 allNodesV6]
  for interface in ← (try interfaces catch _ => pure #[]) do
    if interface.isLoopback then continue
    if let (.v4 address, .v4 mask) := (interface.address, interface.netMask) then
      let o := address.octets
      let m := mask.octets
      let ip : Ip := .v4 (bytes4 (o[0] ||| ~~~m[0]) (o[1] ||| ~~~m[1])
        (o[2] ||| ~~~m[2]) (o[3] ||| ~~~m[3]))
      if !ips.contains ip then ips := ips.push ip
  return ips

/-- Broadcast a datagram to `port` on all local networks. -/
def broadcast (udp : Udp) (port : UInt16) (data : ByteArray) : Async Unit := do
  for ip in ← broadcastIps do
    udp.send ⟨ip, port⟩ data

/-- Selector yielding the next received datagram and source address. -/
def recvSelector (udp : Udp) : Selector (ByteArray × Option SocketAddr) :=
  mapSelector (udp.socket.recvSelector maxDatagram) fun (data, source) =>
    (data, source.map ofSocketAddress)

end Udp

end Tox.Io
