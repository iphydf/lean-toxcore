import Std.Async
import Std.Sync.Channel
import Tox.Base.Bytes
import Tox.Net.Address
import Tox.Io.Dns

/-!
Unauthenticated HTTP CONNECT and SOCKS5 proxy support for outgoing TCP streams.
Request encoders and reply parsers are pure and total.
-/

namespace Tox.Io

open Std.Async
open Tox.Net (SocketAddr)

/-- Supported TCP proxy protocols. -/
inductive ProxyKind where
  | http
  | socks5
  deriving DecidableEq, Repr, Inhabited

/-- Configuration for an outgoing TCP proxy. -/
structure Proxy where
  kind : ProxyKind
  host : String
  port : UInt16
  deriving DecidableEq, Repr, Inhabited

namespace Proxy

/-- Maximum HTTP CONNECT response header size in bytes, including the terminating
blank line. -/
def maxHttpHeader : Nat := 4096

/-- Maximum SOCKS5 CONNECT reply size in bytes (5-byte prefix, 255-byte domain,
and 2-byte port). -/
def maxSocks5Reply : Nat := 5 + 255 + 2

/-- SOCKS5 greeting offering only no-authentication. -/
def socks5Greeting : ByteArray :=
  ⟨#[5, 1, 0]⟩

/-- Result of parsing a proxy reply from buffered bytes. -/
inductive Reply where
  /-- More bytes are needed before the reply is complete. -/
  | more
  /-- The proxy accepted the request. `rest` holds any trailing bytes. -/
  | ok (rest : ByteArray)
  /-- The proxy refused the request or sent an invalid reply. -/
  | error (reason : String)
  deriving DecidableEq

instance : Repr Reply where
  reprPrec
    | .more, _ => ".more"
    | .ok rest, _ => s!".ok {toHex rest}"
    | .error reason, _ => s!".error {repr reason}"

/-- Validate a proxy configuration. Rejects an empty host, control or whitespace
characters (including NUL, CR, and LF), and port 0. -/
def validate (p : Proxy) : Except String Unit :=
  if p.host.isEmpty then .error "proxy host is empty"
  else if p.host.any (fun c => c.toNat ≤ 0x20 || c.toNat == 0x7f || c.isWhitespace) then
    .error "proxy host contains control or whitespace characters"
  else if p.port == 0 then .error "proxy port must be non-zero"
  else .ok ()

private def portBytes (port : UInt16) : Array UInt8 :=
  #[(port >>> 8).toUInt8, port.toUInt8]

/-- Encode a SOCKS5 CONNECT request for an IPv4 or IPv6 address. -/
def socks5Request (target : SocketAddr) : ByteArray :=
  let addr := match target.ip with
    | .v4 a => #[1] ++ a.data.data
    | .v6 a => #[4] ++ a.data.data
  ⟨#[5, 1, 0] ++ addr ++ portBytes target.port⟩

private def byteAt (buf : ByteArray) (i : Nat) : Option UInt8 :=
  buf[i]?

/-- Parse a 2-byte SOCKS5 method-selection reply. -/
def parseSocks5Greeting (buf : ByteArray) : Reply :=
  match byteAt buf 0, byteAt buf 1 with
  | some 5, some 0 => .ok (buf.extract 2 buf.size)
  | some 5, some _ => .error "SOCKS5 proxy wants authentication"
  | some _, some _ => .error "invalid SOCKS5 greeting reply"
  | _, _ => .more

/-- Return the number of SOCKS5 reply bytes after a 5-byte prefix, or `none` on
refusal or an unknown address type. -/
def socks5ReplyLength (header : ByteArray) : Option Nat :=
  if header.size != 5 then none
  else
    match byteAt header 0, byteAt header 1, byteAt header 2, byteAt header 3, byteAt header 4 with
    | some 5, some 0, some _, some 1, some _ => some (4 + 2 - 1)
    | some 5, some 0, some _, some 4, some _ => some (16 + 2 - 1)
    | some 5, some 0, some _, some 3, some n => some (n.toNat + 2)
    | _, _, _, _, _ => none

/-- Parse a SOCKS5 CONNECT reply from `buf`. -/
def parseSocks5Reply (buf : ByteArray) : Reply :=
  match byteAt buf 0, byteAt buf 1 with
  | some 5, some 0 =>
    if buf.size < 5 then .more
    else
      match socks5ReplyLength (buf.extract 0 5) with
      | none => .error "SOCKS5 proxy refused the connection"
      | some extra =>
        let total := 5 + extra
        if buf.size < total then .more
        else .ok (buf.extract total buf.size)
  | some _, some _ => .error "SOCKS5 proxy refused the connection"
  | _, _ => .more

/-- Encode an HTTP/1.1 CONNECT request for an IPv4 or IPv6 address. -/
def httpRequest (target : SocketAddr) : ByteArray :=
  let host := match target.ip with
    | .v4 _ => formatIp target.ip
    | .v6 _ => s!"[{formatIp target.ip}]"
  let authority := s!"{host}:{target.port}"
  s!"CONNECT {authority} HTTP/1.1\r\nHost: {authority}\r\n\r\n".toUTF8

/-- Check whether an HTTP response header starts with an HTTP/1.x 200 status
line. -/
def httpAccepted (header : ByteArray) : Bool :=
  let line := header.data.toList.takeWhile fun b => b != 13 && b != 10
  let chars := line.map fun b => Char.ofNat b.toNat
  let words := (String.ofList chars).splitOn " " |>.filter (!·.isEmpty)
  match words with
  | version :: "200" :: _ =>
    match version.toList with
    | ['H', 'T', 'T', 'P', '/', '1', '.', d] => d.isDigit
    | _ => false
  | _ => false

private def findHeaderEnd (buf : ByteArray) (limit : Nat) : Option Nat :=
  go 0 (min (buf.size - 3) (limit + 1))
where
  go (i stop : Nat) : Option Nat :=
    if _ : i < stop then
      if buf[i]? == some 13 && buf[i + 1]? == some 10
          && buf[i + 2]? == some 13 && buf[i + 3]? == some 10 then
        some i
      else
        go (i + 1) stop
    else
      none
  termination_by stop - i

/-- Parse an HTTP CONNECT response header from `buf`. -/
def parseHttpReply (buf : ByteArray) : Reply :=
  match findHeaderEnd buf (maxHttpHeader - 4) with
  | some pos =>
    if httpAccepted (buf.extract 0 pos) then
      .ok (buf.extract (pos + 4) buf.size)
    else
      .error "HTTP proxy refused the connection"
  | none =>
    if buf.size ≥ maxHttpHeader then
      .error "HTTP proxy reply too long"
    else
      .more

private def recvReply (socket : TCP.Socket.Client) (stop : Std.CloseableChannel Unit)
    (maxBytes : Nat) (initial : ByteArray) (parse : ByteArray → Reply) :
    Async ByteArray := do
  let mut buf := initial
  for _ in [0:maxBytes + 1] do
    match parse buf with
    | .ok rest => return rest
    | .error reason => throw (IO.userError reason)
    | .more =>
      let chunk? ← Selectable.one #[
        .case (socket.recvSelector maxHttpHeader.toUInt64) fun bytes => pure bytes,
        .case stop.recvSelector fun _ => pure none ]
      match chunk? with
      | some chunk =>
        if chunk.isEmpty then
          throw (IO.userError "proxy closed the connection")
        buf := buf ++ chunk
      | none =>
        throw (IO.userError "proxy closed the connection")
  throw (IO.userError "proxy reply too long")

/-- Run the proxy handshake on a connected socket. Returns any trailing bytes
received after the proxy reply. -/
def handshake (kind : ProxyKind) (socket : TCP.Socket.Client) (target : SocketAddr)
    (stop : Std.CloseableChannel Unit) : Async ByteArray := do
  match kind with
  | .socks5 =>
    socket.send socks5Greeting
    let rest ← recvReply socket stop 2 .empty parseSocks5Greeting
    if ← stop.isClosed then
      throw (IO.userError "connection stopped")
    socket.send (socks5Request target)
    recvReply socket stop maxSocks5Reply rest parseSocks5Reply
  | .http =>
    socket.send (httpRequest target)
    recvReply socket stop maxHttpHeader .empty parseHttpReply

end Proxy

end Tox.Io
