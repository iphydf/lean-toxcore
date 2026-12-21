import Std.Async
import Std.Net
import Std.Sync.Channel
import Test.Check
import Tox.Base.Bytes
import Tox.Base.Time
import Tox.Net.Address
import Tox.Io.Dns
import Tox.Io.Files
import Tox.Io.Proxy
import Tox.Io.Runtime
import Tox.Io.Tcp
import Tox.Io.Udp

/-! Unit tests for `Tox.Io` and `Tox.Net.Ip` address helpers. -/

open Std.Async Std.Net
open Tox Tox.Net Tox.Io Test

private def v4 (a b c d : UInt8) : Ip :=
  .v4 ⟨⟨#[a, b, c, d]⟩, rfl⟩

private def mappedV6 (a b c d : UInt8) : Ip :=
  .v6 ⟨⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, a, b, c, d]⟩, rfl⟩

private def v6Loopback : Ip :=
  .v6 ⟨⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩, rfl⟩

private def v6Zero : Ip :=
  .v6 (Bytes.zero 16)

private def v6Doc : Ip :=
  .v6 ⟨⟨#[0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩, rfl⟩

private def notMappedV6 : Ip :=
  .v6 ⟨⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xfe, 1, 2, 3, 4]⟩, rfl⟩

private def isError : Proxy.Reply → Bool
  | .error _ => true
  | _ => false

private def isExceptError : Except String Unit → Bool
  | .error _ => true
  | .ok _ => false

private def nonPublicStr (s : String) : Option Bool :=
  (parseIp s).map Ip.isNonPublic

private def ipChecks : List Check :=
  let relay4 : SocketAddr := ⟨v4 1 2 3 4, 33445⟩
  let dual := toSocketAddress relay4
  let native4 := toNativeSocketAddress relay4
  [ equal "parseIp ipv4 loopback" (parseIp "127.0.0.1") (some (v4 127 0 0 1))
  , equal "parseIp ipv4 zero" (parseIp "0.0.0.0") (some (v4 0 0 0 0))
  , equal "parseIp ipv4 broadcast" (parseIp "255.255.255.255") (some (v4 255 255 255 255))
  , equal "parseIp ipv6 loopback" (parseIp "::1") (some v6Loopback)
  , equal "parseIp ipv6 zero" (parseIp "::") (some v6Zero)
  , equal "parseIp ipv6 compressed" (parseIp "2001:db8::1") (some v6Doc)
  , equal "parseIp ipv6 full" (parseIp "2001:0db8:0000:0000:0000:0000:0000:0001") (some v6Doc)
  , equal "parseIp mapped dotted" (parseIp "::ffff:127.0.0.1") (some (v4 127 0 0 1))
  , equal "parseIp mapped hex" (parseIp "::ffff:0102:0304") (some (v4 1 2 3 4))
  , equal "parseIp empty" (parseIp "") none
  , equal "parseIp octet overflow" (parseIp "256.0.0.1") none
  , equal "parseIp short ipv4" (parseIp "1.2.3") none
  , equal "parseIp long ipv4" (parseIp "1.2.3.4.5") none
  , equal "parseIp bracketed rejected" (parseIp "[::1]") none
  , equal "parseIp triple colon" (parseIp ":::") none
  , equal "parseIp hostname" (parseIp "example.com") none
  , equal "parseIp with port" (parseIp "127.0.0.1:80") none
  , equal "parseIp embedded NUL" (parseIp "127.0.0.1\x00x") none
  , equal "formatIp ipv4" (formatIp (v4 1 2 3 4)) "1.2.3.4"
  , equal "formatIp ipv6 loopback" (formatIp v6Loopback) "::1"
  , equal "formatIp ipv6 doc" (formatIp v6Doc) "2001:db8::1"
  , equal "ofIPAddr toIPAddr v4" (ofIPAddr (toIPAddr (v4 10 20 30 40))) (v4 10 20 30 40)
  , equal "ofIPAddr toIPAddr v6" (ofIPAddr (toIPAddr v6Doc)) v6Doc
  , equal "ofIPAddr unmaps mapped v6" (ofIPAddr (toIPAddr (mappedV6 1 2 3 4))) (v4 1 2 3 4)
  , holds "toSocketAddress maps v4 to v6" (dual.family == .ipv6)
  , equal "ofSocketAddress unmaps dual" (ofSocketAddress dual) relay4
  , holds "toNativeSocketAddress keeps v4" (native4.family == .ipv4)
  , equal "ofSocketAddress native v4" (ofSocketAddress native4) relay4 ]

private def endpointChecks : List Check :=
  [ equal "parsePort 0" (parsePort "0") (some 0)
  , equal "parsePort 1" (parsePort "1") (some 1)
  , equal "parsePort 33445" (parsePort "33445") (some 33445)
  , equal "parsePort 65535" (parsePort "65535") (some 65535)
  , equal "parsePort 65536" (parsePort "65536") none
  , equal "parsePort empty" (parsePort "") none
  , equal "parsePort alpha" (parsePort "abc") none
  , equal "parseHostPort ipv4" (parseHostPort "127.0.0.1:8080") (some ("127.0.0.1", 8080))
  , equal "parseHostPort host" (parseHostPort "proxy.example:1080") (some ("proxy.example", 1080))
  , equal "parseHostPort ipv6" (parseHostPort "[::1]:9050") (some ("::1", 9050))
  , equal "parseHostPort ipv6 doc" (parseHostPort "[2001:db8::1]:443") (some ("2001:db8::1", 443))
  , equal "parseHostPort missing port" (parseHostPort "[::1]") none
  , equal "parseHostPort empty brackets" (parseHostPort "[]:80") none
  , equal "parseHostPort bracketed host" (parseHostPort "[example.com]:80") none
  , equal "parseHostPort port 0" (parseHostPort "host:0") none
  , equal "parseHostPort port overflow" (parseHostPort "host:65536") none
  , equal "parseHostPort bare ipv6" (parseHostPort "::1:80") none
  , equal "parseHostPort empty host" (parseHostPort ":80") none
  , equal "parseHostPort extra colon" (parseHostPort "host:80:extra") none
  , equal "parseNodeInfo ipv4"
      (parseNodeInfo "1.2.3.4:33445:deadbeef") (some ("1.2.3.4", 33445, "deadbeef"))
  , equal "parseNodeInfo host"
      (parseNodeInfo "node.example:33445:key") (some ("node.example", 33445, "key"))
  , equal "parseNodeInfo ipv6"
      (parseNodeInfo "[::1]:33445:key") (some ("::1", 33445, "key"))
  , equal "parseNodeInfo ipv6 max port"
      (parseNodeInfo "[2001:db8::1]:65535:abcd") (some ("2001:db8::1", 65535, "abcd"))
  , equal "parseNodeInfo mapped ipv6"
      (parseNodeInfo "[::ffff:1.2.3.4]:33445:abcd") (some ("::ffff:1.2.3.4", 33445, "abcd"))
  , equal "parseNodeInfo empty" (parseNodeInfo "") none
  , equal "parseNodeInfo missing key" (parseNodeInfo "host:33445") none
  , equal "parseNodeInfo empty key" (parseNodeInfo "host:33445:") none
  , equal "parseNodeInfo empty host" (parseNodeInfo ":33445:key") none
  , equal "parseNodeInfo port 0" (parseNodeInfo "host:0:key") none
  , equal "parseNodeInfo port overflow" (parseNodeInfo "host:65536:key") none
  , equal "parseNodeInfo bad port" (parseNodeInfo "host:abc:key") none
  , equal "parseNodeInfo extra field" (parseNodeInfo "host:33445:a:b") none
  , equal "parseNodeInfo unclosed bracket" (parseNodeInfo "[::1:33445:key") none
  , equal "parseNodeInfo missing colon after bracket" (parseNodeInfo "[::1]33445:key") none
  , equal "parseNodeInfo empty brackets" (parseNodeInfo "[]:33445:key") none
  , equal "parseNodeInfo nested brackets" (parseNodeInfo "[[::1]]:33445:key") none
  , equal "parseNodeInfo bracketed non-ip" (parseNodeInfo "[notip]:33445:key") none
  , equal "parseNodeInfo bare ipv6 loopback" (parseNodeInfo "::1:33445:key") none
  , equal "parseNodeInfo bare ipv6 doc" (parseNodeInfo "2001:db8::1:33445:key") none
  , equal "parseNodeInfo embedded NUL" (parseNodeInfo "host\x00:33445:key") none ]

private def addressClassChecks : List Check :=
  let nonPublic :=
    [ "0.0.0.0", "10.0.0.1", "100.64.0.1", "100.127.255.254", "127.0.0.1"
    , "169.254.0.1", "169.254.1.1", "169.254.255.1", "172.16.0.1", "172.31.255.254"
    , "192.168.1.1", "224.0.0.1", "240.0.0.1", "255.255.255.255"
    , "::", "::1", "fc00::1", "fd12::1", "fe80::1", "ff02::1" ]
  let publicAddrs :=
    [ "1.2.3.4", "8.8.8.8", "100.63.255.255", "100.128.0.1", "172.15.255.255"
    , "172.32.0.1", "192.0.2.1", "198.18.0.1", "198.51.100.1"
    , "2001:db8::1", "2606:4700::1", "fe00::1", "fbff::1" ]
  [ equal "Ip.unmap v4" (v4 1 2 3 4).unmap (v4 1 2 3 4)
  , equal "Ip.unmap mapped" (mappedV6 1 2 3 4).unmap (v4 1 2 3 4)
  , equal "Ip.unmap loopback v6" v6Loopback.unmap v6Loopback
  , equal "Ip.unmap non-mapped prefix" notMappedV6.unmap notMappedV6
  , equal "SocketAddr.unmap" (SocketAddr.mk (mappedV6 9 8 7 6) 443).unmap ⟨v4 9 8 7 6, 443⟩
  , equal "isNonPublic raw mapped loopback" (mappedV6 127 0 0 1).isNonPublic true
  , equal "isNonPublic raw mapped private" (mappedV6 10 0 0 1).isNonPublic true
  , equal "isNonPublic raw mapped zero" (mappedV6 0 0 0 0).isNonPublic true
  , equal "isNonPublic raw mapped multicast" (mappedV6 224 0 0 1).isNonPublic true
  , equal "isNonPublic raw mapped public" (mappedV6 1 2 3 4).isNonPublic false
  , equal "isLan loopback/private/link-local/ULA"
      ( (v4 127 0 0 1).isLan, (v4 10 0 0 1).isLan
      , (v4 169 254 169 254).isLan, (v4 100 64 0 1).isLan
      , (mappedV6 192 168 1 1).isLan, v6Loopback.isLan
      , (parseIp "fc00::1").map Ip.isLan, (parseIp "fe80::1").map Ip.isLan )
      (true, true, true, true, true, true, some true, some true)
  , equal "isLan rejects zero/broadcast/multicast/public"
      ( (v4 0 0 0 0).isLan, (v4 255 255 255 255).isLan
      , (v4 224 0 0 1).isLan, v6Zero.isLan
      , (parseIp "ff02::1").map Ip.isLan, (v4 1 2 3 4).isLan )
      (false, false, false, false, some false, false)
  , equal "isRoutable checks port 0, public vs LAN, and rejects multicast/zero"
      ( (SocketAddr.mk (v4 1 2 3 4) 33445).isRoutable false
      , (SocketAddr.mk (v4 1 2 3 4) 0).isRoutable true
      , (SocketAddr.mk (v4 127 0 0 1) 33445).isRoutable false
      , (SocketAddr.mk (v4 127 0 0 1) 33445).isRoutable true
      , (SocketAddr.mk (v4 169 254 169 254) 80).isRoutable false
      , (SocketAddr.mk (v4 169 254 169 254) 80).isRoutable true
      , (SocketAddr.mk (v4 0 0 0 0) 33445).isRoutable true
      , (SocketAddr.mk (v4 255 255 255 255) 33445).isRoutable true
      , (SocketAddr.mk v6Zero 33445).isRoutable true )
      (true, false, false, true, false, true, false, false, false) ]
  ++ nonPublic.map (fun s => equal s!"isNonPublic {s}" (nonPublicStr s) (some true))
  ++ publicAddrs.map (fun s => equal s!"isPublic {s}" (nonPublicStr s) (some false))

private def proxyChecks : List Check :=
  let relay4 : SocketAddr := ⟨v4 1 2 3 4, 33445⟩
  let relay6 : SocketAddr := ⟨v6Loopback, 33445⟩
  let relay6Doc : SocketAddr := ⟨v6Doc, 443⟩
  let s5Reply4 : ByteArray := ⟨#[5, 0, 0, 1, 127, 0, 0, 1, 0x1f, 0x90]⟩
  let s5Reply6 : ByteArray := ⟨#[5, 0, 0, 4] ++ Array.replicate 16 0 ++ #[0x01, 0xbb]⟩
  let s5ReplyDom : ByteArray := ⟨#[5, 0, 0, 3, 3, 0x61, 0x62, 0x63, 0x00, 0x50]⟩
  let s5ReplyEmptyDom : ByteArray := ⟨#[5, 0, 0, 3, 0, 0x00, 0x50]⟩
  let s5ReplyMaxDom : ByteArray := ⟨#[5, 0, 0, 3, 255] ++ Array.replicate 255 0x78 ++ #[0, 80]⟩
  let httpOk := "HTTP/1.1 200 OK\r\n\r\n".toUTF8
  let httpPrefix := "HTTP/1.1 200 OK\r\nX: ".toUTF8
  let padExact := Proxy.maxHttpHeader - httpPrefix.size - 4
  let httpExact := httpPrefix ++ ⟨Array.replicate padExact 0x41⟩ ++ "\r\n\r\n".toUTF8
  let httpTooLong := httpPrefix ++ ⟨Array.replicate (padExact + 1) 0x41⟩ ++ "\r\n\r\n".toUTF8
  let httpNoEnd : ByteArray := ⟨Array.replicate Proxy.maxHttpHeader 0x41⟩
  let bigTrail : ByteArray := ⟨Array.replicate 5000 0x42⟩
  let latin1Header := "HTTP/1.1 200 ".toUTF8 ++ ⟨#[0xe9]⟩ ++ "\r\n".toUTF8
  let partialHttp := (List.range httpOk.size).all fun n =>
    Proxy.parseHttpReply (httpOk.extract 0 n) == .more
  [ holds "validate http ok" (Proxy.mk .http "127.0.0.1" 8080).validate.isOk
  , holds "validate socks5 ok" (Proxy.mk .socks5 "::1" 1080).validate.isOk
  , holds "validate empty host" (isExceptError (Proxy.mk .http "" 8080).validate)
  , holds "validate NUL host" (isExceptError (Proxy.mk .http "a\x00b" 8080).validate)
  , holds "validate CR host" (isExceptError (Proxy.mk .http "a\rb" 8080).validate)
  , holds "validate LF host" (isExceptError (Proxy.mk .http "a\nb" 8080).validate)
  , holds "validate space host" (isExceptError (Proxy.mk .http "a b" 8080).validate)
  , holds "validate port 0" (isExceptError (Proxy.mk .socks5 "127.0.0.1" 0).validate)
  , equal "socks5Greeting" Proxy.socks5Greeting ⟨#[5, 1, 0]⟩
  , equal "socks5Request ipv4" (Proxy.socks5Request relay4)
      ⟨#[5, 1, 0, 1, 1, 2, 3, 4, 0x82, 0xa5]⟩
  , equal "socks5Request ipv6" (Proxy.socks5Request relay6)
      ⟨#[5, 1, 0, 4] ++ Array.replicate 15 0 ++ #[1, 0x82, 0xa5]⟩
  , equal "socks5Request ipv6 doc" (Proxy.socks5Request relay6Doc)
      ⟨#[5, 1, 0, 4, 0x20, 0x01, 0x0d, 0xb8] ++ Array.replicate 11 0 ++ #[1, 0x01, 0xbb]⟩
  , equal "httpRequest ipv4" (Proxy.httpRequest relay4)
      "CONNECT 1.2.3.4:33445 HTTP/1.1\r\nHost: 1.2.3.4:33445\r\n\r\n".toUTF8
  , equal "httpRequest ipv6" (Proxy.httpRequest relay6)
      "CONNECT [::1]:33445 HTTP/1.1\r\nHost: [::1]:33445\r\n\r\n".toUTF8
  , equal "httpRequest ipv6 doc" (Proxy.httpRequest relay6Doc)
      "CONNECT [2001:db8::1]:443 HTTP/1.1\r\nHost: [2001:db8::1]:443\r\n\r\n".toUTF8
  , equal "socks5 greeting empty" (Proxy.parseSocks5Greeting .empty) .more
  , equal "socks5 greeting 1 byte" (Proxy.parseSocks5Greeting ⟨#[5]⟩) .more
  , equal "socks5 greeting ok" (Proxy.parseSocks5Greeting ⟨#[5, 0]⟩) (.ok .empty)
  , equal "socks5 greeting trailing" (Proxy.parseSocks5Greeting ⟨#[5, 0, 0x99]⟩) (.ok ⟨#[0x99]⟩)
  , holds "socks5 greeting no method" (isError (Proxy.parseSocks5Greeting ⟨#[5, 0xff]⟩))
  , holds "socks5 greeting userpass" (isError (Proxy.parseSocks5Greeting ⟨#[5, 2]⟩))
  , holds "socks5 greeting bad version" (isError (Proxy.parseSocks5Greeting ⟨#[4, 0]⟩))
  , equal "socks5ReplyLength ipv4" (Proxy.socks5ReplyLength ⟨#[5, 0, 0, 1, 0]⟩) (some 5)
  , equal "socks5ReplyLength ipv6" (Proxy.socks5ReplyLength ⟨#[5, 0, 0, 4, 0]⟩) (some 17)
  , equal "socks5ReplyLength dom 0" (Proxy.socks5ReplyLength ⟨#[5, 0, 0, 3, 0]⟩) (some 2)
  , equal "socks5ReplyLength dom 255" (Proxy.socks5ReplyLength ⟨#[5, 0, 0, 3, 255]⟩) (some 257)
  , equal "socks5ReplyLength refused" (Proxy.socks5ReplyLength ⟨#[5, 1, 0, 1, 0]⟩) none
  , equal "socks5ReplyLength bad atyp" (Proxy.socks5ReplyLength ⟨#[5, 0, 0, 9, 0]⟩) none
  , equal "socks5ReplyLength short" (Proxy.socks5ReplyLength ⟨#[5, 0, 0, 1]⟩) none
  , equal "socks5ReplyLength long" (Proxy.socks5ReplyLength ⟨#[5, 0, 0, 1, 0, 0]⟩) none
  , equal "socks5 reply empty" (Proxy.parseSocks5Reply .empty) .more
  , equal "socks5 reply 1 byte" (Proxy.parseSocks5Reply ⟨#[5]⟩) .more
  , equal "socks5 reply 4 bytes" (Proxy.parseSocks5Reply (s5Reply4.extract 0 4)) .more
  , equal "socks5 reply 5 bytes" (Proxy.parseSocks5Reply (s5Reply4.extract 0 5)) .more
  , equal "socks5 reply 9 bytes" (Proxy.parseSocks5Reply (s5Reply4.extract 0 9)) .more
  , equal "socks5 reply ipv4 ok" (Proxy.parseSocks5Reply s5Reply4) (.ok .empty)
  , equal "socks5 reply ipv4 trailing"
      (Proxy.parseSocks5Reply (s5Reply4 ++ "hi".toUTF8)) (.ok "hi".toUTF8)
  , equal "socks5 reply ipv6 partial" (Proxy.parseSocks5Reply (s5Reply6.extract 0 21)) .more
  , equal "socks5 reply ipv6 ok" (Proxy.parseSocks5Reply s5Reply6) (.ok .empty)
  , equal "socks5 reply ipv6 trailing"
      (Proxy.parseSocks5Reply (s5Reply6 ++ ⟨#[0xaa]⟩)) (.ok ⟨#[0xaa]⟩)
  , equal "socks5 reply dom partial" (Proxy.parseSocks5Reply (s5ReplyDom.extract 0 9)) .more
  , equal "socks5 reply dom ok" (Proxy.parseSocks5Reply s5ReplyDom) (.ok .empty)
  , equal "socks5 reply dom trailing"
      (Proxy.parseSocks5Reply (s5ReplyDom ++ "ok".toUTF8)) (.ok "ok".toUTF8)
  , equal "socks5 reply empty dom" (Proxy.parseSocks5Reply s5ReplyEmptyDom) (.ok .empty)
  , equal "socks5 reply max dom" (Proxy.parseSocks5Reply s5ReplyMaxDom) (.ok .empty)
  , holds "socks5 reply early refusal" (isError (Proxy.parseSocks5Reply ⟨#[5, 1]⟩))
  , holds "socks5 reply refused" (isError (Proxy.parseSocks5Reply ⟨#[5, 5, 0, 1, 0]⟩))
  , holds "socks5 reply bad version" (isError (Proxy.parseSocks5Reply ⟨#[4, 0, 0, 1, 0]⟩))
  , holds "socks5 reply bad atyp" (isError (Proxy.parseSocks5Reply ⟨#[5, 0, 0, 9, 0]⟩))
  , equal "httpAccepted 1.1"
      (Proxy.httpAccepted "HTTP/1.1 200 Connection established\r\n\r\n".toUTF8) true
  , equal "httpAccepted 1.0" (Proxy.httpAccepted "HTTP/1.0 200 OK".toUTF8) true
  , equal "httpAccepted no reason" (Proxy.httpAccepted "HTTP/1.1 200".toUTF8) true
  , equal "httpAccepted latin1 reason" (Proxy.httpAccepted latin1Header) true
  , equal "httpAccepted 403" (Proxy.httpAccepted "HTTP/1.1 403 Forbidden\r\n\r\n".toUTF8) false
  , equal "httpAccepted 407" (Proxy.httpAccepted "HTTP/1.1 407 Auth".toUTF8) false
  , equal "httpAccepted 2000" (Proxy.httpAccepted "HTTP/1.1 2000 OK".toUTF8) false
  , equal "httpAccepted 2.0" (Proxy.httpAccepted "HTTP/2.0 200 OK".toUTF8) false
  , equal "httpAccepted missing minor" (Proxy.httpAccepted "HTTP/1. 200 OK".toUTF8) false
  , equal "httpAccepted bare LF" (Proxy.httpAccepted "HTTP/1.1\n200 OK".toUTF8) false
  , equal "httpAccepted empty" (Proxy.httpAccepted .empty) false
  , holds "http reply all prefixes partial" partialHttp
  , equal "http reply ok" (Proxy.parseHttpReply httpOk) (.ok .empty)
  , equal "http reply headers and trailing"
      (Proxy.parseHttpReply "HTTP/1.1 200 OK\r\nProxy-Agent: x\r\n\r\nhello".toUTF8)
      (.ok "hello".toUTF8)
  , holds "http reply 403" (isError (Proxy.parseHttpReply "HTTP/1.1 403 No\r\n\r\n".toUTF8))
  , holds "http reply 502" (isError (Proxy.parseHttpReply "HTTP/1.1 502 Bad\r\n\r\n".toUTF8))
  , equal "http reply exact max size" httpExact.size Proxy.maxHttpHeader
  , equal "http reply exact max ok" (Proxy.parseHttpReply httpExact) (.ok .empty)
  , equal "http reply max minus 1 partial"
      (Proxy.parseHttpReply (httpExact.extract 0 (Proxy.maxHttpHeader - 1))) .more
  , holds "http reply max without end" (isError (Proxy.parseHttpReply httpNoEnd))
  , holds "http reply oversized" (isError (Proxy.parseHttpReply httpTooLong))
  , equal "http reply large trailing"
      (Proxy.parseHttpReply (httpOk ++ bigTrail)) (.ok bigTrail) ]

private def runtimeChecks : List Check :=
  let t0 := Time.ofMillis 10
  let s0 : StepTiming := {}
  let s3 := ((s0.record 100).record 50).record 250
  [ equal "waitMs none default" (waitMs t0 none) 60_000
  , equal "waitMs none custom" (waitMs t0 none 5000) 5000
  , equal "waitMs past" (waitMs t0 (some (Time.ofMillis 5))) 1
  , equal "waitMs equal" (waitMs t0 (some t0)) 1
  , equal "waitMs +1us" (waitMs t0 (some (Time.ofMicros 10_001))) 1
  , equal "waitMs +1000us" (waitMs t0 (some (Time.ofMicros 11_000))) 1
  , equal "waitMs +1001us" (waitMs t0 (some (Time.ofMicros 11_001))) 2
  , equal "waitMs +5s no 1s clamp" (waitMs t0 (some (t0 + Duration.seconds 5))) 5000
  , equal "waitMs +120s clamped" (waitMs t0 (some (t0 + Duration.seconds 120))) 60_000
  , equal "waitMs custom cap" (waitMs t0 (some (t0 + Duration.seconds 5)) 250) 250
  , equal "waitMs zero cap floors to 1" (waitMs t0 (some (t0 + Duration.seconds 1)) 0) 1
  , equal "StepTiming initial" s0 ⟨0, 0, 0⟩
  , equal "StepTiming record" s3 ⟨3, 400, 250⟩ ]

private def nextEvent (tcp : Tcp) (timeoutMs : Nat := 2000) : Async (Option StreamEvent) := do
  Selectable.one #[
    .case tcp.events.recvSelector fun ev => pure (some ev),
    .case (← Selector.sleep (.ofNat timeoutMs)) fun _ => pure none ]

private def recvExact (socket : TCP.Socket.Client) (n : Nat) : Async ByteArray := do
  let mut buf := ByteArray.empty
  for _ in [0:n] do
    if buf.size ≥ n then return buf
    let some chunk ← socket.recv? (n - buf.size).toUInt64 | return buf
    if chunk.isEmpty then return buf
    buf := buf ++ chunk
  return buf

private def withFakeProxy (handle : TCP.Socket.Client → Async Unit)
    (body : UInt16 → Async α) : Async α := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  server.listen 4
  let port := (← server.getSockName).port
  let stop : Std.CloseableChannel Unit ← Std.CloseableChannel.new
  background do
    let client? ←
      try
        Selectable.one #[
          .case server.acceptSelector fun c => pure (some c),
          .case stop.recvSelector fun _ => pure none ]
      catch _ => pure none
    if let some client := client? then
      try handle client catch _ => pure ()
  try body port
  finally try stop.close catch _ => pure ()

/-- Get the seconds since the system started, including the time asleep. Only Linux has this file. -/
private def uptime? : IO (Option Nat) := do
  let text ← try IO.FS.readFile "/proc/uptime" catch _ => return none
  return (text.splitOn ".").head?.bind (·.toNat?)

private def asyncChecks : IO (List Check) := do
  let uptime ← uptime?
  let before ← readNow
  let clock ← readClock
  let badEmpty ← try discard <| Tcp.new (some ⟨.http, "", 8080⟩); pure false catch _ => pure true
  let badPort ← try discard <| Tcp.new (some ⟨.socks5, "127.0.0.1", 0⟩); pure false catch _ => pure true
  let run : Async (List Check) := do
    let r4 ← resolveHost "127.0.0.1" 33445
    let r4Only ← resolveHost "127.0.0.1" 33445 false
    let r6 ← resolveHost "::1" 33445 true
    let r6Off ← resolveHost "::1" 33445 false
    let rMapped ← resolveHost "::ffff:127.0.0.1" 33445 false
    let rEmpty ← resolveHost "" 33445

    -- Direct loopback listen, connect, echo, and prompt shutdown.
    let server ← Tcp.new
    let client ← Tcp.new
    let port? ← server.listenPort 0 (ipv6 := false)
    let mut loopbackOk := false
    if let some port := port? then
      let outId : StreamId := ⟨false, 1⟩
      client.connect outId ⟨v4 127 0 0 1, port⟩
      client.write outId "ping".toUTF8
      if let some (.accepted inId) ← nextEvent server then
        if let some (.data gotId bytes) ← nextEvent server then
          loopbackOk := gotId == inId && bytes == "ping".toUTF8
    let closeStart ← readNow
    client.flushAndClose 2000
    server.flushAndClose 2000
    let closeMs := ((← readNow).since closeStart).toMillis

    -- HTTP proxy preserves trailing bytes after the response header.
    let target : SocketAddr := ⟨v4 1 2 3 4, 33445⟩
    let wantHttp := Proxy.httpRequest target
    let httpTrail ← withFakeProxy (fun sock => do
      let req ← recvExact sock wantHttp.size
      if req == wantHttp then
        sock.send "HTTP/1.1 200 OK\r\n\r\nhello".toUTF8
      else
        sock.send "HTTP/1.1 400 Bad\r\n\r\n".toUTF8) fun port => do
      let tcp ← Tcp.new (some ⟨.http, "127.0.0.1", port⟩) (ipv6 := false)
      tcp.connect ⟨false, 2⟩ target
      let ev ← nextEvent tcp
      tcp.flushAndClose 1000
      return match ev with
        | some (.data _ bytes) => some bytes
        | _ => none

    -- SOCKS5 proxy preserves trailing bytes and reports refusal as `.closed`.
    let wantS5 := Proxy.socks5Request target
    let s5Trail ← withFakeProxy (fun sock => do
      let greet ← recvExact sock 3
      if greet == Proxy.socks5Greeting then
        sock.send ⟨#[5, 0]⟩
        let req ← recvExact sock wantS5.size
        if req == wantS5 then
          sock.send (⟨#[5, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩ ++ "world".toUTF8)) fun port => do
      let tcp ← Tcp.new (some ⟨.socks5, "127.0.0.1", port⟩) (ipv6 := false)
      tcp.connect ⟨false, 3⟩ target
      let ev ← nextEvent tcp
      tcp.flushAndClose 1000
      return match ev with
        | some (.data _ bytes) => some bytes
        | _ => none

    let s5Refused ← withFakeProxy (fun sock => do
      discard <| recvExact sock 3
      sock.send ⟨#[5, 0xff]⟩) fun port => do
      let tcp ← Tcp.new (some ⟨.socks5, "127.0.0.1", port⟩) (ipv6 := false)
      tcp.connect ⟨false, 4⟩ target
      let ev ← nextEvent tcp
      tcp.flushAndClose 1000
      return match ev with
        | some (.closed id) => id == (⟨false, 4⟩ : StreamId)
        | _ => false

    -- H3 raceStop: closing while proxy handshake is stalled emits promptly and shuts down late socket.
    let lateEof ← IO.Promise.new
    let raceOk ← withFakeProxy (fun sock => do
      discard <| recvExact sock wantHttp.size
      sleep (.ofNat 60)
      try sock.send "HTTP/1.1 200 OK\r\n\r\n".toUTF8 catch _ => pure ()
      let eof ←
        try
          Selectable.one #[
            .case (sock.recvSelector 16) fun r => pure r.isNone,
            .case (← Selector.sleep (.ofNat 1000)) fun _ => pure false ]
        catch _ => pure true
      lateEof.resolve eof) fun port => do
      let tcp ← Tcp.new (some ⟨.http, "127.0.0.1", port⟩) (ipv6 := false)
      tcp.connect ⟨false, 5⟩ target
      sleep (.ofNat 15)
      let tClose ← readNow
      tcp.close ⟨false, 5⟩
      tcp.flushAndClose 1000
      let elapsed := ((← readNow).since tClose).toMillis
      let gotEof ← await lateEof.result?
      return elapsed < 500 && gotEof == some true

    -- Bounded channel capacity and shutdown while a listener is blocked on a full queue.
    let bounded ← Tcp.new (capacity := 1)
    let firstSent ← bounded.events.trySend (.closed ⟨false, 10⟩)
    let secondSent ← bounded.events.trySend (.closed ⟨false, 11⟩)
    let bClient ← Tcp.new
    if let some bPort ← bounded.listenPort 0 (ipv6 := false) then
      bClient.connect ⟨false, 12⟩ ⟨v4 127 0 0 1, bPort⟩
      bClient.write ⟨false, 12⟩ "blocked".toUTF8
      sleep (.ofNat 20)
    let fullStart ← readNow
    bounded.flushAndClose 2000
    bClient.flushAndClose 2000
    let fullMs := ((← readNow).since fullStart).toMillis

    -- mapSelector and mapSelectorM transform values and run side effects once.
    let ch : Std.Channel Nat ← Std.Channel.new
    let seen ← IO.mkRef 0
    discard <| ch.send 21
    let mapped ← Selectable.one #[
      .case (mapSelector ch.recvSelector (· * 2)) fun n => pure n ]
    background do
      sleep (.ofNat 10)
      discard <| ch.send 7
    let mappedM ← Selectable.one #[
      .case (mapSelectorM ch.recvSelector fun n => do seen.modify (· + n); return n + 1)
        fun n => pure n ]
    let seenVal ← seen.get

    return [
        holds "clock counts while the device sleeps" (uptime.all (· ≤ before.toSeconds))
      , equal "resolveHost ipv4" r4 #[⟨v4 127 0 0 1, 33445⟩]
      , equal "resolveHost ipv4 only" r4Only #[⟨v4 127 0 0 1, 33445⟩]
      , equal "resolveHost ipv6" r6 #[⟨v6Loopback, 33445⟩]
      , equal "resolveHost ipv6 disabled" r6Off #[]
      , equal "resolveHost mapped ipv4 only" rMapped #[⟨v4 127 0 0 1, 33445⟩]
      , equal "resolveHost empty" rEmpty #[]
      , holds "tcp loopback echo" loopbackOk
      , holds "tcp flushAndClose prompt" (closeMs < 1500)
      , equal "http proxy trailing bytes" httpTrail (some "hello".toUTF8)
      , equal "socks5 proxy trailing bytes" s5Trail (some "world".toUTF8)
      , holds "socks5 proxy refusal emits closed" s5Refused
      , holds "H3 raceStop closes late-completing proxy socket" raceOk
      , holds "tcp events bounded" (firstSent && !secondSent)
      , holds "tcp flushAndClose while full prompt" (fullMs < 1500)
      , equal "mapSelector immediate" mapped 42
      , equal "mapSelectorM async" (mappedM, seenVal) (8, 7) ]
  let netChecks ← run.block
  return [
      holds "readClock monotonic" (before ≤ clock.now)
    , holds "Tcp.new rejects empty proxy host" badEmpty
    , holds "Tcp.new rejects zero proxy port" badPort ]
    ++ netChecks

/-- Check if an action throws an error. -/
private def throws (action : IO α) : IO Bool := do
  try discard action; return false
  catch _ => return true

private def fileChecks : IO (List Check) := do
  let dir : System.FilePath := (← IO.getEnv "TEST_TMPDIR").getD "/tmp"
  let file := dir / "io_test.tox"
  let long : ByteArray := ⟨Array.replicate 100_000 7⟩
  replaceFile file "first".toUTF8
  replaceFile file long
  let written ← IO.FS.readBinFile file
  -- `/dev/full` is always full.
  let full : System.FilePath := "/dev/full"
  let noticed ← if ← full.pathExists then
      pure (← throws (writeAll full "short".toUTF8), ← throws (writeAll full long))
    else pure (true, true)
  -- Leave no room for the new file.
  let blocked := file.addExtension "new"
  IO.FS.createDirAll blocked
  let failed ← throws (replaceFile file "second".toUTF8)
  IO.FS.removeDirAll blocked
  let kept ← IO.FS.readBinFile file
  let ips ← Udp.broadcastIps (throw (IO.userError "not allowed"))
  return [
      holds "a new file replaces the old one" (written == long)
    , equal "we notice a full disk" noticed (true, true)
    , holds "we keep the old file if we can't write the new one" (failed && kept == long)
    , equal "we can broadcast if we can't list the interfaces" ips.size 2 ]

def main : IO UInt32 := do
  let net ← asyncChecks
  let files ← fileChecks
  run (ipChecks ++ endpointChecks ++ addressClassChecks ++ proxyChecks ++ runtimeChecks ++ net ++ files)
