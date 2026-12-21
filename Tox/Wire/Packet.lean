/-!
Top-level UDP datagram type bytes and owner classification. The overlay routes
incoming datagrams by the first byte without decoding upper-layer formats.
-/

namespace Tox.Wire.PacketType

-- DHT and local peer discovery (Overlay).
def pingRequest : UInt8 := 0x00
def pingResponse : UInt8 := 0x01
def nodesRequest : UInt8 := 0x02
def nodesResponse : UInt8 := 0x04
def dhtRequest : UInt8 := 0x20
def localDiscovery : UInt8 := 0x21

-- Contact session (Session).
def cookieRequest : UInt8 := 0x18
def cookieResponse : UInt8 := 0x19
def cryptoHandshake : UInt8 := 0x1a
def cryptoData : UInt8 := 0x1b
def noiseHandshake : UInt8 := 0x1c

-- Group chats (Group).
def groupHandshake : UInt8 := 0x5a
def groupReliable : UInt8 := 0x5b
def groupUnreliable : UInt8 := 0x5c

-- Onion forwarding, announce, and data (Onion relay and Rendezvous).
def onionSend0 : UInt8 := 0x80
def onionSend1 : UInt8 := 0x81
def onionSend2 : UInt8 := 0x82
def announceRequestOld : UInt8 := 0x83
def announceResponseOld : UInt8 := 0x84
def onionDataRequest : UInt8 := 0x85
def onionDataResponse : UInt8 := 0x86
def announceRequest : UInt8 := 0x87
def announceResponse : UInt8 := 0x88
def onionRecv3 : UInt8 := 0x8c
def onionRecv2 : UInt8 := 0x8d
def onionRecv1 : UInt8 := 0x8e

-- Non-protocol bootstrap info (handled by the bootstrap node's I/O).
def bootstrapInfo : UInt8 := 0xf0

-- Inner request IDs carried in DHT 0x20 and onion 0x85/0x86 packets.
def innerContactRequest : UInt8 := 0x20
def innerNodeIdAnnounce : UInt8 := 0x9c
def innerNatPing : UInt8 := 0xfe

def isOnionRequest (type : UInt8) : Bool :=
  type == announceRequestOld || type == onionDataRequest || type == announceRequest

def isOnionResponse (type : UInt8) : Bool :=
  type == announceResponseOld || type == onionDataResponse || type == announceResponse

/-- Layer that owns a top-level UDP datagram kind. -/
inductive Owner where
  | dht
  | lan
  | onionRouter
  | rendezvous
  | session
  | group
  | unknown
  deriving DecidableEq, Repr

/-- Classify a top-level UDP datagram by its first byte. -/
def owner (type : UInt8) : Owner :=
  if type == pingRequest || type == pingResponse || type == nodesRequest
      || type == nodesResponse || type == dhtRequest then .dht
  else if type == localDiscovery then .lan
  else if type == cookieRequest || type == cookieResponse
      || type == cryptoHandshake || type == cryptoData
      || type == noiseHandshake then .session
  else if type == groupHandshake || type == groupReliable || type == groupUnreliable then .group
  else if isOnionResponse type then .rendezvous
  else if type == onionSend0 || type == onionSend1 || type == onionSend2
      || type == onionRecv3 || type == onionRecv2 || type == onionRecv1
      || isOnionRequest type then .onionRouter
  else .unknown

end Tox.Wire.PacketType
