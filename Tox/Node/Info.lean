import Tox.Base.Codec
import Tox.Wire.Packet

/-!
Bootstrap node info packet containing a version number and a message of the day.
Only bootstrap nodes answer these requests; it is outside the core protocol.
-/

namespace Tox.Node.Info

def type : UInt8 := Wire.PacketType.bootstrapInfo

/-- Required request size in bytes. Only the first byte is checked. -/
def requestSize : Nat := 78

/-- Maximum message length in bytes (longer messages are truncated). -/
def maxMessage : Nat := 256

/-- Build a response if `datagram` is a valid bootstrap info request. -/
def answer (version : UInt32) (message datagram : ByteArray) : Option ByteArray :=
  if datagram.size == requestSize && datagram[0]? == some type then
    let hdr := (Codec.u32 (β := ByteArray)).put version (ByteArray.empty.push type)
    some (hdr ++ message.extract 0 maxMessage)
  else none

end Tox.Node.Info
