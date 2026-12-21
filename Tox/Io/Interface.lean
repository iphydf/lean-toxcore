import Tox.Framework.Interface
import Tox.Wire.Common

/-!
Interface of the I/O layer. All operations return `Unit`; system
outcomes arrive later as events.
-/

namespace Tox.Io

open Framework Net Wire

/-- The operations that we send from the pure core down to I/O. -/
inductive Op (β : Type) : Type → Type where
  | send (to : SocketAddr) (data : β) : Op β Unit
  | broadcast (port : UInt16) (data : β) : Op β Unit
  | connect (stream : StreamId) (addr : SocketAddr) : Op β Unit
  | write (stream : StreamId) (data : β) : Op β Unit
  | close (stream : StreamId) : Op β Unit

/-- Concrete output record collected by the node for each `Io.Op`. -/
inductive Out (β : Type) where
  | send (to : SocketAddr) (data : β)
  | broadcast (port : UInt16) (data : β)
  | connect (stream : StreamId) (addr : SocketAddr)
  | write (stream : StreamId) (data : β)
  | close (stream : StreamId)
  deriving DecidableEq

/-- Events I/O delivers into the pure core. -/
inductive Event (β : Type) [WireBytes β] where
  | datagram (source : SocketAddr) (data : β)
  | accepted (stream : StreamId)
  | streamData (stream : StreamId) (data : β)
  | streamClosed (stream : StreamId)
  | streamWritable (stream : StreamId) (writable : Bool)
  | bootstrap (node : NodeInfo β)
  /-- Connect to a relay. If it has our own key, this is where we run a relay for others. -/
  | addRelay (relay : NodeInfo β)
  deriving DecidableEq

abbrev interface (β : Type) [WireBytes β] : Interface := ⟨Op β, Event β⟩

end Tox.Io
