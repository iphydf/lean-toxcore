import Tox.Client.Client
import Tox.Io.Dns

/-!
Simple echo bot that accepts all friend requests and echoes back every friend
message.

    echo_bot PROFILE HOST:PORT:KEY...

If the profile file does not exist yet, it is created automatically. The
remaining arguments are bootstrap nodes (IPv4 or bracketed IPv6 address, port,
and hex key) used to join the network.
-/

open Tox Tox.Net Tox.Wire

def parseNode (s : String) : Option (NodeInfo ByteArray) := do
  let (host, port, key) ← Io.parseNodeInfo s
  return ⟨⟨← Io.parseIp host, port⟩, ⟨Fixed.ofConcrete (← Bytes.ofHex? key)⟩⟩

def main : List String → IO UInt32
  | profile :: nodes => do
    let bot := Tox.run { profile := some profile, bootstrap := (nodes.filterMap parseNode).toArray }
      fun tox event => do
        match event with
        | .messaging (.selfConnection (some _)) =>
          IO.println s!"online as {toHex (← tox.address).toBytes}"
        | .messaging (.contactRequest sender _) => discard <| tox.acceptContact sender
        | .messaging (.contactMessage sender action text) =>
          discard <| tox.sendMessage sender text action
        | _ => pure ()
    bot.block
    return 0
  | [] => do
    IO.eprintln "usage: echo_bot PROFILE HOST:PORT:KEY..."
    return 2
