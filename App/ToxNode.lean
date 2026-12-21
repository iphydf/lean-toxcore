import Tox.Client.Client
import Tox.Io.Dns
import Tox.Io.Proxy

/-!
Command-line Tox client running on the real network. This prints each event on
a single line so tests can inspect the output.

    tox_node [--seed N] [--print-id] [--port N] [--name TEXT]
             [--bootstrap HOST:PORT:KEY]... [--friend KEY|TOX_ID]...
             [--request-message TEXT] [--accept-requests] [--message TEXT]
             [--send-file PATH] [--receive-dir DIR]
             [--tcp-relay HOST:PORT:KEY]... [--tcp-port N] [--no-udp]
             [--local-discovery|--no-local-discovery]
             [--handshake classic|prefer-noise|noise-only]
             [--proxy http://HOST:PORT|socks5://HOST:PORT]
             [--load SAVE_FILE] [--save SAVE_FILE]
             [--conference-new TITLE] [--conference-message TEXT]
             [--group-new NAME] [--group-message TEXT]
             [--group-public NAME] [--group-join CHAT_ID] [--group-moderate]

Friends passed as a 32-byte public key are added without a friend request.
Friends passed as a Tox ID receive a friend request. When a friend comes
online, we send `--message` and the `--send-file` file (if configured). If
`--receive-dir` is set, incoming file offers are accepted and saved there.

If `--conference-new` is set, we create a conference and invite each friend
that connects. Incoming conference invites from friends are always accepted.
We send `--conference-message` once connected to a conference and whenever a
peer announces a name (provided another member is present).

If `--group-new` is set, we create a private (invite-only) group and invite
each friend that connects. Incoming group invites from friends are accepted
automatically. We send `--group-message` whenever a peer joins a group.
`--group-public` creates a public group that anyone with the chat ID can join.
`--group-join` joins a group by chat ID. If `--group-moderate` is set, the
group founder updates the group settings when a peer joins, cycles the peer
through each role (moderator, observer, user), and then kicks the peer.

`--load` loads a save file in c-toxcore format. `--save` writes the profile
back to disk when it changes, every second and before profile-relevant events.
If `--print-id` is set with a loaded profile, this also prints the saved name,
friends, conferences, and groups.

`--local-discovery` announces the node on the local network and accepts
announcements from other local nodes. `--tcp-port` runs a TCP relay for other
peers on that port. `--no-udp` disables UDP so all traffic uses the relays
given by `--tcp-relay`.
-/

open Std.Async
open Tox Tox.Crypto Tox.Net Tox.Wire
open scoped Tox.Crypto.Sodium

structure Settings where
  seed : Option Nat := none
  printId : Bool := false
  port : UInt16 := 0
  name : Option String := none
  bootstrap : List (NodeInfo ByteArray) := []
  contacts : List ByteArray := []
  requestMessage : String := "Hello from Lean"
  acceptRequests : Bool := false
  message : Option String := none
  /-- Print node status to stderr every second. -/
  status : Bool := false
  sendFile : Option String := none
  receiveDir : Option String := none
  relays : List (NodeInfo ByteArray) := []
  tcpPort : Option UInt16 := none
  noUdp : Bool := false
  localDiscovery : Bool := false
  handshakeMode : Session.HandshakeMode := .preferNoise
  proxy : Option Io.Proxy := none
  load : Option String := none
  save : Option String := none
  /-- Create a conference with this title and invite every friend. -/
  conferenceNew : Option String := none
  /-- Message to send in every conference once connected. -/
  conferenceMessage : Option String := none
  /-- Create a private group with this name and invite every friend. -/
  groupNew : Option String := none
  /-- Message to send in every group when a member joins. -/
  groupMessage : Option String := none
  /-- Create a public group that anyone with the chat ID can join. -/
  groupPublic : Option String := none
  /-- Chat ID of a group to join. -/
  groupJoin : Option (Bytes 32) := none
  groupModerate : Bool := false

def parseNode (s : String) : Option (NodeInfo ByteArray) := do
  let (host, port, key) ← Io.parseNodeInfo s
  return ⟨⟨← Io.parseIp host, port⟩, ⟨Fixed.ofConcrete (← Bytes.ofHex? key)⟩⟩

def parseHandshake : String → Option Session.HandshakeMode
  | "classic" => some .classic
  | "prefer-noise" => some .preferNoise
  | "noise-only" => some .noiseOnly
  | _ => none

def parseProxy (s : String) : Option Io.Proxy := do
  let (kind, rest) ← match s.splitOn "://" with
    | ["http", rest] => some (Io.ProxyKind.http, rest)
    | ["socks5", rest] => some (Io.ProxyKind.socks5, rest)
    | _ => none
  let (host, port) ← Io.parseHostPort rest
  guard (!host.contains '@' && !host.contains '/')
  let proxy : Io.Proxy := ⟨kind, host, port⟩
  guard proxy.validate.isOk
  return proxy

def parseOptions : List String → Settings → Option Settings
  | [], o => some o
  | "--no-local-discovery" :: rest, o => parseOptions rest { o with localDiscovery := false }
  | "--local-discovery" :: rest, o => parseOptions rest { o with localDiscovery := true }
  | "--print-id" :: rest, o => parseOptions rest { o with printId := true }
  | "--accept-requests" :: rest, o => parseOptions rest { o with acceptRequests := true }
  | "--status" :: rest, o => parseOptions rest { o with status := true }
  | "--send-file" :: path :: rest, o => parseOptions rest { o with sendFile := some path }
  | "--receive-dir" :: dir :: rest, o => parseOptions rest { o with receiveDir := some dir }
  | "--seed" :: n :: rest, o => do parseOptions rest { o with seed := some (← n.toNat?) }
  | "--port" :: n :: rest, o => do parseOptions rest { o with port := ← Io.parsePort n }
  | "--name" :: name :: rest, o => parseOptions rest { o with name := some name }
  | "--conference-new" :: title :: rest, o => parseOptions rest { o with conferenceNew := some title }
  | "--conference-message" :: text :: rest, o => parseOptions rest { o with conferenceMessage := some text }
  | "--group-new" :: name :: rest, o => parseOptions rest { o with groupNew := some name }
  | "--group-message" :: text :: rest, o => parseOptions rest { o with groupMessage := some text }
  | "--group-moderate" :: rest, o => parseOptions rest { o with groupModerate := true }
  | "--group-public" :: name :: rest, o => parseOptions rest { o with groupPublic := some name }
  | "--group-join" :: key :: rest, o => do
    parseOptions rest { o with groupJoin := some (← Bytes.ofHex? key) }
  | "--load" :: path :: rest, o => parseOptions rest { o with load := some path }
  | "--save" :: path :: rest, o => parseOptions rest { o with save := some path }
  | "--message" :: text :: rest, o => parseOptions rest { o with message := some text }
  | "--request-message" :: text :: rest, o => parseOptions rest { o with requestMessage := text }
  | "--no-udp" :: rest, o => parseOptions rest { o with noUdp := true }
  | "--handshake" :: mode :: rest, o => do
    parseOptions rest { o with handshakeMode := ← parseHandshake mode }
  | "--proxy" :: spec :: rest, o => do
    parseOptions rest { o with proxy := some (← parseProxy spec) }
  | "--tcp-port" :: n :: rest, o => do parseOptions rest { o with tcpPort := some (← Io.parsePort n) }
  | "--tcp-relay" :: node :: rest, o => do
    parseOptions rest { o with relays := o.relays ++ [← parseNode node] }
  | "--bootstrap" :: node :: rest, o => do
    parseOptions rest { o with bootstrap := o.bootstrap ++ [← parseNode node] }
  | "--friend" :: contact :: rest, o => do
    parseOptions rest { o with contacts := o.contacts ++ [← ofHex? contact] }
  | _, _ => none

def hex (data : ByteArray) : String :=
  (toHex data).toUpper

def text (data : ByteArray) : String :=
  (String.fromUTF8? data).getD (hex data)

def say (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

/-- Queued file chunk requested by the messaging. It stays queued while the
connection reports `.later`. -/
structure Chunk where
  contact : UserKey
  file : FileId
  position : UInt64
  length : Nat

/-- Application state tracking online and greeted friends, active file
transfers, and created chats. -/
structure App where
  online : List UserKey := []
  greeted : List UserKey := []
  /-- Outgoing file name and contents. -/
  outgoing : Option (String × ByteArray) := none
  chunks : Array Chunk := #[]
  /-- Incoming file transfers (friend key, file ID, name, and buffered data). -/
  incoming : Array (UserKey × FileId × String × ByteArray) := #[]
  /-- Conference created by `--conference-new`. -/
  conference : Option ConferenceId := none
  /-- Group created by `--group-new`. -/
  group : Option GroupId := none

/-- Index of a group in the local group list (0 if missing). We print this index
instead of the key to keep output deterministic across runs. -/
def groupIndex (tox : Client) (group : GroupId) : Async Nat := do
  return ((← tox.groups).findIdx? (·.id == group)).getD 0

def conferenceIndex (tox : Client) (conference : ConferenceId) : Async Nat := do
  return ((← tox.conferences).findIdx? (· == conference)).getD 0

private def groupEventId? : Group.Event ByteArray → Option GroupId
  | .invite .. | .removed .. => none
  | .joined id | .rejected id _ | .peerJoined id _ | .peerExited id ..
  | .peerNick id .. | .peerStatus id .. | .topic id .. | .message id ..
  | .privateMessage id .. | .custom id .. | .customPrivate id ..
  | .moderation id .. | .rolesChanged id | .peerLimit id _ | .privacy id _ | .password id _
  | .topicLock id _ | .voice id _ => some id

private def reactGroup (tox : Client) (options : Settings) (nick : ByteArray)
    (event : Group.Event ByteArray) : Async Unit := do
  match event with
  | .invite contact data name =>
    say s!"GROUP_INVITE {hex contact.bytes.data} {text name}"
    discard <| tox.groupAccept contact data nick
  | .removed _ => say "GROUP_REMOVED"
  | _ =>
    let some id := groupEventId? event | return
    let group ← groupIndex tox id
    let info? ← tox.group? id
    let members ← tox.groupMembers id
    let nickOf (peer : GroupMember) : String :=
      text ((members.find? (·.key == peer)).map (·.nick) |>.getD .empty)
    match event with
    | .joined _ =>
      let groupName := text ((info?.map (·.name)).getD .empty)
      let groupTopic := text ((info?.map (·.topic)).getD .empty)
      say s!"GROUP_JOINED {group} {groupName}"
      -- Print the initial topic here because joining does not emit a topic change event.
      say s!"GROUP_TOPIC {group} {groupTopic}"
    | .rejected _ reason => say s!"GROUP_REJECTED {group} {reason.toUInt8}"
    | .peerJoined _ peer =>
      say s!"GROUP_PEER_JOINED {group} {nickOf peer}"
      if options.groupModerate && info?.any (·.role == .founder) then
        let did (name : String) (ok : Async Bool) : Async Unit := do
          say s!"GROUP_DID {name} {← ok}"
        did "limit" (tox.groupSetPeerLimit id 50)
        did "voice" (tox.groupSetVoice id .moderators)
        did "lock" (tox.groupSetTopicLock id false)
        did "password" (tox.groupSetPassword id "secret".toUTF8)
        did "moderator" (tox.groupSetRole id peer .moderator)
        did "observer" (tox.groupSetRole id peer .observer)
        did "user" (tox.groupSetRole id peer .user)
        did "kick" (tox.groupKick id peer)
        return
      if let some message := options.groupMessage then
        discard <| tox.groupSendMessage id message.toUTF8
    | .peerExited _ _ _ peerNick message =>
      say s!"GROUP_PEER_EXITED {group} {text peerNick} {text message}"
    | .peerNick _ _ peerNick => say s!"GROUP_PEER_NAME {group} {text peerNick}"
    | .peerStatus _ peer status =>
      say s!"GROUP_PEER_STATUS {group} {nickOf peer} {status.toUInt8}"
    | .topic _ _ topic => say s!"GROUP_TOPIC {group} {text topic}"
    | .message _ peer action message _ =>
      say s!"GROUP_{if action then "ACTION" else "MESSAGE"} {group} {nickOf peer} {text message}"
    | .privateMessage _ peer _ message _ =>
      say s!"GROUP_PRIVATE_MESSAGE {group} {nickOf peer} {text message}"
    | .custom _ peer _ data => say s!"GROUP_CUSTOM {group} {nickOf peer} {text data}"
    | .customPrivate _ peer _ data =>
      say s!"GROUP_CUSTOM_PRIVATE {group} {nickOf peer} {text data}"
    | .moderation _ _ _ action =>
      let name := match action with
        | .kick => "KICK"
        | .observer => "OBSERVER"
        | .user => "USER"
        | .moderator => "MOD"
      say s!"GROUP_MODERATION {group} {name}"
    | .rolesChanged _ => say s!"GROUP_ROLES_CHANGED {group}"
    | .peerLimit _ limit => say s!"GROUP_PEER_LIMIT {group} {limit}"
    | .privacy _ privacy => say s!"GROUP_PRIVACY {group} {privacy.toUInt8}"
    | .password _ password => say s!"GROUP_PASSWORD {group} {text password}"
    | .topicLock _ locked => say s!"GROUP_TOPIC_LOCK {group} {locked}"
    | .voice _ voice => say s!"GROUP_VOICE {group} {voice.toUInt8}"
    | .invite .. | .removed .. => pure ()

/-- Print an event and run any action configured in `options`. -/
def react (tox : Client) (options : Settings) (app : App) (event : Event) : Async App := do
  let nick := (options.name.getD "Lean peer").toUTF8
  match event with
  | .messaging (.selfConnection route) => say s!"SELF_CONNECTION {route.isSome}"; return app
  | .messaging (.contactRequest sender message) =>
    say s!"FRIEND_REQUEST {hex sender.bytes.data} {text message}"
    if options.acceptRequests then
      discard <| tox.acceptContact sender
    return app
  | .messaging (.contactConnection key (some _)) =>
    let mut app := app
    if !app.online.contains key then
      say s!"FRIEND_ONLINE {hex key.bytes.data}"
      app := { app with online := key :: app.online }
    if app.greeted.contains key then return app
    app := { app with greeted := key :: app.greeted }
    if let some message := options.message then
      discard <| tox.sendMessage key message.toUTF8
      say s!"SENT {message}"
    if let some (name, data) := app.outgoing then
      discard <| tox.sendFile key name.toUTF8 (some data.size.toUInt64)
    if let some title := options.conferenceNew then
      if app.conference.isNone then
        let chat ← tox.conferenceNew
        app := { app with conference := chat }
        if let some chat := chat then
          discard <| tox.conferenceSetTitle chat title.toUTF8
      if let some chat := app.conference then
        discard <| tox.conferenceInvite chat key
        say s!"CONFERENCE_INVITED {← conferenceIndex tox chat}"
    if let some name := options.groupNew then
      if app.group.isNone then
        app := { app with group := ← tox.groupNew name.toUTF8 nick }
        if let some group := app.group then
          say s!"GROUP_CHAT_ID {hex group.bytes.data}"
      if let some group := app.group then
        tox.groupInvite group key
        say s!"GROUP_INVITED {← groupIndex tox group}"
    return app
  | .messaging (.contactConnection key none) =>
    say s!"FRIEND_OFFLINE {hex key.bytes.data}"
    return { app with
      online := app.online.erase key
      incoming := app.incoming.filter fun (contact, _) => contact != key }
  | .messaging (.contactName key name) => say s!"FRIEND_NAME {hex key.bytes.data} {text name}"; return app
  | .messaging (.contactStatusMessage key message) =>
    say s!"FRIEND_STATUS_MESSAGE {hex key.bytes.data} {text message}"; return app
  | .messaging (.contactStatus key status) =>
    say s!"FRIEND_STATUS {hex key.bytes.data} {status.toUInt8}"; return app
  | .messaging (.contactTyping key typing) => say s!"FRIEND_TYPING {hex key.bytes.data} {typing}"; return app
  | .messaging (.contactMessage key _ message) => say s!"MESSAGE {hex key.bytes.data} {text message}"; return app
  | .messaging (.readReceipt key id) => say s!"RECEIPT {hex key.bytes.data} {id}"; return app
  | .messaging (.fileOffer key file _ _ _ name) =>
    if options.receiveDir.isNone then return app
    discard <| tox.controlFile key file .accept
    return { app with incoming := app.incoming.push (key, file, text name, .empty) }
  | .messaging (.fileControl key file .cancel) =>
    return { app with incoming := app.incoming.filter fun (contact, id, _) => contact != key || id != file }
  | .messaging (.fileControl ..) => return app
  | .messaging (.fileData key file _ data) =>
    let some index := app.incoming.findIdx? fun (k, f, _, _) => k == key && f == file | return app
    let some (_, _, name, soFar) := app.incoming[index]? | return app
    if data.isEmpty then
      if let some dir := options.receiveDir then
        IO.FS.writeBinFile
          (System.FilePath.mk dir / (System.FilePath.mk name).fileName.getD "file") soFar
      say s!"FILE_RECEIVED {name} {soFar.size}"
      return { app with incoming := app.incoming.eraseIdxIfInBounds index }
    return { app with incoming := app.incoming.setIfInBounds index (key, file, name, soFar ++ data) }
  | .messaging (.fileChunkRequest key file position length) =>
    if length == 0 then
      let sentName := (app.outgoing.map (·.1)).getD ""
      say s!"FILE_SENT {sentName}"
      return app
    return { app with chunks := app.chunks.push ⟨key, file, position, length⟩ }
  | .messaging (.contactReliable key data) =>
    say s!"LOSSLESS_PACKET {hex key.bytes.data} {text (data.extract 1 data.size)}"; return app
  | .messaging (.contactUnreliable key data) =>
    say s!"LOSSY_PACKET {hex key.bytes.data} {text (data.extract 1 data.size)}"; return app
  | .messaging (.contactWindow _) => return app
  | .conference (.invite contact _ cookie) =>
    say s!"CONFERENCE_INVITE {hex contact.bytes.data}"
    discard <| tox.conferenceJoin contact cookie
    return app
  | .conference (.connected chat) =>
    say s!"CONFERENCE_CONNECTED {← conferenceIndex tox chat}"
    greet chat
  | .conference (.message chat peer action message) =>
    say s!"CONFERENCE_{if action then "ACTION" else "MESSAGE"} {← conferenceIndex tox chat} {hex peer.bytes.data} {text message}"
    return app
  | .conference (.peerName chat peer name) =>
    say s!"CONFERENCE_PEER_NAME {← conferenceIndex tox chat} {hex peer.bytes.data} {text name}"
    -- A peer sending a name already knows the peer list and can receive our messages.
    greet chat
  | .conference (.peersChanged chat) =>
    say s!"CONFERENCE_PEERS {← conferenceIndex tox chat} {(← tox.conferenceMembers chat).size}"
    return app
  | .conference (.title chat _ title) =>
    say s!"CONFERENCE_TITLE {← conferenceIndex tox chat} {text title}"; return app
  | .conference (.unreliable chat peer data) =>
    say s!"CONFERENCE_LOSSY {← conferenceIndex tox chat} {hex peer.bytes.data} {data.size}"
    return app
  | .group groupEvent =>
    reactGroup tox options nick groupEvent
    return app
where
  /-- Send the configured conference message if at least one other member is
  present. -/
  greet (chat : ConferenceId) : Async App := do
    if let some message := options.conferenceMessage then
      if (← tox.conferenceMembers chat).size ≥ 2 then
        discard <| tox.conferenceSendMessage chat message.toUTF8
    return app

/-- Send queued file chunks in order. Stop on `.later` and drop chunks that fail
with any other error so a cancelled transfer never blocks later chunks. -/
def sendChunks (tox : Client) (app : App) : Async App := do
  let some (_, data) := app.outgoing | return app
  let mut done := 0
  for chunk in app.chunks do
    let bytes := data.extract chunk.position.toNat (chunk.position.toNat + chunk.length)
    match ← tox.sendFileChunk chunk.contact chunk.file chunk.position bytes with
    | .error .later => break
    | .ok () | .error _ => done := done + 1
  return { app with chunks := app.chunks.extract done app.chunks.size }

/-- Print the state of each layer every second. -/
def reportStatus (tox : Client) : Async Unit := do
  repeat
    IO.eprintln s!"STATUS {(← tox.status).replace "\n" " | "}"
    Std.Async.sleep 1000

/-- Process events and flush queued file chunks until the client stops. Retry every
20 ms while chunks remain queued. -/
def loop (tox : Client) (options : Settings) (app : App) : Async Unit := do
  let mut app := app
  repeat
    let event? ←
      if app.chunks.isEmpty then
        let some event ← tox.next | return
        pure (some event)
      else
        Selectable.one #[
          .case tox.nextSelector pure,
          .case (← Selector.sleep (.ofNat 20)) fun _ => pure none ]
    if let some event := event? then
      app ← react tox options app event
    app ← sendChunks tox app

private def nextEntropy (e : Entropy ByteArray Sodium.Secret) :
    Entropy ByteArray Sodium.Secret × Entropy ByteArray Sodium.Secret :=
  let (s, e') := e.secretKey (role := .node)
  (⟨s.secret, 0⟩, e')

/-- Inspect a profile and print keys (and saved contents when loaded) without
opening any sockets. -/
private def printProfile (toxOptions : Tox.Options) (options : Settings) (hasInitial : Bool) :
    IO Unit := do
  let clock : Clock := ⟨⟨0⟩, ⟨0⟩⟩
  let (node, _) ← Tox.initial toxOptions clock
  let mut node := node
  let mut entropy := Sodium.entropyOfSeed (Bytes.zero 32)
  if !hasInitial then
    let (e, e') := nextEntropy entropy
    entropy := e'
    node := (node.callMessaging clock e (.setName "Lean peer".toUTF8)).2.1
  if let some name := options.name then
    let (e, e') := nextEntropy entropy
    entropy := e'
    node := (node.callMessaging clock e (.setName name.toUTF8)).2.1
  let (e, e') := nextEntropy entropy
  entropy := e'
  let (addr, node', _) := node.callMessaging clock e .address
  node := node'
  say s!"PUBLIC_KEY {hex node.identityPublic.bytes.data}"
  say s!"TOX_ID {hex addr.toBytes}"
  say s!"DHT_ID {hex node.nodePublic.bytes.data}"
  if options.load.isSome then
    let (e, e') := nextEntropy entropy
    entropy := e'
    let (name, node', _) := node.callMessaging clock e .name
    node := node'
    say s!"NAME {text name}"
    let (e, e') := nextEntropy entropy
    entropy := e'
    let (contacts, node', _) := node.callMessaging clock e .contacts
    node := node'
    for key in contacts do
      say s!"FRIEND {hex key.bytes.data}"
    let (e, e') := nextEntropy entropy
    entropy := e'
    let (confs, node', _) := node.callConference clock e .list
    node := node'
    let mut idx := 0
    for chat in confs do
      let (e, e') := nextEntropy entropy
      entropy := e'
      let (title?, node', _) := node.callConference clock e (.title chat)
      node := node'
      say s!"CONFERENCE {idx} {text (title?.getD .empty)}"
      idx := idx + 1
    let (e, e') := nextEntropy entropy
    entropy := e'
    let (groups, node', _) := node.callGroup clock e .list
    node := node'
    for gid in groups do
      let (e, e') := nextEntropy entropy
      entropy := e'
      let (info?, node', _) := node.callGroup clock e (.info gid)
      node := node'
      if let some g := info? then
        say s!"GROUP {hex g.id.bytes.data} {text g.name} {text g.nick} {text g.topic}"

def usage : String :=
  "usage: tox_node [--seed N] [--print-id] [--port N] [--name TEXT] [--bootstrap HOST:PORT:KEY]... "
    ++ "[--friend KEY|TOX_ID]... [--request-message TEXT] [--accept-requests] [--message TEXT] "
    ++ "[--send-file PATH] [--receive-dir DIR] [--tcp-relay HOST:PORT:KEY]... [--tcp-port N] [--no-udp] "
    ++ "[--local-discovery|--no-local-discovery] [--handshake classic|prefer-noise|noise-only] "
    ++ "[--proxy http://HOST:PORT|socks5://HOST:PORT] [--load SAVE_FILE] [--save SAVE_FILE] "
    ++ "[--conference-new TITLE] "
    ++ "[--conference-message TEXT] [--group-new NAME] [--group-message TEXT] [--group-public NAME] "
    ++ "[--group-join CHAT_ID]"

def main (args : List String) : IO UInt32 := do
  let some options := parseOptions args {}
    | IO.eprintln usage
      return 2
  -- If a seed is given, keys and nospam are identical across runs.
  let seed : Option (Bytes 32) := options.seed.bind fun seed =>
    Bytes.ofByteArray?
      ((List.range 32).foldl (fun b i => b.push ((seed >>> (8 * i)) % 256).toUInt8) .empty)
  let initial ← match options.load with
    | some path => pure (some (← IO.FS.readBinFile path))
    | none => pure none
  let toxOptions : Tox.Options :=
    { profile := options.save.map System.FilePath.mk
      initial
      port := options.port
      udp := !options.noUdp
      relayPort := options.tcpPort
      localDiscovery := options.localDiscovery
      handshakeMode := options.handshakeMode
      proxy := options.proxy
      bootstrap := options.bootstrap.toArray
      relays := options.relays.toArray
      seed }
  if options.printId then
    printProfile toxOptions options initial.isSome
    return 0
  let run : Async Unit := do
    let tox ← Tox.start toxOptions
    if initial.isNone then
      discard <| tox.setName "Lean peer".toUTF8
    if let some name := options.name then
      discard <| tox.setName name.toUTF8
    say s!"PUBLIC_KEY {hex (← tox.publicKey).bytes.data}"
    say s!"TOX_ID {hex (← tox.address).toBytes}"
    say s!"DHT_ID {hex (← tox.nodeId).bytes.data}"
    say s!"UDP_PORT {tox.port}"
    let outgoing ← match options.sendFile with
      | some path => do
        let name := (System.FilePath.mk path).fileName.getD "file"
        pure (some (name, ← IO.FS.readBinFile path))
      | none => pure none
    for contact in options.contacts do
      match (Bytes.ofByteArray? contact : Option (Bytes 32)), Address.ofBytes? contact with
      | some key, _ => discard <| tox.acceptContact ⟨Fixed.ofConcrete key⟩
      | none, some address => discard <| tox.addContact address options.requestMessage.toUTF8
      | none, none => pure ()
    let nick := (options.name.getD "Lean peer").toUTF8
    if let some name := options.groupPublic then
      if let some group ← tox.groupNew name.toUTF8 nick (closed := false) then
        say s!"GROUP_CHAT_ID {hex group.bytes.data}"
    if let some chatId := options.groupJoin then
      discard <| tox.groupJoin ⟨Fixed.ofConcrete chatId⟩ nick
    if options.status then
      background (reportStatus tox)
    loop tox options { outgoing }
  try
    run.block
    return 0
  catch error =>
    IO.eprintln s!"{error}"
    return 1
