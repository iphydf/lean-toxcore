# Differences from c-toxcore

These are the places where lean-toxcore intentionally behaves differently from
c-toxcore. Each item is a candidate change for c-toxcore (and hs-toxcore where
applicable). Everything else on the wire follows c-toxcore.

## DHT

- No empty nodes response. We send nothing when we know no nodes, following the
  spec. c-toxcore sends an empty response, which its own receiver drops
  (`handle_nodes_response_core` rejects `data_size == 0`).
- If a node responds from a known address with a different node ID, we remove
  the old entry and insert the new node normally. It only stays if the
  matching k-bucket accepts it.
  - c-toxcore overwrites the node ID in place (`client_or_ip_port_in_list`).
    That can leave the entry in the wrong k-bucket.
- The routing table has one k-bucket for each of the 256 possible indices.
  c-toxcore has 128 and puts everything beyond that in the last k-bucket (two
  random node IDs share 128 leading bits with probability 2^-128, so this
  never matters in practice).
- We reject non-routable node addresses (`0.0.0.0/8`, `::`, broadcast,
  multicast, port 0, and LAN addresses from WAN sources) in DHT node responses,
  `0x20` DHT forwarding, onion forwarding, Rendezvous candidate pings, and
  `NodeIdAnnounce` UDP hints.
- We rate-limit immediate stranger pings back to a searched peer at an unverified
  address to once per `strangerPingInterval` (2 seconds).
- If no node answers for 25 seconds, or when we lose the route to a contact, we
  ask all close nodes. If none of them answers three times, UDP doesn't work,
  and our circuits start at a relay. c-toxcore waits for 122 seconds. Its
  circuits don't work in that time, so it can't find contacts, and it shows
  itself offline.
- While no node and no relay works, we ask eight nodes at most every 8 seconds.
  The client named four of them. With a relay, we ask once a minute. c-toxcore
  asks a random node every 20 seconds, and each node that it knows once a
  minute. It forgets a named node that doesn't answer.
- Once a minute, we ask one of the nodes that the client named. We also do this
  while we are connected. c-toxcore asks them once. If it starts without UDP, it
  stays on relays when UDP works later. If two devices at home lose the internet
  for more than three minutes, but not each other, they may only find the other
  nodes again when the client bootstraps again.
  - We ask a named node in our LAN until we are connected, and again after an
    outage.
- If a contact talks to us through a relay and doesn't answer at its address for
  8 seconds, we look for a new address. c-toxcore keeps the old one until it is
  122 seconds old.
- If none of a contact's addresses works, we send to the one that we found last.
  c-toxcore never replaces a LAN address with a public one. When a contact
  leaves our LAN, both stay on relays until they connect again.

## TCP relays

- A relay ignores a client closing a connection that doesn't exist. c-toxcore
  closes the client connection instead (`rm_connection_index` returns -1 for an
  unused connection ID).
  - The c-toxcore client can trigger this itself. `kill_tcp_connection_to`
    closes connection 0 on every relay assigned to a peer, even before the
    relay assigns a connection ID.
- A client ignores data on a connection ID that the relay never assigned or
  that is not currently online (before `connected` or after `disconnected`).
  c-toxcore passes unassigned data to connection 0 (`handle_tcp_client_packet`
  reads `number` from an unused connection ID).
- A client rejects reflected TCP relay handshakes (matching our sent nonce, our
  ephemeral public key, or our receive nonce seed), and a relay server closes a
  client that sends `.ping 0`.
- `RelayChannel.read` closes a stream after more than 64 consecutive zero-length
  frames rather than skipping an unbounded flood of empty frames.
- If a contact advertises a loopback relay using its own node ID, we skip that
  relay until we know the IP address of that contact. c-toxcore connects to
  loopback, which is our own host.
- When local discovery (`lan`) is off, we ignore peer-supplied TCP relays with
  non-public addresses (private, loopback, link-local, multicast, unspecified,
  ULA, and IPv4-mapped forms) unless we already hold that relay key. Explicit
  and saved relays stay allowed (see H4 in `doc/security-audit.md`). We never
  connect to a loopback or link-local address from a peer.
- If a contact uses our own relay, we connect to it on our own host. c-toxcore
  always connects to it.
- We keep redialling up to three relays if none of them works. The delay grows
  up to one minute, or 8 seconds if UDP doesn't work either. c-toxcore drops a
  relay after one failed redial (`do_tcp_conns`). A node without UDP then stays
  offline after a short outage until the client adds a relay. `hs-toxcore` tries
  all local relays every 10 seconds. If a peer has no other relay, we try again
  after 8 seconds at most. While the peer is silent and no relay works, we try
  every 2 seconds.
- If a peer doesn't acknowledge anything, we use another relay (see Sessions). We
  also ask all its relays if they still work. A contact has two round trips to
  answer. A relay that is silent for the same time, but at least a second, is
  lost. In a group, both have 3 seconds. c-toxcore keeps sending through the
  same relay until a ping times out, up to 40 seconds later.
- In a group, we send through the next relay of a member that doesn't acknowledge
  anything. If we hear from it on another relay, but not on the one that we use,
  we use that one.
- When the direct route to a peer breaks, we open new connections to our idle
  relays. Nobody tells us if our network changed. The old connections don't work
  then.
- We try the relays that a contact told us as soon as it is on no other relay.
  c-toxcore waits until the contact is offline.

## Sessions

- We support the optional Noise IK handshake (`0x1c`, v1,
  `Noise_IK_25519_ChaChaPoly_BLAKE2b`) in `classic`, `preferNoise`, and
  `noiseOnly` modes. This matches `hs-toxcore` and the `c-toxcore` `noise-ik`
  branch, not released `c-toxcore`.
- Our clock also counts while the device sleeps. When it wakes up, we know that
  our sessions are gone, and connect again within seconds. On Linux, the clock
  of c-toxcore stands still. Its friends look online for another 30 seconds, but
  don't get any messages.
- When we start, we look for one contact after the other, with 4 milliseconds
  between two requests. 100 contacts take about 3 seconds. c-toxcore asks for all
  of them at once. With 300 contacts, that's over 2,000 packets, and routers drop
  many of them.
- After an outage, we first try the old node IDs of our contacts. c-toxcore
  forgets them after 122 seconds. It has to find the contacts through the onion
  again.
- We send our node ID to each node that knows a contact as soon as we find it.
  After an outage, we repeat this after 3, 6, 12, and 24 seconds. c-toxcore only
  repeats it every 30 seconds. The first packet gets lost if the contact has a
  new address.
- If a lost contact tells us its node ID, we send it our node ID at once,
  directly or over the DHT. We also search for it again. A contact on c-toxcore
  needs our node ID to connect to us, because it doesn't know the Noise
  handshake. c-toxcore only starts to connect.
- Many of the nodes that a client names can be gone. A dead node breaks all
  circuits through it. Until somebody answers us, we build a new circuit for each
  request, with as few unknown nodes as possible. After that, we only use nodes
  that answered us, nodes of a circuit that worked, and our relays. c-toxcore
  takes random nodes.
- If nobody answers six requests in a row, we can't rely on any node, so all of
  them have to answer again. The same goes for an outage. c-toxcore also uses the
  old ones.
- We don't use ourselves as a node of a circuit, and don't announce ourselves to
  ourselves. If we know fewer than three nodes, we do ask ourselves where a contact
  is. In a network of two, only we know that.
- With UDP, we build circuits from nodes that we found with random keys, and from
  the ones that are furthest from us. We don't use the nodes that we ask, because
  anybody can run nodes close to our keys. If possible, the nodes of a circuit are
  on different hosts, and the first one isn't the one that we ask.
- We keep 3 first nodes for our circuits as long as they answer. Only they see our
  address. c-toxcore picks new ones after 20 minutes, so sooner or later it picks a
  bad one. All searches for a contact start at the same one. After an outage, we
  pick new ones. When we start with one node, all 3 are that node. We replace two
  of them once we know enough others.
- We never ask a node through a circuit that starts there. If we only have one
  relay, we don't ask the node of that relay. We do it after 5 seconds if we
  don't know three nodes. All our relays know our address, so without UDP, we
  only pick their nodes if there are no others.
- We search for a contact with a new key after a minute. c-toxcore uses one key
  until it stops, so the nodes near the key of a contact can see that the same
  client still searches.
- We search about 24 times an hour for each contact that is offline, or less with
  more than 100 contacts. c-toxcore searches 4 times an hour. This helps two
  contacts who both stayed online while the network was split.
- After an outage, we search for all contacts at once. This only happens if we
  were really offline.
- Some networks block UDP. Then we only reach nodes in our own network, and use a
  relay outside for our circuits. Without such a relay, we have no connection to
  the internet, and only use the nodes in our own network.
- If hole punching doesn't work, we wait longer after each attempt, up to 2
  minutes. We start again when one of us has a new address.
- We announce ourselves as soon as we know a node, and tell the client at once
  when we are online. c-toxcore waits 3 seconds before each of these. If UDP
  doesn't work, it also waits 6 seconds until it uses relays. We use them from
  the start.
- We measure how fast our packets arrive, and send about that fast. We only slow
  down when they wait in a queue, or when more get lost than usual. c-toxcore
  measures how much its send queue shrinks. The queue can't shrink while a packet
  is missing, so c-toxcore gets slower with each loss. On Wi-Fi that loses 5% of
  the packets, a file uses about 80% of the line, instead of 30%.
- While we send sound or video to anybody, files leave a fifth of the line free.
  c-toxcore doesn't know about calls there.
- If the queue stays longer than 0.1 seconds for a second, we send at half speed
  for another one. If that doesn't change the queue, somebody else fills it. Then
  we don't slow down for it. A photo of 3 MB takes 36 seconds next to an upload
  over DSL, and about 100 with c-toxcore.
- If a contact is silent for two round trips, we send the oldest and the newest
  packet again. c-toxcore waits up to two seconds until the contact asks for
  them.
- We send them on all routes at once: directly and through each relay. We take a
  relay if the contact answers there, and the current route stays silent. After
  somebody leaves the Wi-Fi, messages arrive again within a second. c-toxcore
  waits until it hasn't heard anything for 8 seconds.
- We use the closest relay to a contact, and measure that with cookie requests.
  c-toxcore uses the first relay in its list, even if it's on another continent.
- While a direct route works, we stay connected to one relay for each contact.
  c-toxcore disconnects from relays that only have such contacts, so nobody can
  reach it there during those 8 seconds.
- We reconnect to a relay at once if it worked for 10 seconds before. The relay
  is probably fine, and our own network has changed.
- Packets wait here while a relay is busy. Later ones queue up behind them, and
  files wait until they have left. Our requests and unreliable packets have the
  number of the first packet that waits. In c-toxcore they have the number of
  the next new one, so the contact asks for packets that haven't left yet.
- We ask for missing packets 100 milliseconds after we notice them, and as soon
  as we have a route again. c-toxcore waits for the next regular request, up to
  a second later.
- We keep up to 65,536 packets for all contacts together if they came too early or
  wait for a slow client. Each contact can be as many packets ahead as there is
  room left, but at least 64. c-toxcore keeps up to 32,768 for each contact, and
  that can be 45 MB.

## Files

- A new file takes the next file number. c-toxcore takes the lowest free one. If
  both sides cancel a file at the same time, the second cancel can then hit the
  next file. The receiver can even save the next file under the name of the last
  one, if it accepted that one just before.
- If a client answers the requests for one file slowly, the other files to that
  contact continue. Each file can have its share of the send window as open
  requests. c-toxcore doesn't count open requests.

## Conferences

- We answer an invite again if the contact comes back before we are connected.
  The answer or the peer list gets lost if the contact goes offline at that
  moment. c-toxcore waits for the list for good. If another contact invites us
  meanwhile, we answer that invite as well. c-toxcore ignores it.
- We number conferences by the first two bytes of their IDs. An invite contains
  this number. It stays the same when we restart, so a contact can accept an old
  invite. c-toxcore counts from 0. If the numbers change in a restart, the
  contact waits for good.
- We invite a contact that wants to rejoin if we don't know it as a member. A
  member answers an invite without asking its user (`INVITE_MEMBER_ID`). This
  happens if one of us left and came back while the other one was away. If we
  aren't in the conference yet, we remember the contact until we are. c-toxcore
  ignores such a contact, so the two stay apart.
  - Nobody gets in this way who couldn't before. A contact that knows the
    conference ID can always send us an answer to an invite that never was.
- c-toxcore asks for the peer list before it says that it is online
  (`handle_packet_online`). We answer once it is online. c-toxcore drops the
  question, so a member that comes back within a minute keeps an old title.
- Our pings carry our name (`GROUP_MESSAGE_NAME_ID` in place of
  `GROUP_MESSAGE_PING_ID`). A member that was away for less than a minute can
  have missed a new name, and nobody notices that. c-toxcore only sends the name
  again to members that were gone for longer.
- We remember the numbers of members that left. They don't come back through the
  peer list of a member that hasn't heard of it. In c-toxcore, they appear again
  for a minute. Old messages from them can show twice. A member can also come back
  with an old save file, and then uses its old number. We notice that because its
  messages have greater numbers than the one with which it left.
- A peer list can't change the number of a member that talks to us. We need a
  message from the new number first. c-toxcore takes the number from the last
  peer list. If a contact accepts an invite, leaves at once, and comes in
  through somebody else, two parts of a conference can know different numbers.
  In c-toxcore, they swap them with every list, and nobody gets the messages of
  that member.
- If a member was silent while the title changed, we send the title again within
  20 seconds. We wait for a random time, so that mostly one member sends it for
  all. If two parts of a conference have a new title each, the first one wins.
  In c-toxcore, they keep different titles.
- If two members set a title at the same moment, each one gets the title of the
  other. Both then send it again in the same way, and the first one wins. In
  c-toxcore, the members keep different titles.
- We only tell a title that we are sure about: we have set it or heard of it,
  and weren't alone since. c-toxcore swaps the titles of two members that were
  both alone (`title_fresh` is false on both sides). We send our title to all if
  nobody tells us one for 10 to 30 seconds.
  - If we were alone right after we set a title, we don't know if anybody got it.
    A member that still has the title before that gets ours. If it has another
    one, we take that.
- For a minute after a start or an outage, we also connect to the members that
  were next to us. They still expect us then. c-toxcore waits for a contact that
  is in the conference. It stays alone if there is none.
  - We don't tell the members when we stop. They would close the session at
    once, like in c-toxcore. They see us for up to a minute longer.

## Groups

- We acknowledge each fragment of a long packet on arrival. c-toxcore only
  acknowledges the empty trailing fragment (`handle_gc_packet_fragment` sends
  an ack when `frag_ret == 0`), so the sender resends the other fragments after
  2 seconds to get acks.
- We acknowledge a leaving member. c-toxcore skips acks for peers marked for
  deletion (`gc_send_message_ack` returns early for `pending_delete`), so the
  leaving peer waits the full 12 seconds before removing the group.
- We send our name to a new member before reporting the join to the client,
  even without a request.
  - c-toxcore waits for a request from the member, which arrives after the
    member sends a name. A message sent from the "peer joined" callback can
    then arrive before the sender is known, so it is dropped while still marked
    received (`handle_gc_broadcast` fails after `gcc_handle_received_message`
    records the number).
- If two members connect at the same time, both send a response. If one
  response is lost, the peer that received the other response sends an ack and
  does not resend.
  - We accept that ack (which carries the sequence number after the lost
    response) as the response. c-toxcore keeps waiting until one side times out
    (`handle_gc_handshake_response` ends the handshake on the receiving side).
- Unacknowledged data is resent 2, 4, 8, ... seconds after the first send.
  c-toxcore resends in the second after each of those times
  (`gcc_resend_packets` compares the last attempt against a power of two).
- A lost packet comes again much sooner. We acknowledge packets that come too
  early, ask for up to 32 missing ones at once, and ask again if they take too
  long. c-toxcore asks for one packet a second (`gc_send_message_ack`), and only
  when a later one arrives. It drops early fragments, so we send them again as
  well. The specification of groups has all rules (section "Lost packets"). If a
  line loses 5% of the packets, 20 long messages at once take less than a second,
  or 4 seconds if the other member uses c-toxcore. Without these rules, it was
  8 to 40 seconds.
- We keep up to 8,192 early packets for all members of a group together. Each
  member can have as many as there is room left, but at least 16. c-toxcore keeps
  up to 2,048 for each member.
- When a member comes online on a relay, we send everything again that it didn't
  acknowledge. We also do that when we hear from it after 5 seconds of silence.
  c-toxcore waits for the next attempt, up to 16 seconds later.
- If a member doesn't acknowledge a packet after two more attempts, and we heard
  nothing on the direct route for 5 seconds, we use a relay. c-toxcore waits for
  16 seconds.
- While the direct route to a member doesn't work, we knock at its address once a
  second. A knock is a ping that contains only a number. A member that gets it
  knows where we are, and knocks back if that's new. c-toxcore ignores it
  (`handle_gc_ping`). If we know a relay of the member, we send all other packets
  only there.
  - c-toxcore sends everything to our last address as long as it gets packets
    from us directly. Nothing arrives after our network changed. Both give up
    after 58 seconds.
- We tell a member our address in every ping while it doesn't reach us directly.
  c-toxcore does this once a minute.
- If one of our contacts is a member, we also knock at the address where its node
  answers. At home, that's often the only one that works. c-toxcore only uses it
  until the first handshake.
- In a closed group, a member who isn't our contact can be at home with us. It tells
  us our own public address then, so we also knock at the nodes in our network. Each
  of them can read our key for the group. In an open group we don't do this, because
  they could join and find out who we are.
- We store the relays of a member. If it has no route, we try them. c-toxcore
  waits until the member shares them again.
- When we reach a member through a contact, we replace any cached address with
  the address of that contact.
  - c-toxcore only uses the contact's address if none is stored
    (`connect_through_friend`). If two contacts rejoin from new ports, both
    then send handshakes to stale addresses.
- We search for the members of a public group near its chat ID. c-toxcore uses a
  random key for each member (`m_create_group_connection`). Two members only find
  each other if they happen to query the same node (every node in a small
  network, just luck in a large one).
- We announce ourselves to each node of a group every 50 seconds. c-toxcore waits
  up to an hour. Nodes forget an announcement after a minute.
- A node stores one announce per member in a group. c-toxcore puts each new
  announce into the next of the 16 group slots (`add_announce`), so one chatty
  member can fill all of them.
- If a group in a save file cannot be parsed, we preserve it in the file.
  c-toxcore stops at the first unreadable group and drops the rest on save
  (`handle_groups_load`).
- We also save a group that we joined but that hasn't connected yet, with
  version 0 and the password that we join with. c-toxcore can load it and joins
  the group, but doesn't save such a group itself (`gc_group_is_valid`), so it
  is gone after a restart.
- We try to reach the inviter every 22 seconds until we are connected. This also
  works after a restart. If another invite arrives before that, we accept it
  without asking the client. c-toxcore forgets an inviter that doesn't answer
  within 12 seconds. Only newer versions look for it again through their
  contacts. It ignores new invites to a group that we already joined.
- If we were kicked, a new invite goes to the client again, and we join with our old
  key, as in c-toxcore.
- We apply the wire-compatible group hardening listed in
  `doc/security-audit.md`. Staged re-handshakes keep the active session until
  the ack opens under the new key (M1). Closed groups reject unknown
  `joinPrivate` senders (M2). We enforce TCP
  transport on all peer relay additions (H4), ignore `GP_PING` addresses on
  active UDP as well as non-routable `GP_PING` addresses when on WAN, and
  rate-limit NACK resends (M9). We reject unlocked topics from or signed by
  observers (M11), require exact `topicLock` versions without the 12-second
  post-connect wildcard, and guard `0xffffffff` wrap (M12). Failed key
  rotations use a separate cooldown (L12).
- We take the answer to our key rotation as soon as it arrives. Older versions
  of c-toxcore send all packets again with their new key, also the ones from
  before the answer. c-toxcore waits for these first, but can't read them, so
  both sides wait until they time out.
- When a peer-list sync request is suppressed by the 3-second limit, we do not
  stamp `lastSyncResponse` unless another requested part was queued. c-toxcore
  returns `true` from `sync_response_send_peers` and still stamps
  `last_sync_response`, blocking the peer for another ping interval.
  - On the requesting side, we also retry an unanswered peer-list request after
    13 seconds plus up to 6 seconds of random jitter (up to 4 retries, with no
    timer slack) so two peers do not stay in lockstep behind a founder's
    3-second limit.
  - To avoid dropping a peer's handshake while two members alternate under M2,
    we remember up to 64 recently introduced member keys for 60 seconds (from
    trusted sync responses, never from DHT announces). The key of a contact who
    accepted our invite stays until the contact sends the right password or is
    kicked.
- We send a new nick or status to unconfirmed members as soon as they are
  confirmed. c-toxcore only sends it to confirmed peers. Members that join at
  that moment never see the change.
- A new topic can cross a change of the topic lock or of a role. Some members
  then have a topic that all others reject. We ask other members for their topic
  in this case, and we use the lock version for new topics while the lock is
  off. In c-toxcore, the group keeps two different topics until the founder sets
  a new one.
- We remember all contacts that we invited to a group. c-toxcore remembers the
  last 10 (`MAX_GC_SAVED_INVITES`), so with 15 invites at once, the first five
  contacts can't join a closed group.
- We save the key of a contact that accepted our invite, because M2 would
  reject the contact after our restart. We remove it if the contact sends a
  wrong password.
- We remember all members of a closed group, up to 4,096. Of these, 100 have an
  address, like in c-toxcore. We don't let strangers in (M2), so in a bigger
  group, nobody else could come back after a restart. The keys of the others are
  in another new section of the save file (101).
- We never drop a member because its key is old. The two sides of a session
  change keys every 5 minutes, and only one of them starts this. If it can't
  reach the other one at that moment, the change happens later. A member that is
  gone doesn't answer pings.
- We remember more of a group than c-toxcore after a restart: the contact that
  invited us, open invites, contacts that accepted one, members that we kicked,
  members that may not know the current password, a password that the user
  entered, older signatures of the founder, and the observers. c-toxcore forgets
  all of them. If everybody
  restarts, its observers can talk again. This is a new section in the save file
  (100). c-toxcore skips it. An invite stays open until the contact accepts it.
  Remove the contact to take it back.
- Members always use the private join method for their handshakes. c-toxcore uses
  the public one in open groups until the next restart. If the group closes while
  a member is away, nobody answers that member.
- When we join a group from an invite again after a wrong password, we don't
  announce it. We don't know yet if the group is closed. c-toxcore announces it.
- When a contact asks whether we are in a group, our group endpoint connects to
  the relays that we name in the answer. In c-toxcore those relays may sleep in
  the group, so a member who can only be reached through a relay can't come back
  once all others talk directly. We also stay on our relays while a ping shows
  that somebody is missing. A new member without UDP can only reach us there.
- We tell every member our relays soon after we meet it, and then every 3
  minutes. c-toxcore only does this if it knows a relay of that member. If a
  contact with c-toxcore invites two members, both may know no relay of anybody.
  They then lose each other when UDP stops for one of them.
- When a peer joins a closed group through us, we introduce it to all members at
  once with an unrequested sync response, and we accept such a response from a
  confirmed member. Otherwise M2 would keep the newcomer from meeting them until
  the next pings, or for good if the inviter leaves before that. hs-toxcore does
  the same. c-toxcore admits every peer to a closed group.
  - Somebody with c-toxcore can invite a stranger. It gives up after 12 seconds.
    If it tries to connect twice, we ask up to three members for their list, at
    most three times a minute. When it has shown the password, we introduce it to
    all members.
  - If a ping shows that somebody is missing here, we may know who that is, but
    couldn't connect. We try again then, and don't ask for a list. c-toxcore
    only sends one list every 3 seconds, and new members need it more.
- In all groups, we also introduce a new member to peers that got our member
  list less than 12 seconds ago. We ignore their sync requests for that long.
  c-toxcore has the same rule in newer versions. In older ones, two peers that
  join at the same time only see each other after the next pings.
- One of two members has to send its password first. We only do this if we know
  that the other one has the current password. After a password change,
  everybody has to show us again that they know it. c-toxcore sends the password
  to every member that it contacts. Some of them can have been kicked.
  - If both of us wait, we show each other that we have the same settings. For
    this, we send a new unreliable packet (`0x20`). It contains the version of
    the settings, and a SHA-256 hash of the founder's signature and both member
    keys. This hash doesn't help to guess the password. c-toxcore ignores the
    packet. Two members that never had the same settings can't show it. One was
    away when the founder changed something, and the other one joined after
    that. In an open group, they only connect once somebody comes who knows
    both.
  - Newcomers go first. We also send a password from our user to all members
    that we remember, and in an open group to all that we contact.
  - A member on c-toxcore waits for our password if we contact it. We don't send
    it if this member was away when the password changed. It has to contact us.
    If a member only answers our handshake, we let it contact us for the next
    minute.
- A minute after a password change, we disconnect all members that haven't shown
  that they know the new password. Nobody told it to them. They may have been
  kicked. Until then, we ask them for their info with every ping, because
  c-toxcore sends its password with this info. c-toxcore keeps the connection,
  so they still get all messages.
- A member who loses the connection while the founder changes the password gets
  the new settings from the founder for up to 15 minutes. Other members only
  reject it. They can have missed that somebody was kicked, and the settings
  contain the password. If there was a moderator in the last 15 minutes, the
  founder can have missed a kick too. The user then has to enter the new
  password. In c-toxcore the member stays alone, without an error, until the
  user does that.
- The founder can't change the password in the first minute after a start or an
  outage if a member is missing. All members that it hasn't found yet would need
  the new password. If there was a moderator in the last 15 minutes, this also
  holds for 15 minutes after it lost all members. It can be the one that is cut
  off. c-toxcore allows this.
- Every 10 minutes, we try a member of a closed group that we remember but that
  isn't here. An outage can split the group into parts where nobody is alone.
  c-toxcore stops looking for lost members after 15 minutes, so the parts stay
  separate until somebody restarts. We also ask our contacts if they are in the
  group, because the members can have new addresses. We ask a contact as soon as
  it comes online. In a closed group, we only connect to those that we remember
  as members. Others may have been kicked. A newcomer only connects to the
  contact that invited it, and waits for it, also in an open group. If another
  contact invites it, our user decides.
- If somebody asks us to let it in before we are in the group, we answer once we
  are. A founder on c-toxcore needs this after a restart. It only sends pings
  once somebody answered. Its contacts need these pings to hear of each other.
- When a contact asks whether we are in a group, we only answer members that we
  know and contacts that we invited. Otherwise, a contact that was kicked could
  find out who we are in the group. Nobody knows us yet in an open group that we
  just join by its ID, so we don't ask about those. Newer versions of c-toxcore
  do the same, but they only answer members.
- Before we reject a password, we send the version of our settings. A member
  with newer settings then ignores the rejection. c-toxcore doesn't send a
  version.
- Members that are together don't believe a single member that rejects their
  password. They only believe the founder. A founder on c-toxcore doesn't send
  the version of its settings, so we believe its second rejection. If the
  founder has the older settings, it gets the new ones from the members. This
  can happen after it restored a backup. It doesn't tell them to others then,
  because it doesn't know who was kicked since the backup. A founder on
  c-toxcore doesn't take the new settings. Its members leave after the second
  rejection.
- A member that has newer settings but doesn't send them for a minute shows us
  that our password is old. We leave it and ask the others. c-toxcore doesn't
  answer requests with a wrong password, and stays connected.
- We listen to rejections as long as no member accepts us. The password can
  change before the first member accepts a newcomer, or while we are away.
  c-toxcore ignores rejections once it got the group state, so it stays alone
  without an error. Once we were in the group, we only listen to members that we
  remember. In c-toxcore, anybody can throw us out after a restart.
- A member asks all others again before it gives up. It only believes the
  founder, a second member, or the only member that it knows. Any other member
  can have missed a password change itself. Unless our user entered a password,
  it waits a minute for the founder first, which can still tell it the new
  password. If our user entered one, a single member with newer settings is
  enough. Members with our settings can't tell a typo from a newer password, so
  we wait for the founder then.
- If only one side knows of a password, we don't read peer info that starts with
  one. We send our settings instead. c-toxcore reads the password as the name of
  that member.
- We accept a new nick or status from a confirmed member that still has an old
  password. c-toxcore ignores it, so other members can miss the change for good.
- We accept a kick before the sender is confirmed. This can happen right after our
  restart. c-toxcore ignores the kick then. Nobody sends it again.
- After a kick, we keep the connection to that member until it has heard of the
  kick. We wait for up to a minute. One of us can be offline at that moment.
  c-toxcore closes the connection at once. The member then comes back without
  knowing.
- We remember whom we kicked from a closed group. We tell this to every member
  that comes back, and repeat the kick if somebody introduces the kicked member
  again. The kicked member hears of it when it comes back to us. It needs a new
  invite. In c-toxcore, others can bring it back.
  - If a moderator kicked the member, a new invite must come from the founder.
    Otherwise the client of the moderator repeats the kick. This also happens if
    the moderator wasn't connected to the founder when the member came back.
  - An open invite from before the kick still counts. A newcomer has a new key,
    so we can't know that it is the same person.
  - If the group was open and closed while we were away, we forget our kicks.
    Everybody could come back until then.
- Observers and moderators lose their role before a kick. We can miss that, so
  we also accept a kick from the founder or another higher role. c-toxcore
  ignores the kick then.
- If a peer doesn't introduce itself within a minute, we disconnect it. Nobody
  can see it in the group before that. In c-toxcore, it can stay as long as it
  sends packets.
- We ping a silent member more often before we give up. After an outage, we
  answer the first ping of a silent member at once. This way, members don't
  leave because of an outage of up to 42 seconds. In c-toxcore, 34 can be too
  long.
- We ask for the moderator list again if it doesn't match the settings. It can
  get lost in a restart. The checksum of the roles in a ping doesn't change if
  two members swap their roles.
- Role changes need a connection to the group, because others can have a newer
  list of observers. In c-toxcore, a founder can start a new list right after a
  restart, and the group then has two different lists.
- A bulk moderator-list or sanctions sync emits a separate `rolesChanged` event
  instead of a moderation event with invalid peer IDs. c-toxcore calls its
  moderation callback with `gc_invalid_peer_id()` (`(uint32_t)-1`) for both
  source and target.
- Joining an active or disconnected group returns `alreadyJoined`, and
  reconnecting is a separate `rejoin` operation. c-toxcore turns
  `gc_group_join` on an existing group into `gc_rejoin_group`.
- A moderator can make a member an observer while the founder makes it a
  moderator. It is on both lists then. We treat it as a moderator. c-toxcore
  sets its own version of the settings to 0 to get them again. That doesn't
  help, and it doesn't let anybody into the group until the founder changes a
  role.

## Kept for compatibility

We still match c-toxcore in these cases, even though a different design would
be better. Changing them requires updating both sides.

- A node stores a group announce from any requester without the cookie
  required for a user announce (`pack_group_announces`).
- The topic received on join does not emit a client event, because it arrives
  before the member is marked connected (`handle_gc_topic`).
