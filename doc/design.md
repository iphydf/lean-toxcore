---
title: lean-toxcore
authors: iphydf
first_proposed: 2026-12-19
last_revision: 2026-12-22
state: DRAFT
---

A Tox library in Lean, designed from first principles.

# Objective

We design lean-toxcore from the wire protocol up. Only the protocol is fixed.
Everything else is ours to design, including the public API.

Goals:

- A design that a reader can hold in their head: few ideas, used everywhere.
- Types that say what is true: a state that can't happen can't be written,
  and a layer can't reach what it may not use.
- A library that only works when there is something to do, and whose cost we
  can measure.
- In the end, strong proofs of the security properties that matter (see
  Security goals). We write the proofs the code needs now, and the design is
  made so that those can follow.

Non-goals:

- Changing the wire protocol. Extensions are opt-in and negotiated.
- Following the structure or the API of another implementation.
- Fitting the design to another language.
- Building a separate Lean app.

# Principles

1. Compatible. A node built to this design talks to every c-toxcore node. The
   protocol decides what the layers are. We don't invent a structure and then
   bend the protocol into it.
2. Safe against any peer. No input from the network makes us fail, grow
   without limit, or accept what its sender could not have made.
3. Layered. A layer uses lower layers through their interfaces, and never goes
   around a layer that manages something for it.
4. Readable alone. A layer can be read, tested, and changed without reading
   another layer. Its code looks like ordinary code.
5. Said once. Every fact has one place: a packet format, a deadline, a limit,
   a constant, a rule.
6. Only real states. A value that can't happen can't be written down.
7. In the types. What a rule demands, a type checks, wherever that is
   cheaper than a convention.
8. Replayable. Time and randomness are inputs. The same inputs give the same
   outputs.
9. Measurable. The design names what it costs (wake-ups, calls, bytes,
   memory), and the node counts it without help from the layers.
10. Pay for what happens. The work for an input depends on that input.
    Nothing polls.
11. Open to change. A second handshake, a new pacing algorithm, or a new type
    of packet has one place to go.
12. Small. A mechanism earns its place when it is smaller than what it
    replaces. Two things that only look alike stay apart.

The first two always win. The rest are weighed against each other, and Small
is the one that says no most often:

- Sessions with contacts and with group members both deliver packets in
  order, but the wire gives them different schemes. They share what is the
  same. We don't force them into one implementation.
- A type that needs a page of proof to construct a value is not cheaper than
  a test. We use the types where they cost little: states, limits, roles of
  keys, what a handler can reach.
- We make work not happen before we make it fast. We only optimise what a
  measurement shows.

# Background

## What the protocol demands

We learned these from c-toxcore and hs-toxcore. They are facts about peers,
and the design has to live with them.

- A peer gives up a direct route after 8 seconds without a packet (16 for a
  group member). A node that wants to stay on UDP sends more often than that.
- The pings that keep a session alive travel in the same ordered stream as
  messages and files. A receiver that stops reading the stream loses the
  connection.
- A group data packet names its sender and not its group.
- An onion packet starts at a node over UDP or at a relay, and the two are
  built differently.
- The shared state of a group is a few signed records with versions. Peers
  don't agree on it in every order of arrival.
- File transfer uses ordered packets without positions. Anything better is a
  new protocol that both sides have to speak.

## Out of scope

Forwarding and its announce store (packet types 0x90 to 0x98), and audio in
conferences.

# Requirements

- Stay compatible with c-toxcore on the wire.
- Read and write c-toxcore save files, and the saves of single groups and
  conferences that a client keeps.
- The core must not use threads, sockets, or clocks.
- Every function on something a peer controls is total: no `partial`, no
  `panic!`.
- Derive constants from peer requirements or our own state. A constant that
  a peer enforces is marked as such, next to the format it belongs to.
- Network settings are fixed when Tox starts.
- Provide all toolchains through Nix.

# Design Ideas

## Layers and modules

A layer is a part of the node with an interface, wired to other layers by the
node. A module is a part of a layer. It is tested alone, but only its layer
uses it.

Something is a layer when two or more others use it, or when it can be left
out of a build: a node that doesn't serve others has no relay server, and a
client can do without conferences or groups. Everything else is a module. The
channel and the delivery of a session have one user and no build is without
them, so they are modules of the Session layer.

## The rule for layers

1. Every use of one layer by another is in the layer table. Nothing else
   compiles.
2. A layer uses another only through its interface: operations and events. It
   never reads its state.
3. Calls go down, events go up. Nothing goes sideways.
4. A layer manages certain things, and nobody goes around it to them. Session
   manages the sessions with contacts. Instant messaging doesn't talk to the
   overlay network about a contact.
5. A layer may sit on two layers of which one sits on the other, when it
   uses them for different things. Session finds a key through Rendezvous
   and sends packets to it through the overlay network. Rendezvous doesn't
   carry packets for others, so nothing is gone around.

We check two numbers instead of the shape of the graph: entries in an
interface that only hand something on, and rules that exist in two places.
Both should be close to zero.

## Interfaces and handlers

An interface has operations and events. An operation is called from above and
returns a result. An event is reported upwards.

```lean
structure Interface where
  Op : Type → Type
  Event : Type

inductive SessionOp : Type → Type where
  | use (key : IdentityKey) (node : Option NodeId) : SessionOp Connection
  | send (key : IdentityKey) (type : PacketType) (packet : ByteArray) :
      SessionOp (Except Refused SequenceNumber)
  | window (key : IdentityKey) : SessionOp Nat
  ...

inductive SessionEvent where
  | up (key : IdentityKey) (connection : Epoch)
  | down (key : IdentityKey) (connection : Epoch)
  | packet (key : IdentityKey) (connection : Epoch) (type : PacketType)
      (packet : ByteArray)
  | delivered (key : IdentityKey) (connection : Epoch)
      (below : SequenceNumber)
  | window (key : IdentityKey)
  | route (key : IdentityKey) (route : Option Route)
```

A handler is a program that can change the state of its layer, call the
operations of the interfaces below, and report events. Its type says which:

```lean
/-- A program that calls `below` and reports `ε`. -/
def Program (below : Interface) (ε α : Type) : Type 1

abbrev Handler (below : Interface) (ε σ : Type) := StateT σ (Program below ε)

structure Layer (above below : Interface) (σ : Type) where
  call : above.Op α → Handler below Empty σ α
  filter : below.Event → Bool
  handleEvent : below.Event → Handler below above.Event σ Unit
  handleTimer : Handler below above.Event σ Unit
  drain : Handler below above.Event σ Unit
  stop : Handler below Empty σ Unit
  latest : σ → Option Time
  earliest : σ → Option Time
  buffered : σ → Bool
  save : σ → Saved
  sizes : σ → List Size
```

- `call` answers an operation from above. Its event type is `Empty`: it
  returns a result and can't report.
- `filter` says which events from below the layer takes. The node hands it
  only those. A layer on Session takes the packet types that are its own, so
  the filter lives with the layer that owns the types, not in the node.
- `handleEvent` takes an event from below.
- `handleTimer` runs when a deadline of the layer has passed. `latest` is the
  latest time it may run, `earliest` the earliest (see Timers).
- `drain` runs when the client has opened its window and `buffered` says the
  layer holds something back for it.
- `stop` runs once when the node stops, top layer first. It may send (a
  goodbye to a peer) but reports nothing.
- `save` and `sizes` say what the layer wants stored, and how large its
  collections are. The node asks every layer directly.

A layer that sits on several others has the sum of their interfaces as
`below`. It can't call anything else, because it has no name for it.

```lean
def messaging.call : MessagingOp α → Handler Session Empty Messaging α
  | .send key text => do
    let contact ← contactOf key
    let number ← ask (SessionOp.send key .message text)
    remember contact number
    return contact.nextId
```

This is ordinary code. A layer that needs an answer calls and gets it.

What follows from the types:

- A call reports no event, so events only travel upwards. The node hands
  them from each layer to the layers on it, and nothing leads back down, so
  it is written without a loop and Lean accepts it as total. Every step
  ends.
- If a call could report, a layer that sends while it handles an event could
  cause another event, without end.

What the node adds:

- Events are handed on after the handler that reported them has returned and
  its state is stored. No layer is entered while it is in a handler.
- Events wait in a queue. The one for the lowest layer goes first, and among
  those for the same layer, the one from the lowest layer. When a layer
  receives an event, every layer below it has finished.

Rules for writing an interface:

- Anything that a layer may wait for is an event. No layer looks again later
  to see whether something changed.
- An operation that starts watching something returns how it is now.
- An operation that changes something the layer also reports by event returns
  the change. The caller reports it if it is handling an event, and returns
  it if it is answering a call, so that it reaches the client in the result.
- An event names things by keys that stay. A connection has a number that is
  new each time it opens (`Epoch`), because one key can have a second
  connection before the first is forgotten.
- The operations of the I/O layer return nothing. What the system
  decides comes back as an event.

## The step

Every handler can read two things that are fixed for a step:

- `Time`: a clock that never goes back, in microseconds. It also counts while
  the device sleeps.
- `UnixTime`: seconds. A few packets need it (the counter in our announce
  must grow across restarts).

They are different types, and so is `Duration`. A time on one clock can't be
compared with a time on the other.

Three things change as the step goes on, and belong to no layer:

- Randomness. The host gives a seed for each step, and the node counts what
  it has used so far and goes on from there. A host that gives the same seed
  twice still gets new values, so no nonce is used twice under a long-term
  key.
- The client's window: how many events it can still take.
- The keyring (see Keys).

The node takes one input: something from the system, a call from the client,
a wake-up, or the news that the client took events. It runs the handler and
hands the events upwards. Then it returns what the client and the system get.
Datagrams that arrived together are one input. They share the work for the
timers and for the client.

Flow control towards the client:

- A layer that will hand something up to the client reserves space in the
  window during the step. Some of what it hands up never reaches the client
  (a packet the layers above use themselves), so the space taken during a
  step is only a reservation.
- At the end of the step, the node charges the client's window for the events
  it really returns, no more and no fewer.
- Some events can't wait (a contact went offline). They may take the window
  below zero, and the space the client gives next fills it back first.
- When a step ran out of the space it had reserved, while the client's window
  is still open and a layer still holds something back, the node wakes at
  once to drain it.

The node is the layer table as code: which layers answer the calls of each
layer, and which receive its events. Apart from flow control towards the
client, it has no logic of its own. A disabled layer answers through its
interface (`Op.disabled`), so the node doesn't know its operations.

## Timers

A timer is due at a deadline. Each thing that waits (a contact, a relay, a
group member) says when it is due, as a function of its state:

```lean
structure Timed (below : Interface) (ε σ μ κ : Type) where
  kinds : List κ
  due : κ → μ → Option Interval
  fire : Key → κ → Handler below ε σ Unit
```

- `due` gives an interval: the earliest and the latest time. The slack
  between them lets timers share a wake-up: a ping that may go out up to 2
  seconds early shares its wake-up with others.
- The layer keeps its things in a timer queue: a map by key, with a schedule
  ordered by time. The queue brings the schedule up to date whenever a member
  changes. Nothing else writes to it.
- When the node wakes a layer, the queue fires what is due and reads the
  state again after each one. `fire` tests nothing that `due` didn't. Where
  one kind stands for several items (the unacknowledged packets of a group
  member), `due` is the earliest of them and `fire` handles those that have
  passed, by the same rule.
- `fire` works on the state of the whole layer (`σ`), not only on its member
  (`μ`).

`fire` has a law: afterwards, the deadline that fired is later than now or
gone. The framework checks this on every wake-up, in tests and at run time,
where a deadline that stays due is logged as an error. It is a candidate for
proof.

- A periodic deadline (a ping, a refresh) has slack. An expiry has none:
  it is due at its time.
- A deadline is computed from the state where it can be. A time kept in a
  field is either state in its own right (when to reconnect, when the next
  handshake may go) or a cache that the queue refreshes with its member,
  never one that a handler has to remember to change.
- A handler may make something due now. It then fires in the next wake-up,
  once.
- A deadline is a time, never a count of runs.
- When the clock jumps (a phone that slept), a queue fires each kind once
  per member, not once per interval that was missed.
- When the client took events, the node wakes the layers that hold packets
  back for it.

A send can be refused. The layer keeps the refused send pending and sends it
when the reason is gone (space in a window, or a route), which it learns from
an event. No timer tries again.

- What is pending is the least that says what to send, per peer: a flag per
  kind of update, a bounded list where the updates are about different
  things (whom to kick), or where a long reply stopped. Not a copy of each
  packet. Ten changes of our name while a window is full are one pending name,
  sent with the name as it is then.
- Pending updates go out in the order the receiver needs them: the shared
  state of a group before its moderators, those before the sanctions and the
  topic.
- The client is told the same way. A send that the client made and that was
  refused for lack of window space is followed by a window event for that
  contact.

## Keys

Long-term secret keys (node, identity, group, member) are not state of a
layer. The step has one keyring:

- It seals, opens, and signs with a key that is named by a handle. A handle
  carries the role of its key in its type. It can't be printed or compared.
- It keeps the shared key for each pair it has used, so the costly part is
  done once. The number it keeps has a limit, because strangers make us
  derive keys. The keys of a group go when we leave it.
- The node gives each layer the handles it works with when it is built. A
  group makes its keys later and hands a handle down.
- Only the save code can turn a key into bytes, and one operation that the
  host calls when it needs the identity secret. The engine never hands a
  secret out on its own, and it zeroes the reply buffers it hands to the
  host when they are freed.

Ephemeral keys (a session, a circuit, a relay connection) are state of the
layer that made them.

## The layer table

| Layer             | On                                     | Keys           |
| ----------------- | -------------------------------------- | -------------- |
| I/O               | the system                             |                |
| Overlay network   | I/O                                    | node           |
| Relay server      | I/O                                    | node           |
| Onion router      | Overlay network, Relay server          | node           |
| Rendezvous        | Overlay network                        | node, identity |
| Session           | Overlay network, Rendezvous            | node, identity |
| Instant messaging | Session                                |                |
| Conference        | Session, Instant messaging             |                |
| Group             | Overlay network, Onion router, Rendezvous, Instant messaging | group, member |
| API               | Instant messaging, Conference, Group   |                |

I/O is the only layer that talks to the outside world. Everything above it
is the pure core. The first four layers alone are a bootstrapping node.

### I/O

- Datagrams, broadcasts on the LAN, and streams. The core names its streams.
- Reports when a stream is writable, so a slow reader holds back its
  sender and not our memory.
- Reports nodes and relays to start from. The client names them at any time,
  and I/O resolves the names.

### Overlay network

The overlay network holds what we know of the network: nodes of the
distributed hash table (DHT), relays, and the routes to a peer. Its modules
are the DHT, the relay client, and routes.

It manages endpoints. An endpoint is one of our keys and the peers that we
talk to under it. Session has the endpoint of the node ID. Each group has one
for its member key, and hands the overlay network the handle of that key. A
layer acts only on its own endpoint. The relays that the node knows and is
connected to are one list for everybody: Rendezvous sends onion packets
through them, a group starts its endpoint from them, and they go into invites.

- Keeps the DHT tables alive, answers DHT requests, and discovers nodes on
  the LAN.
- Finds the address of a node ID that the node endpoint watches, and punches
  holes. Members of a group have no node ID. Their addresses come from the
  group.
- Keeps relay connections for each endpoint, and lets a relay sleep while at
  least one peer is online on it and every peer that is online on it has a
  working direct route. Peers that are not online on it don't count, and a
  relay used for circuits doesn't sleep. A sleeping relay wakes when
  circuits need it, when a peer without a direct route is assigned to it
  (also when that peer was assigned already), and when the direct route of a
  peer on it stops working. Sending never wakes a relay: a peer that keeps
  trying to connect would wake it again and again.
- The node endpoint keeps one relay awake for each peer, in case the direct
  route stops working. Both sides have to choose the same one. It's the one with
  the smallest key.
- Drops a relay that it could not connect to, or that failed again on the one
  redial it gets after it worked. A dead relay doesn't keep the place of a live
  one. While no relay works, it keeps trying up to three, at most a minute
  apart, or 8 seconds if UDP doesn't work either. After an outage they are the
  only way back, so one that never worked doesn't take the place of one that
  did. A relay that accepts our connection but sends nothing doesn't work. It
  also keeps trying a relay while a peer is on no other one.
- Reports all routes that may reach a peer. At the node endpoint, the caller
  chooses another relay when a peer doesn't answer. A group endpoint does that
  itself.
- Checks if the relays still work when a peer doesn't answer. Nobody tells us
  when our own network changes. For the same reason, it opens new connections to
  idle relays when a direct route breaks. If no relay works at all, it tries
  those of the peer again every two seconds.
- Notices when UDP stops working, because all close nodes are silent. A contact
  that only talks through a relay probably has a new address.
- Asks eight nodes at most every 8 seconds while all of them are silent. The
  client named four of them. The others come from the routing table, because the
  first four can be gone. Once a minute is enough if a relay works, because our
  contacts are online then.
- Asks one of the nodes that the client named from time to time. The nodes that
  we know can be cut off from all others together with us.
- Lets a group endpoint listen on a relay that sleeps. A member who can't be
  reached directly comes back into the group there. The group does this for 30
  seconds after a ping shows that somebody is missing, or when a contact asks.
- Reports each arriving packet with its route: an address, a relay and the key
  that the relay names, or a relay that passed it out of band. A packet from a
  relay belongs to the endpoint of that relay connection. A datagram goes by
  its type to the layer that owns the type, and that layer finds the peer. For
  a session packet the overlay network adds the peer that it believes is at
  the address. That is a guess until the caller has authenticated the packet.
- Sends to a peer by the rule for routes, which lives here and nowhere else.
  The caller says what the packet is for (setting up a connection, or data).
  The result says which routes took the packet.
  - A direct address that works takes all data.
  - An address that hasn't worked lately gets only probes, at most one per
    interval. Everything else goes through a relay, or is not sent. When
    the next probe may go and a packet waits for it, the endpoint reports
    that the peer is writable again.
  - A group endpoint asks the caller to knock instead of probing with data (see
    `doc/differences.md`). It only does both if it knows no relay of the member.
  - Packets that set up a connection follow the rule of the endpoint. The node
    endpoint sends them to the direct address and, while that doesn't work,
    through a relay too. A group endpoint sends each attempt one way, direct
    and relay in turn, also while direct works: old c-toxcore drops a group
    connection when the same handshake arrives twice.
  - An endpoint has parameters: how long a direct address counts as working,
    how often and with what size of packet to probe it (the node endpoint only
    small packets, a group endpoint any), whether setup packets alternate, and
    whether the caller knocks.
- The caller says which route it could authenticate. That counts as a packet
  received on that route. An address that came from anywhere else (the DHT, a
  contact, a group announce) never replaces one that works. If none works, we
  try the one that we heard of last.
- Sends on a route that the caller names: a reply the way a packet came, or
  a first packet through one relay.
- Reports when the route to a peer changes, when our address as others see
  it changes, when our relays change, when we know a node beyond the LAN or
  none any more, and when we know enough nodes for a circuit. A change
  made while answering a call can't be reported then (a call reports
  nothing), so the overlay network marks it and reports it on the next
  wake-up, which it makes due at once.
- Has one interface per kind of caller: the node endpoint, the endpoints of
  groups, and the network as a whole. A caller can name only its own endpoint.
- Offers what Rendezvous needs: nodes near a key and random nodes, a packet
  to a node, a question to a node about a key, a packet passed along the DHT
  to a key, and onion packets through a relay.
- Offers what the onion router needs: a datagram to any address, and nodes
  near a key.
- Offers groups the addresses of nodes in our own network.
- Counts what only it can see: packets inside relay connections, by type.

### Relay server and Onion router

These serve other nodes. The relay server carries packets between its
clients. The onion router forwards onion packets and stores announces. Onion
packets from clients of our relay server reach it from that layer.

### Rendezvous

Rendezvous is the onion client. It hides who looks for whom.

- Builds circuits, and chooses whether a circuit starts at a node or at a
  relay. The overlay network tells it what it can reach.
- Knows which nodes work, and looks for a circuit with as few others as
  possible. If nobody answers for some time, all nodes have to answer again.
- Announces our keys at the nodes close to them.
- Finds where another key is announced and sends it small data.
- Announces and finds the members of a group.
- Reports whether we are connected to the network: an answer to an announce
  in the last minute.

### Session

A session is a connection with a peer, by its identity key: a contact, or a
member of a conference.

- Finds the node ID and relays of the identity key through Rendezvous, and
  tells them ours. A user can also give the node ID, as a conference does
  for its members. When the node ID of a peer changes, Session moves it in
  the endpoint.
- A node ID belongs to one peer. A claim that nobody proved (an announce,
  a contact, a conference) never takes a key that another peer holds. Only a
  verified handshake does, because getting the cookie for it needs the
  secret of that node ID.
- Reports a connection as up with a route that is always known: the current
  one, or else the one the confirming packet came by, directly or through a
  relay. Starting to use a peer returns the same. Later the current route
  can be unknown for a while, and route events say so.
- Holds the session (see below), keeps it alive, and shares relays.
- Finds another route when the current one stops working. We only notice that the
  peer is silent, and then ask on all routes. We take a relay if the peer
  answers there, and the current route stays silent. A direct packet always
  brings us back to the direct route. Without any route, we keep looking for one
  as long as a packet waits.
- Takes the closest relay. While we use one, we send the peer a cookie request
  through each relay that connects us, and again every 2 minutes. The peer
  answers at once. We change if that saves at least a quarter of the time and 20
  milliseconds. When the peer is silent, we ask on all relays as well. An answer
  through our own one shows that the peer only needs longer.
- Confirms each reliable packet on the route it came by. The peer may not hear us
  on the current one.
- Counts who uses a connection. A contact who is also in a conference has one.
- Carries packets by type. Each layer above takes the types that are its own.
- Tells the node ID of a connection, and our own public keys.
- Sends small data to a key that has no connection yet (a contact request),
  and reports when that has become possible.
- Holds back what the client's window has no space for. Reliable packets stay
  in the session buffer and are handed up when there is space. Unreliable
  packets are dropped. Packets are always read, because they carry the pings.
- Reports our own connection to the network: Rendezvous is announced, and
  the overlay network knows a node beyond the LAN. Instant messaging hands
  this on to the API layer.

A session is a small stack of its own:

- At the bottom, the secure channel: the handshake and the sealing of
  packets. It gives secret packets to one key that may be lost, repeated, or
  out of order. It is a sum type with one case per handshake: the old
  handshake and Noise (see Extensions). Unreliable packets use the channel and
  nothing above it. When the peer's session key changes before the session
  is confirmed, the channel takes the new key and keeps counting its nonces,
  so going back to an earlier key never repeats a nonce.
- On the channel, reliable delivery: sequence numbers, the sliding windows,
  and what the wire says about missing packets (selective repeat). It turns
  the channel into an ordered stream. Reliable packets go through it.
- Beside delivery, on the same channel, there is room for another way to
  carry data: the transport for bulk data (see Extensions).
- Congestion control decides how much of the stream may be in flight, and
  pacing how fast to send it. The wire doesn't see either. We use one algorithm
  for both, which is part of the Tox specification. It measures how fast packets
  arrive, because a lost packet doesn't always mean that the line is full.

```lean
namespace Pacing
def depart (p : Pacing) (now : Time) (flight : Flight) : Departure × Pacing
def onReport (p : Pacing) (now : Time) (report : Report) : Pacing
def onRouteChanged (p : Pacing) (now : Time) : Pacing
def silent (p : Pacing) (now : Time) (flight : Flight) : Pacing
def refill (p : Pacing) (now : Time) (load : Load) (flight : Flight) : Pacing
def room (p : Pacing) (flight : Flight) : Nat
def credit (p : Pacing) : Nat
def resendAfter (p : Pacing) (again : Bool) : Duration
def due (p : Pacing) (flight : Flight) (hasUnsent : Bool) : Option Time
```

  - Delivery keeps the `Departure` of each packet. It returns it in a `Report`
    when the packet has arrived.
  - `credit` is how many lost packets may go again now, which is not the same as
    how many new ones (`room`).
  - Pacing measures from the times it is given, not with a timer. Its `due` is
    for sending and for a peer that has been silent for too long.
  - Delivery asks the peer for what is missing while any of our packets is
    unacknowledged, so a lost last packet is repaired on a relay too.

One thing on the wire ties the two together: every data packet, reliable or
not, carries the sequence numbers that acknowledge the stream. The channel
leaves room for them, and delivery fills them in.

Reliable packets have two classes: those that must not wait behind a file
(pings, messages), and those that are paced. A share of the window is kept
for the first.

### Instant messaging, Conference, Group, API

- Instant messaging: the contact list, contact requests, names and
  presence, messages with read receipts, file transfer, and custom packets.
  It manages contacts: a contact is online when the session is up and the
  contact has said so. It carries packets of other types to and from
  contacts that are online, for the layers above.
- Conference: floods messages over peers and drops what it has seen. It has
  sessions of its own, also with keys that are not contacts. It takes an
  invite only from a contact that is online, which instant messaging knows.
- Group: members, their roles, the shared state, sync, and messages. Its
  session with a member (handshake, delivery, key rotation) is a module. It
  uses the overlay network for its members. It reaches contacts only through
  instant messaging: invites, the contacts that are online, and the address
  of a contact. While the client's window is closed, it drops data packets,
  and the sender sends them again.
- API: what the client calls. Its interface is the client part of the
  interfaces of the three layers below it, put together, not written out
  again. The parts that only layers use (a contact's address, packets for
  groups) are separate in those interfaces, so the API leaves them out by
  type. It adds one thing: our name goes to instant messaging and to
  conferences. The profile (name, status, nospam) stays in instant
  messaging, which sends it to contacts; a copy in the API would be state
  kept twice.

## State

A thing that moves through states is an inductive type with one case per
state. Each case holds what exists in that state.

```lean
inductive Session where
  | requesting (cookie : CookieRequest)
  | offered (handshake : Sent Handshake)
  | unconfirmed (keys : SessionKeys)
  | established (keys : SessionKeys) (delivery : Delivery) (pacing : Pacing)
```

- A function that only makes sense in one state takes the contents of that
  case, not the session.
- A time that may not exist is `Option Time`, not time 0.
- Every collection that a peer can fill is bounded: a list or a map with a
  limit, or a window of fixed size. Putting something in returns what didn't
  fit, so the caller has to say what happens to it.
- Limits count elements. Where bytes matter (a session window is tens of
  megabytes when full), the layer says so in `sizes`.

## Formats

A format is a value that holds the encoder and the decoder, built from a few
combinators. This is `Codec`. Each layer describes the formats of its
own packets, and the layers below carry them as bytes. Sealed contents are
bytes to a format. Opening them is a step of its own.

Formats come in two types: those that know where they end, and those that
read to the end of the packet. Only the first can be followed by another, and
the combinators say so in their types.

Each combinator has a law: reading what was written returns it. The law is
proved once per combinator, so every format built from them has the
property.

## Delivery

Delivery has a specification that doesn't mention windows or packets:

```lean
/-- What the receiver has handed up is the beginning of what the sender was
given. -/
def Delivers (given handed : List α) : Prop := handed <+: given
```

Sessions with contacts and with group members each have a scheme of their
own for it. Their tests run both ends against a network that loses, repeats,
and reorders, and check this statement after every packet. The proofs are the
same statement about the code.

## Crypto

- Keys carry their role in the type.
- Callers don't make nonces. Sealing draws one, or counts one, and returns it
  or the next state with the packet. A counter nonce moves on before the
  packet is sent, whether or not the send works.
- Two constructions use one random nonce under several keys, as the wire
  demands: the hops of an onion packet, and the two boxes of onion data.
  Each is one function of this module.
- A cookie proves that we made something a short time ago, without storing
  it.

The types make a wrong use hard to write. They don't make it impossible:
nothing stops a caller from using an old state again.

The core doesn't name libsodium. It takes the primitives as a parameter: an
interface with sealing, opening, key agreement, signing, hashing, and
authentication tags. The operations and their laws are separate, so the
engine doesn't import the laws.

- libsodium is the instance for running. The laws that our own code relies
  on (opening what was sealed returns it, both sides derive the same shared
  key, a signature verifies under its key) are axioms about it in one file.
  That it is secure, we trust and don't prove.
- A cheap instance that doesn't encrypt is enough for fast tests.

Neither carries a security proof. That needs a symbolic model, where a sealed
value is a term that only its key opens. Such a term is not 32 or 64 bytes,
and our formats and interfaces carry bytes: they cut packets at fixed places,
the DHT compares keys bit by bit, and a nonce is counted up. There are two
ways out:

- What goes on the wire becomes a parameter too. Formats and interfaces are
  written against a small interface for bytes (join, cut at a length,
  compare), and what the code does with the bits of a key, a nonce, or a
  hash becomes a named operation of the primitives. With `ByteArray` this is
  the code that runs. With symbolic terms it is the same code, and the proofs
  are about it.
- The core keeps `ByteArray`, and the proofs are about a symbolic model that
  we write beside it and keep close to it by hand.

We take the first. A proof about a model that drifts from the code is worth
little. The state machines, timers, and interfaces don't change with it.
What changes is the type that formats read and write, and about a dozen places
that look inside a key or a hash (the distance in the DHT, counting a nonce
up, checksums).

This is how DY* does it for F*. The proof library has a symbolic model of
its own, with the bytes, the primitives, and what an attacker can derive.
The engine doesn't import it.

## Security goals

These are the statements we want to prove in the end. They are here so that
the interfaces are written to state them.

- Authentic: when the client is told of a message from a contact, the holder
  of that contact's identity key sent it to us. With the old handshake this
  also needs our own identity key to be safe.
- Once: no reliable message is reported twice, and none that was sent in an
  earlier connection.
- Secret: nobody without one of the two identity keys learns a message that
  he didn't know before.
- Forward secret: a long-term key that leaks later doesn't open a session
  that has ended. The old handshake should give this already, because the
  session key comes from keys that are made for the session. What Noise adds
  is that somebody who has our key can't pose as a contact to us, and that
  each direction has its own key.
- Bounded: no sequence of packets makes our state pass its limits or a step
  run without end. This one is about the real code, with any primitives.
  The limits grow with what a peer has proved: a group member that hasn't
  finished its handshake may have a few packets waiting and no fragments,
  one that hasn't been confirmed a few more, and only a confirmed member the
  full window.
- For groups: a role or a sanction that a member holds was signed by someone
  who was allowed to give it at that time.

Each of these is a statement about every run: for all nodes, all orders of
delivery, and an attacker who reads, drops, repeats, and makes every packet
that can be made from what he knows, and who may learn a key at some point.
The pure step fits this. An input is whatever the attacker chooses to
deliver, and a run is a list of inputs.

One goal is of another kind:

- Hidden: a node on a circuit doesn't learn both who asks and for whom.
  This is about an attacker who holds one node of the circuit, not the whole
  network, and it compares two runs that he should not be able to tell
  apart. It is the hardest of the goals and comes last.

What the proofs need besides the layers:

- The symbolic instance of the primitives, with what an attacker can derive.
- A Dolev–Yao model: several nodes, the attacker, and a network that
  delivers what he chooses. This is a few definitions on top of the step.
- A statement on each interface of what its events promise: "up" for a key
  means that a handshake with that key has finished, and says which handshake.
  A packet that is handed up was sent by the other side in this connection.
  The top statements follow from these, layer by layer.
- A rule for keys that several layers use. The identity key seals contact
  data in Rendezvous and handshakes in Session. No packet of one use may pass
  for a packet of another, and that has to be shown for every such key.

Some statements are false for the protocol as it is. Those are findings, and
the reason for the extensions. One is known: the identity key seals both
handshakes and contact requests, and the client chooses the message of a
contact request, so such a request can open as a handshake. The rule for
keys fails there.

## Commands and events

The client calls the operations of the API layer and gets its events.

- An operation returns its result. Adding a contact returns an error or
  nothing. Sending a message returns an error or its ID.
- Contacts, groups, and members are named by their keys. Where the wire has
  numbers (files, conference members), they stay inside the layer.
- Text from peers is bytes.
- The interfaces have a version. A client and an engine that were built apart
  agree on it at start.
- Towards C, the engine is a few functions for its life (start, stop) and
  one for a step: an encoded input in, the encoded outputs out.
- Calls (audio and video) stay a library on top. They use packet types of
  their own, which Session carries like any other.

## Start, save, stop

- Start: options for the core (UDP or not, IPv6, local peer discovery, serving
  as a relay or an onion router, the handshake mode) and a profile or none.
  Ports and a proxy are options of I/O, which owns the sockets.
- Save: every layer returns the state to store, and gets it back at start. The
  node puts the parts together. c-toxcore save files, and the saves of single
  groups and conferences that a client keeps, are read and written by converters
  at the edge. We add our own sections for everything else. c-toxcore skips
  them.
- Stop is not leaving. Sessions are closed, conferences and groups are told
  that we go offline, and I/O flushes its streams. Nothing waits for
  an answer.

## Extensions

What a c-toxcore peer doesn't understand is an extension. A node offers it,
uses it when the peer accepts, and falls back when not. How two nodes tell
each other what they understand is one mechanism, in the channel at the
bottom of a session, and every extension uses it. It has to be safe against
somebody who removes the offer. Two extensions are planned:

- The Noise handshake. Falling back to the old one when a peer doesn't
  answer lets an attacker force the old one by dropping packets. A user can
  ask for Noise only.
- A transport for bulk data over unreliable packets that controls its rate
  and leaves repair to its user. It sits beside instant messaging. File
  transfer falls back to the reliable packets of c-toxcore.

Others that the design should not stand in the way of:

- A handshake that also uses a post-quantum key exchange. It is one more
  case of the handshake, and one more primitive.
- Messages for a contact who is offline, kept by other nodes. That is a layer
  beside instant messaging, and one that serves others beside the onion
  router.
- Other networks under the I/O layer, such as Tor or I2P. A route then
  has more kinds of address than the wire formats of today can name.

## Logs and traces

- A log line is an output like any other.
- A trace is the list of inputs of a run with their times and randomness.
  Playing it again gives the same outputs. Traces are for tests and for
  simulated networks. A trace holds secret keys and every message in the
  clear, so it is never something a user sends us.

## Input and output

The I/O layer owns the sockets and the clocks. It runs the event loop,
turns what arrives into inputs, sleeps until the next deadline, and carries
out what the core asks. It uses `Std.Async` on the libuv loop that the Lean
runtime already links.

## Metrics

The node counts, without code in the layers:

- Calls and events between each pair of layers.
- Wake-ups per layer.

Each layer lists its collections that a peer can fill, with size and limit.
The I/O layer counts datagrams and bytes by packet type. The overlay
network and Rendezvous count what travels inside relay connections and onion
packets. I/O measures the time per step. Tests check the sizes against
the limits.

What we expect, to be turned into tests with numbers from measurement:

- A node at rest wakes up for the deadlines that its layers list and for
  nothing else. With a contact on UDP that is a packet every 2 seconds,
  because of the 8 seconds above. Slack lets many contacts share those
  wake-ups.
- The calls for one packet depend on the chat it belongs to and on the
  watched keys it is close to, not on the number of contacts.
- No size passes its limit.

To compare pacing algorithms we need a simulated network with profiles: delay
and jitter for a LAN, a WAN, and a mobile network, a limit on throughput, and
loss that is random, in bursts, or by position. We compare by throughput, by
delay, and by what is sent twice.

## Tests

- Each layer is tested alone. Its calls are answered by a few lines that
  stand in for the layers below.
- Each module with a specification (delivery, formats, timers) is tested
  against it.
- Interop tests against our c-toxcore branch in toktok-stack.
- We make the packets of c-toxcore's own functions again, from the same keys and
  random bytes, and compare the bytes. A test between two of our nodes can't
  notice a wrong packet number, because both have the same mistake.
- The security audit of c-toxcore (`docs/security-audit.md` there) is a
  checklist. Each of its findings gets a test here that shows we don't have
  it, or a line that says why we do (the protocol demands it) and which
  extension removes it.
- Through the engine interface: the laws in hs-tox, which run generated
  scripts on a few nodes in a simulated network with faults.
- The node is tested as a whole for what no layer sees alone: the client's
  window on every step and call, the order of events by layer, and jumps of
  the clock.
- Random scripts run on whole nodes, on groups, on conferences, and on file
  transfers. The network loses, repeats, delays, and reorders packets, and
  devices sleep, lose their network, and crash. All users must agree in the
  end. A test takes the number of scripts and the first seed as arguments, so we
  can run many more than Bazel does.
- A node must connect again after an outage of any length. The client doesn't
  help.
- Contacts, relays, and strangers in the DHT send broken packets with correct
  encryption. No other contact may notice.
- The layer rule is tested by a build that must fail: a module that imports
  something it didn't declare.
- A test that shows a bug is named after the finding it shows, and stays.

## Proofs

The proofs live in a separate library that the engine never imports.

By construction, with no proof to write:

- Every step ends.
- A layer calls only the layers it sits on.
- A call reports no event.
- A state holds only what exists in it.
- A collection holds no more than its limit.

Candidates for theorems about the code:

- Formats: the law of each combinator.
- Delivery: both schemes meet `Delivers`.
- Timers: the law for `fire`.
- Crypto: no channel seals two packets with the same counter nonce.

Then the security goals, on the symbolic instance.

Not a candidate: that the members of a group agree on its state whatever the
order of arrival. The protocol doesn't give that.

## What we tried

A sketch of six layers ran two nodes through a scenario: add a contact, set up
the session through a relay, come online, send a message and get its receipt,
change to a direct route, lose the network. It stood in for crypto, the DHT,
and pacing, so it tested the shape and not the protocol.

- With channel and delivery as a layer of their own, a third of their
  interface and the Session layer's only handed on what the overlay network
  knows. This is why they are modules.
- An earlier version had layers that only passed messages, without results.
  A send that can fail then needs a tag and an answer that comes later, and
  two layers that read the same window both use it. We dropped it.

The sketch predates endpoints and the session as a module.

# Alternatives Considered

- Doing nothing: each finding is fixed where it shows, and the structure
  that allowed it stays.
- Fixing the code we have, layer by layer: `Node` and the session are the
  parts that have to change most, and everything else hangs on them.
- Tiers, where a part sees only the tier below: parts of one tier that need
  each other then get there through the wiring, and the dependency no longer
  shows.
- Layers that own the layer below: a layer below two others has no single
  owner.
- Handlers written against a type class per interface: the same reach, but a
  test needs an instance to answer the calls. Now it passes a function.
- Programs as data: proofs can take them apart. But each call then builds
  objects for the next steps. We used this at first, and it was a quarter of
  the work for a packet.
- Timers that a layer sets and cancels by hand: the condition tends to be
  written a second time where the job runs.
- One channel layer for contacts and groups: the handshakes, numbering,
  acknowledgements, and repair all differ on the wire.
- A format as data, with one proof for all formats: real packets need more
  kinds of part than a closed list holds comfortably. A proof per combinator
  does the same work.
- Holding back a slow client's packets per chat until the sender slows down:
  the pings that keep the session alive wait in the same queue.
- LeanDY or DyLean for the symbolic model: LeanDY needs Mathlib and is LGPL,
  and DyLean needs a newer Lean than ours.

# Open Questions

- Is anything fixed besides the wire protocol and the save files?
- Where does the time go when a node joins a group? We need a profile before
  we design for speed.
- Do the proofs need Mathlib, or is `Std` with Batteries and Aesop enough? We
  will decide per proof.
- Android tags the top byte of heap pointers for apps targeting API 30+. The
  Lean runtime stores the deletion list in 48 bits of the object header,
  which drops the tag (Lean issue #13113). We will find out whether this is a
  problem when we run on a phone:
  - If it crashes, patch the runtime to keep full pointers on Android, like
    kotlean, and send the fix upstream to Lean.
  - Avoid the manifest opt-out (`allowNativeHeapPointerTagging`), because it
    disables this protection for the whole app.
