# lean-toxcore progress

This tracks where the code stands against `doc/design.md`, which describes the
end goal. Updated 2026-12-22, against the working tree on top of e8aae03.
`doc/status.md` holds a detailed audit of the same code; rows taken from it say
so.

## Stages

| Stage | State | Notes |
| --- | --- | --- |
| 1. Framework, and the cookie and handshake experiment | Done | |
| 2. Layers, each tested alone | Done | All layers of the layer table exist. |
| 3. Engine for clients, tested with the hs-tox laws | Done | Clean v1 engine with typed errors (75 opcodes); lean-toxcore keeps every law, alone and with hs-toxcore. |
| 4. Proofs | Partly done | See Proofs. |

## Names

The design and the code use the most standard word for each thing, checked
against Wikipedia's article titles and redirects, or against the source that
defines the term. The rows cover the words of the design and the declared
names in `Tox/`.

| Old name | Name now | Evidence | State |
| --- | --- | --- | --- |
| `Kit` | framework (`Framework`) | Software framework | Done |
| `Face` | interface (`Interface`) | Interface (computing) | Done |
| `Link`, `Shell` | I/O (`Io`) | Input/output: "the communication between … a computer and the outside world". "Transport layer" is the layer that gives reliable, ordered delivery, which is Session's job; "shell" means a command interpreter. | Done |
| `Overlay` | overlay network (`Overlay`) | Overlay network | Done |
| `Peer` (the layer) | Session (`Session`) | Session (computer networking); a peer is the other side | Done |
| `Messenger` | instant messaging (`Messaging`) | Instant messaging | Done |
| `Account` | API (`Api`) | API | Done |
| friend | contact | "Friend list" redirects to Contact list | Done. The test app keeps `--friend` and `FRIEND_*`, which the interop scripts share with the C test peer. |
| frozen conference member | offline (presence) | Presence information | Done |
| `OnionRelay` | onion router (`OnionRouter`) | "Onion router" redirects to Onion routing | Done |
| onion path | circuit | Onion routing says circuit | Done |
| DHT key, node key | node ID (`nodeId`, key role `.node`) | Kademlia says node ID | Done |
| pool | endpoint | Communication endpoint; "connection pool" means something else | Done |
| client room | client's window (`clientWindow`) | Flow control (data); HTTP/2's flow-control window | Done |
| room debt | negative window (`clientWindow` below zero, one signed number) | RFC 9113 §6.9.2: "negative flow-control window" | Done |
| owed send | pending send (`PendingSends`) | plain English | Done |
| relay tied to a peer | relay assigned to a peer | plain English | Done |
| relay link, relay stream | relay connection (`RelayConnection`) | one word for one thing | Done |
| timer `Window` | interval, with slack (`Interval`) | no source for the new words; "window" already means the sliding and the flow-control window | Done |
| `Family` | timer queue (`TimerQueue`) | weak: Priority queue is the data structure, not the name | Done |
| phase | state | Finite-state machine | Done. A contact's internal state is `ContactStateData`, beside the public `ContactState`. |
| packet kind | packet type (`PacketType`, and `type` for fields and parameters that hold one) | no source; everyday usage | Done. Timer, entry and file kinds stay kinds (the Tox API calls a file's kind a kind). |
| packet number, message number | sequence number (`sendSequence`, `messageSequence`) | Transmission Control Protocol | Done |
| group link | reliable delivery to a member (`Group.Delivery`) | Reliability (computer networking); the link was the delivery state of the session with a member | Done |
| conference link | session with a conference peer (`PeerSession`) | Session (computer networking) | Done |
| Session's `FriendLink` | peer entry (`PeerEntry`) | plain English | Done |
| measures | metrics | Observability (software): metrics, logs and traces | Done |
| model of the world | Dolev–Yao model | Dolev–Yao model | Done |
| `Capped` | bounded collection (`BoundedArray`, `BoundedMap`) | no source; everyday usage | Done |
| kill (session, DHT node, conference member, file) | close, expire, leave, cancel | plain English; the Tox API cancels a file | Done |
| LAN discovery | local peer discovery | Local Peer Discovery (BitTorrent BEP-14) | Done |
| `Layer.heard`, `Layer.woke`, `Layer.wants` | `handleEvent`, `handleTimer`, `filter` | Event (computing): event handler | Done. The node's input `woke` is `wakeUp`. |
| `Layer.wake`, `Layer.early`, `Layer.waiting` | `latest`, `earliest`, `buffered` | `latest` and `earliest` are the layer's interval; "pending" already names refused sends, so a layer that holds events back for the client has them buffered | Done |
| pacing `moved`, `resendBudget` | `onRouteChanged`, `credit` | the names of the Tox specification | Done |
| `Prog` | `Program` | no abbreviation | Done |
| lossless, lossy packets | reliable, unreliable packets | Reliability (computer networking); "lossless" and "lossy" appear in neither the TCP nor the UDP article | Done |
| short-lived keys | ephemeral keys | Ephemeral key | Done |
| counted nonce, drawn nonce | counter nonce, random nonce (`CounterSender`, `randomNonce`) | plain English | Done |
| relay route, route ID, routing request | connection, connection ID, connection request (`peerConnections`, `connectPeer`, `maxConnectionIds`) | the relay protocol's connection ID, as RFC 9000 §5.1 uses the word; "route" is a direct or relay path, and `StreamId` an I/O stream | Done |
| close list | routing table, of k-buckets (`routingTable`) | Kademlia: routing tables have "a list for each bit of the node ID", called k-buckets | Done |
| announce `pingId` | cookie | It proves that we made it a short time ago (c-toxcore's `generate_timed_auth`), which is what the design calls a cookie | Done |
| onion `sendback` | transaction ID (`transactionId`) | BEP 5: "generated by the querying node and is echoed in the response" | Done |
| relay server `Greeting`, welcome | handshaking, handshake response | Handshake (computing) | Done |
| relay server guest | client (`ClientState`) | Client–server model | Done |
| `RateBucket` | `TokenBucket` | Token bucket | Done before the renames: the code has one. |
| cookie query, cookie answer | cookie request and response contents (`CookieRequestContents`) | the plaintexts of the request and response, named like `HandshakeContents` | Done |
| `Assoc` | address entry (`AddressEntry`) | no source; one address of a node and its times | Done |
| `streamRoom`, `LinkAcc` | `streamWritable`, `IoState` | the I/O layer reports when a stream is writable | Done |
| overlay `nodePeerRoom`, `groupPeerRoom` | `nodePeerWritable`, `groupPeerWritable` | the overlay has no window: the event says a peer can be sent to again, like `streamWritable` | Done |
| key role `link` | `relaySession` | the ephemeral key of one relay connection; a relay's own key has the role `node` | Done |
| group key pair `enc`, `sig` | `encryption`, `signing` | the two public keys of a member or group, named by what they do; `sig` usually means a signature | Done |
| a duration named `interval` beside the `Interval` type | `period` | "interval" stays for the range between two times and for constants such as `pingInterval` (a keepalive interval) | Done |
| `parseEndpoint` (host:port:key) | `parseNodeInfo` | "endpoint" keeps one meaning | Done |
| `est`, `frag`, `conf`, `conn`, `req`, `resp`, `rem`, `prev`, `enc`, `opt`, `num`, `ret`, `val`, `acc` in declared names | the words spelled out | Abbreviations that networking and crypto code doesn't share. Standard ones stay (`addr`, `recv`, `len`, `ctx`, `cfg`, `seq`, `sig`, `ack`, `rtt`, `pps`, `oob`, `aead`, units such as `ms`), and so do Lean's conventions (`mk`, `inst`, `ext`, `decEq`, `cmp`, `idx`) and the Noise specification's `ck`. Short local variables keep their names. | Done |

Kept, decided on 2026-12-22:

- Conference and group: both are online chats, and only Tox tells the two
  kinds apart, so the design keeps Tox's terms. Nospam stays too.
- A relay that sleeps and wakes: no standard word was found, and sleep mode
  is the everyday sense.
- Laws: the standard word in functional programming for an equation that
  every implementation must satisfy (format round trips, the fire law, the
  hs-tox laws).

## Behaviour

| Item | State | Notes |
| --- | --- | --- |
| Route rule: probes to an unconfirmed address, setup packets per endpoint | Done | |
| Only an authenticated address replaces one that works | Done | |
| Relay sleep and wake | Done | |
| Flow control towards the client, with a negative window and drain | Done | |
| Pending sends | Done | `doc/status.md`: Conference keeps per-session `PendingSends.announces`; Group tracks `PendingSends` and `syncPeerCursor`. |
| A node ID changes only on a verified handshake | Done | |
| Secret leaves the engine only when the host asks | Done | Also in hs-tox. |
| Secret copies inside Lean and in the host zeroed | Not done | Only the reply buffers are zeroed. |
| A caller can name only its own endpoint | Partly done | The endpoints of groups share one type, so one group could name another's. |
| API composes the client interfaces of the layers below | Done | |
| Our own group announce kept in our announce store | Done | `Group` sits on `OnionRouter` and calls `OnionRouter.Op.setOwnGroup` directly. Our own announce stays pinned, never expires while the group is open, and is cleared on leave or switch to closed. |
| Noise handshake | Done | `0x1c` (v1) in `classic`, `preferNoise` (default), and `noiseOnly` modes; checked against `noise-c-basic.txt`, `hs-toxcore`, and live `c-toxcore` (UDP, TCP relay, and C-initiated simultaneous open). |
| Extension negotiation | Not done | |
| Bulk transport | Not done | |
| Traces | Partly done | `Tox/Node/Trace.lean` records and replays `start`, `step`, and `stop`; it omits `Node.call`. |
| Time per step measured by I/O | Partly done | `Client.stepTiming` times `node.step` (not `node.call`); `Lean.hs` uses `Tox.Application.Lanes`. |

## Proofs

| Item | State | Notes |
| --- | --- | --- |
| A channel never seals two packets with the same nonce | Done | Also when the peer's key changes and changes back. |
| Handshake authenticity | Partly done | For one call, about the handlers Session runs. `HandshakePolicy` is proved for cookie senders and requests, `Channel.seal` (classic and Noise), `NoiseIk` senders, and unconfirmed replies; `NoiseIk` authenticity and multi-step runs stay open. |
| The rule for keys shared by layers | Done as a finding | A contact request can open as a handshake. |
| Cookie reflection | Partly done | Shown on a small model of c-toxcore's handshake. |
| Group data packet reflection | Partly done | `Proof/Laws.lean` proves `SharedKey.openUntaggedRaw` rejects reflected packets from `SharedKey.sealTaggedRaw`; `Proof/Handshake.lean` proves random peer nonces and other tag keys are never falsely rejected in the symbolic model. Not yet lifted through `Group/Send.lean` and `Group/Chat.lean`. |
| Dolev–Yao model, goals about runs | Not done | |
| Proofs use only Lean's axioms and the stated libsodium laws | Done | Checked by a test. |
| Format laws, one per combinator | Done | `Proof/Codec.lean` proves all 29 combinators, 3 runners, `decodePrefix`, and 7 `Wire` instances. |
| `Delivers` for both delivery schemes | Done in tests | The tests of sessions with contacts and with group members check it after every packet. No proof yet. |

## Tests

| Item | State | Notes |
| --- | --- | --- |
| Layers tested alone | Done | |
| Node tested as a whole | Done | |
| Random scripts for nodes, groups, conferences, and file transfers | Done | `node_script_test`, `group_script_test`, `conference_script_test`, and `transfer_test` run a few seeds. Pass the number of runs and the first seed to run more. |
| Outages, suspended devices, restarts, and changing networks | Done | `outage_test`, `meet_test`, `reunion_test`, `route_test`, `node_script_test`, `group_restart_test`, `conference_return_test`, and `conference_recall_test` |
| Hostile contacts, relays, and DHT nodes | Done | `hostile_test` |
| Client on real sockets | Done | `client_test` covers the profile file and joining the network again. |
| A build that must fail on an undeclared import | Done | |
| hs-tox laws | Done | Laws for direct routes, route changes, restarts and group rejoins added. hs-toxcore breaks two (route changes, group rejoin); they are marked as its gaps. The simulated group law now passes for lean-toxcore (12 examples in `//hs-tox/lean:laws`, plus all 10 simulated laws on seed 37507134 and the group law on seeds 1, 42 and 12345) after fixing peer-list sync lockstep against the 3 s limit and adding a 60 s `introduced` cache for M2. |
| Bytes compared with c-toxcore | Done | `toxcore_test` makes 37 packets of c-toxcore's own functions again and compares all packet numbers. Noise IK checks `noise-c-basic.txt`, and 26 C interop tests run full nodes (including `classic`, `noise-only`, `noise-only-tcp`, and `noise-only-c-init`). |
| c-toxcore security audit as a checklist | Done | `doc/security-audit.md` maps all 45 items. |
| Android build of the new engine | Done | Earlier `htox-20261222.apk` ran on a phone with `hs-toxav`. Rebuilt and signed `htox-20261222-2.apk` (v2/v3 verified, 16 KB ELF `PT_LOAD` alignment); not yet phone-tested. |

## Size

The code is more than twice the size of the code before this design: 23,000
code lines in `Tox/` against 9,700, not counting comments and blank lines, plus
the proofs. Most of the growth is structure and new behaviour.

| Item | State | Notes |
| --- | --- | --- |
| Cuts that lose no behaviour, 1,400 lines | Done | Duplicated helpers and records, dead code, options that nobody set, one fire-law check instead of nine. |
| Lighter timer pattern in the framework | Not done | Timer queues cost about twice the old tick code. |
| Extension points built only when the second case arrives | Not done | Three variants of each cookie operation. |
