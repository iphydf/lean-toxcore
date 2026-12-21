# lean-toxcore implementation status

Date: 2026-12-22. Base commits: `lean-toxcore` at `f410485` (plus local
working-tree edits) and `hs-tox` at `922e463` (plus local working-tree edits).

This document records the audit and follow-up passes on `lean-toxcore`, `Proof/`,
and `hs-tox` against `doc/design.md`, `c-toxcore/toxcore`, and `hs-toxcore`. It
tracks completed, partial, and unfinished items, along with earlier claims that
overstated progress. It also records line counts since `d50f475`, verification
results, and `doc/design.md` lines that still need updates.

## Earlier claims that were overstated or incomplete

On Noise, the initial rewrite summary did not claim Noise worked. It said
`lean-toxcore` implemented stages 1 to 3 of `doc/design.md` and listed Noise,
bulk lossy transport, AIMD/CUBIC/BBR, forwarding 0x90 to 0x98, and conference
audio as deferred. Commit `d50f475` had no Noise either, and `doc/design.md`
listed Noise as a planned extension. Even so, several earlier claims overstated
or omitted real gaps:

| Earlier claim | Actual state when made | Current status |
| --- | --- | --- |
| Implements stages 1 to 3 | Omitted missing design items (I/O proxy, DNS, dropped logs, 1 s sleep cap, step timing, traces, audit checklist, scaling tests, pacing simulator, byte vectors). Also shipped 6 bugs and design gaps caught by the first review. | Most items are now done or partial; remaining gaps (such as speed profile and live restore) are tracked below. |
| Nix engine-build check passed | Only `lean_compile.py` and `lean_closure.py` ran. `nix-build` had not run on `hs-tox/nix/lean-toxcore.nix` or Android. | Linux `nix-build` and Android APK builds now run; see section I for the latest results. |
| Indexed deadline windows, no 50 ms idle timer | True only when idle. An active 50 ms rate timer remained, and Overlay had no deadline windows. | Fixed (items 12 and 18). |
| Group rejoin fix | Still stalled when the exit packet was lost, because sync timers stayed set. | Fixed (item 5). |
| Un-pends relay-reporting law | Did not note that unknown routes defaulted to TCP. | Fixed (item 33). |
| Only engine, client, and libsodium laws import Sodium | True inside `Tox/` and `Proof/`. `App/DhtNode.lean` and 4 test files also import it. | Edge app and 4 tests only (`BoxTest`, `SignTest`, `EngineTest`, `CookieTest`). |
| Proves cookie/handshake properties; Session senders preserve `HandshakePolicy` | First reply omitted single-call scope, pure twins, and unproved policy. Second reply covered only 3 `Cookie` senders. | Policy now covers cookie requests, `Channel.seal`, `NoiseIk` senders, and unconfirmed replies. `NoiseIk` authenticity and multi-step proofs stay open. |
| Never records auth or rebinds on unreliable or held packets | Rebinding is off, but `Tox/Group/Chat.lean` still refreshes auth from the stored address or relay. | Wording slip; behaviour stays. |
| All 12 paced methods dispatch through `Pacing` | `Delivery.lean` called `fastRequestInterval` and `Session.lean` read `relayRtt` directly. | Fixed: there is only one algorithm, without an interface for others. |
| Pending sends added for Conference and Group | Group sync replies, invite requests, introductions, and relay shares dropped refused sends. Conference cleared its pending announce flag on partial success. | Fixed: per-session `PendingSends.announces` in Conference, plus `PendingSends` and `syncPeerCursor` in Group. |
| Strict layering enforces direct, interface-only imports | Bazel checks explicit `import` lines only. Without Lean's `module` system, transitive symbols stay in scope, and Nix omits `--strict-imports`. | Nested block and line comments are now handled. Transitive visibility stays open until Lean's `module` system. |
| `Client.lean` counts only stepped events | `bootstrap` and `addRelay` called `node.step` through the `fromNode := false` path. | Fixed: `Command.fromNode` is `true` for `node.step` commands. |

## A. Core architecture, crypto, and saves

| Item | Status | Notes |
| --- | --- | --- |
| 10-layer wiring and 4-layer bootstrap | Done | `Tox/Node/Node.lean` and `Tox/Node/Bootstrap.lean` share base wiring helpers. `Conference` and `Group` take `Messaging.internalInterface`, hiding `Messaging.ClientOp` by type. |
| Pure-core totality | Done | No `partial`, `panic!`, `unreachable!`, `assert!`, `dbg_trace`, `sorry`, `admit`, `unsafe`, `implemented_by`, `native_decide`, or bang-indexing in the pure core. `lean_compile.py --no-partial` rejects `partial` in all libraries, including the I/O loops in `Client`, `Io/Tcp`, and `App`. Three pre-existing bang-indexing lines remain in `Test/` (`CodecTest.lean:206`, `SignTest.lean:45`, `PendingTest.lean:46`). `sodium.c` panics on init failure or OOM. |
| Strict interface-only imports | Partial | Checked on explicit `import` lines in Bazel, now skipping nested `/- ... -/` and `--` comments. Transitive symbols stay visible. Nix skips `--strict-imports`. |
| Deadlines and runtime `fire` check | Done | Indexed timer queues with slack intervals, including Group `chatDeadlines`. Zero stayed-eligible or remained-due log hits across all 60 test logs. |
| Distinct clocks and monotonic `Time` | Done | `Time`, `UnixTime`, and `Duration` are distinct, with no `ofMicros 0`, `ofMillis 0`, or `ofSeconds 0` sentinels in `Tox/`. `Node` and `Bootstrap` clamp backwards `clock.now` via `lastNow` on `start`, `call`, `step`, and `stop`. `clock.unix` and read-only `status` stay unclamped. |
| Client window in Node | Done | Node charges exact returned events against one signed `clientWindow : Int` (negative window replaces a separate debt counter) and schedules drain. Engine op 8 sets how many events the client can take now. Synthesised group events on Engine ops 34, 35, 45, 47, and 55 stay uncharged because `Node.call` emits no events. |
| Key ring, handles, cache, group cleanup | Done | Handles cannot be printed or compared. Shared-key cache caps at 512 (LRU), and failed `openRaw` no longer enters the cache (`openRaw_snd_of_none`). Added `mixKey`; removed unused `keySignPublic`; group keys drop on leave. |
| Nonce discipline and shared-nonce onion | Partial | Inside `Tox/`, only `Box.lean` calls `Primitives.seal`, and only `Noise.lean` calls `Primitives.aeadSeal` and `Primitives.xchachaSeal`. `sealOnion3` delegates the inner 2 hops to `sealOnion2`. `Primitives` fields and `SharedKey.secret` stay public. |
| Secret zeroing | Done | `engine.c` zeroes freed replies and exclusive Lean reply buffers. `sodium.c` zeroes `Secret` on finalize and zeroes stack buffers in Noise calls (no `mlock`). Lean-heap and host copies stay unzeroed. |
| `Codec` bounded vs to-end types | Done | Two span kinds enforced in `Tox/Base/Codec.lean`. Combinator round-trip laws are proved in `Proof/Codec.lean`. |
| Abstract wire bytes (`β`) | Partial | Lower layers, messages, contact requests, file chunks, custom packets, and group passwords use `β`. Names, titles, filenames, and cookies stay `ByteArray`. |
| Bounded collections | Partial | No directly unbounded peer-fillable collection. Lower-layer maps rely on upstream or client caps. Client-filled maps are uncapped. |
| State inductives | Partial | Session, peer entry (`ActiveSession`), and Conference peer session (`SessionState`) use state types, and `Relays` groups active fields in `Active`. Group `Peer` and `Chat` and Conference `Chat` still use flat records or booleans. |
| Interface version | Partial | `Api.interfaceVersion = 1` is checked by Engine at start (kept at 1 while the first API is still unshipped). Lower-layer interfaces and `Node.start` have no version field. |
| c-toxcore TLV save (10 sections) | Done | Reads and writes all 10 sections and preserves unknown ones. Sections 100 and 101 are our own. They have what c-toxcore doesn't save of a group. `Tox/Node/Save.lean` shares encode and decode between Engine and Client without libsodium. Duplicate known sections keep the first. |
| Single group/conference save and restore | Partial | Save while running works through ops 20 and 54 in `Lean.hs` and `groupSaveOne`/`conferenceSaveOne` in `Client.lean`. Live restore while running is not done. |
| Encrypted saves (`toxencryptsave`) | Out of scope | Outside `c-toxcore/toxcore`; no scrypt or pwhash support. |

## B. Protocol layers

| Layer / feature | Status | Notes |
| --- | --- | --- |
| Overlay: DHT, LAN, endpoints, routing, relay sleep | Done | 256-bucket DHT, contact and random search, local peer discovery 0x21, node and group endpoints, 0x1c routing to Session, probe-only stale UDP, alternating group setup with UDP fallback, online-only relay sleep, re-assign wake, and settle-on-online. `setPeerAddr` keeps other peers' `byAddr`, and `lendRelays` re-runs on change. |
| Overlay: NAT ping, 0x20, IPv6, own IP, relay save, H3/H4 | Done | `holePunching := false` skips wake and NAT pings. `punch` skips port 0 and duplicate delta 0. DHT `offer`, `returned`, and `0x20` forwarding check `SocketAddr.isRoutable source.ip.isLan`, and `0x20` checks loops and bad nodes with a `TokenBucket` (64 / 10 ms). Immediate stranger pings to `userWanted` searches are rate-limited to once per `strangerPingInterval` (2 s). LAN 0x21 uses a `TokenBucket` (32 / 100 ms). `selfAddr` checks liveness, expiry, and `ipv6`. Inbound datagrams unmap `::ffff:` and reject IPv6 when disabled. `RelayConnection` rejects reflected handshakes and offline-route `.data`, inbound OOB caps at 1,024 B, late `connectionResponse` sends `.disconnected`, and `RelayChannel.read` closes after 64 consecutive zero-length frames (L5). `relaysToSave` includes connected, sleeping, backoff, and saved relays. H4 blocks peer-supplied non-public relays when `lan` is false. H3 prunes unassigned connecting relays and enforces `maxTotalRelays = 256` across all paths including `addRelay` (logging a warning when dropped) and `addSavedRelay` (I/O connect-cancel caveat in `doc/security-audit.md`). |
| Overlay: DHT hardening and remaining limits | Not done | No DHT hardening, no onion-relay writable event, and no client-side OOB rate limit beyond the 1,024 B size cap. |
| RelayServer | Partial | Handshake, relay connections, OOB, onion, pings (closing clients on `.ping 0`), caps, blocked handshake-response guard, per-client `TokenBucket` (128 / 5 ms) on OOB and onion, and stop work. No per-IP limits (accepted streams carry no `SocketAddr`) and no in-core priority queue. |
| OnionRouter (0x80 to 0x8e) | Done | Forwards UDP and TCP-client onion packets with `isRoutable` SSRF guards (`source.ip.isLan` for UDP hops, `Config.lan` for TCP clients); stores user (160) and group (512 by 16) announces with per-member 60 s expiry, plus our own open group announces via `Op.setOwnGroup` (called directly by `Group`). Populates `counts` and `sizes` bytes. |
| Rendezvous | Partial | UDP and TCP circuits, self announce, contact search and data, group announce and search, `clearNodeId`, and `Config.ipv6` work. Hops sample without replacement, `hop1` filters by `ipv6`, reused circuits check timeout, LAN-only falls back to onion relays, `pingNodes` checks `isRoutable (responder.ip.isLan && source.all (·.ip.isLan))`, `applyNodeId` rejects self `nodePub` and checks `isRoutable (!reach.beyondLan)` on `.udp` close nodes, `handleDhtRequest` and `handleDeliveryBytes` ignore self `idPub`, and M7 filters `GroupAnnounce.valid`. `dataSecret` still never rotates. |
| Session: classic session, Noise IK, delivery, pacing | Partial | Classic and Noise IK (0x1c) sessions, 2 priority classes, lazy timestamp pacing, non-optional `lastRoute`, and client-window holdback work. Unconfirmed classic rekey rebuilds with the new cookie. `stop` clears all states and `reconnectAt`. Blocked-send retries, window notifications, pacing charges, TCP-only relay sharing, and H3 relay caps (3 per peer, reset on `detachNodeId`) are fixed. Rejected `Rendezvous.Event.nodeId` announcements now resync `Rendezvous`; M8 stays Partial (4 remaining gaps: 4 unverified co-claimants, shared endpoint entry, `keepRelayEndpoint`, and wire-breaking proof of possession). `CookieJar` keeps its own `take` helper. |
| Messaging | Done | Contacts, requests (921 B send, 1,016 B receive, self-sender ignored, retry when `dataReady` is true), profile, receipts, files, `fileId`, `contactWindow`, `isContactOnline`, `publicKeyValid` (byte 31 < 128 returns `badKey`), live `lastSeen` while online, online-gated `contactAddr`, split paced/unpaced window flags, and `contactRemoved` on the next wake (skipped if already online again). `ChunkError` distinguishes `unknownContact` from `unknownFile`, and `FileControlError` adds `badPosition` for out-of-range seeks. |
| Conference | Partial | Text invites, create, join, leave, title, flooding, offline-peer tracking, save, stop, and raw 0xc7 unreliable transport work. `Cookie.decode` returns `wrongType` for a 35-byte cookie with an invalid type byte and `badCookie` for wrong length. Added `SessionState`, epoch checks, same-step `peerQuery` handling, per-session pending announces, `addSession` node-ID forwarding, `offlinePeers`, `setMaxOffline`, and `isConnected`. Save and restore align at `maxOfflineCap = 1024` (default 128). Disconnect-without-erase is absent, and the 3 newer queries have no v1 Engine opcodes. |
| Group (NGC) | Partial | Core NGC, moderation, key rotation, tiered receive caps, `unconfirmedUnacked = 64`, cached O(1) `unconfirmedCount`, pending sends with `syncPeerCursor`, `contactRemoved` handling, `password : β`, and H1/H2/H4/H5/H6/M1/M2/M9/M11/M12/L12/L13 hardening work (`Group.Send.addRelay` enforces `.tcp` across all paths, `handleHandshake` checks closed-group admission before `addPeer`, and `handlePing` validates `ping.addr` with `isRoutable`). `GroupError` splits `invalidArg` into 18 constructors (including `noChange`), `join` returns `alreadyJoined` while `rejoin` reconnects, and bulk mod-list/sanctions sync emits `rolesChanged` so `moderation` carries non-optional peers. Peer-list sync skips stamping `lastSyncResponse` when suppressed by `syncPeerListLimit`, retries with jitter (13 to 19 s, up to 4 times), and keeps a bounded 60 s `introduced` cache (64 entries) for M2. The inviter introduces a newcomer to a closed group to the other members at once, and accepted invites don't expire. Unsettled groups emit `warn` logs (every 10 s for 180 s, then stop waking, with no timer when settled). No group-send writable event. `leave` truncates part messages at 128 B. Engine v1 drops `skipped` on ops 36 and 38. H7 and H8 are wire-breaking, and M1, M2, and M9 caveats are listed in `doc/security-audit.md`. |
| Api | Done | Composes Messaging, Conference, and Group client interfaces, fans out `setName` on success, and exports shared `groupExitedEvents`, `groupLeaveEvents`, and `groupPrivacyEvents`. |

## C. Extensions, hs-toxcore parity, and out-of-scope items

| Item | Status | Notes |
| --- | --- | --- |
| Noise handshake (0x1c, v1) | Done | `Noise_IK_25519_ChaChaPoly_BLAKE2b` (322 B initiation, 162 B response) with `classic`, `preferNoise` (default), and `noiseOnly`, classic fallback on 0x1a, downgrade rejection, simultaneous-open tie-break, and OOB plus NAT port reuse. Checked against the canonical `noise-c-basic.txt` vector, `hs-toxcore`, and live `c-toxcore` (`c_interop_noise_only_*`). Symbolic authenticity is not proved. |
| Extension negotiation | Not done | Absent in both `lean-toxcore` and `hs-toxcore`. Noise uses packet 0x1c directly. |
| Bulk unreliable transport | Not done | Absent in both `lean-toxcore` and `hs-toxcore`. |
| Congestion control | Done | The algorithm of the Tox specification. `hs-toxcore` has the text and the reference code. Both do the same in 1.5 million steps on 17 simulated lines. |
| PQ handshake, offline messages, Tor/I2P | Not done | Future ideas in `doc/design.md` only. |
| Forwarding and announce (0x90 to 0x98) | Out of scope | Excluded in `doc/design.md`. |
| Conference audio and ToxAV | Out of scope | Permanently separate from `lean-toxcore`. ToxAV sits on top; packet types 69 and 192 to 198 pass through. |
| `GatewayProxy` | Not done | Browser WebSocket proxy; `hs-toxcore` only. |
| `tox_private.h` group APIs | Not done | No `peer_get_ip_address`, `get_state`, `join_as`, or secret-key getters. |

## D. Lean I/O, C engine, and hs-tox

| Item | Status | Notes |
| --- | --- | --- |
| Lean I/O: LAN broadcast and back-pressure | Done | IPv4 broadcast plus `ff02::1` (no scope ID). Write back-pressure at 256/64 KiB. `Io/Tcp.lean` caps reads at 16,384 B and bounds `events` at 1,024 (`.closed` stays non-blocking). |
| Lean I/O: flush on stop | Partial | Drains queued TCP writes (1 s timeout), stops listener accept, races in-flight `connect` against stop, closes and fails racing `Client` commands, and wraps `Tox.run` in `try ... finally client.stop`. Lean 4.35 has no `close` on `TCP.Socket.Server` or `UDP.Socket` and no `cancelConnect`, so in-flight OS connects stay open until the kernel finishes. |
| Lean I/O: proxy and DNS | Done | `Io/Dns.lean` handles IPv4/IPv6 parsing and hostname resolution. `Io/Proxy.lean` implements unauthenticated HTTP CONNECT and SOCKS5 for TCP (`Proxy.validate` rejects control and whitespace characters, including CR/LF/space; no UDP proxying; `Client` leaves `udp` as configured and documents setting `udp := false`). `Client.writeProfile` creates profiles with mode `0600` before writing secret key bytes (verified in `c_interop_save_test`). `App/*` accept IPv4 and bracketed IPv6; `ToxNode` adds `--handshake` and `--proxy`; `DhtNode` adds `--ipv6`, `--no-ipv6`, and `--lan`. |
| Lean I/O: logs and idle sleep | Done | `Client` forwards `out.logs` to `onLog` in `deliver`, `shutdown`, and `initial`. `DhtNode` prints warn and error logs to stderr. `Io.waitMs` caps at 60 s. `Client` flushes dirty profiles within 1 s (immediately on profile events and on `shutdown`) and sleeps up to 60 s when clean. `DhtNode` caps sleep by the remaining `SECONDS` deadline. |
| Lean `Client` options and wrappers | Partial | Exposes `handshakeMode`, `onionRouter`, `conferences`, `groups`, `clientWindow`, `proxy`, `onLog`, `joinInterval`, `bootstrapHost`, `addRelayHost`, `stepTiming`, `groupRejoin`, and the other named wrappers (including `groupSendMessageFull` and `exportIdentitySecret`). Most named wrappers still return `Bool` or `Option`; generic `call*` exposes full error enums. |
| C engine (75 opcodes, v1) | Partial | Split into `Encode.lean` and `Engine.lean` with `TOX_ENGINE_VERSION = 1` (no version bump; clean v1 in place). Option 8 accepts 0, 1, and 2 (`noiseOnly`). Op 5 (`streamData`) enforces a hard 65,536-byte chunk cap (`TOX_ENGINE_BAD_INPUT` above that limit). All fallible `Except` ops return `[true, val]` or `[false, uint code]` across 8 0-based error enums; op 70 returns the 32-byte key on success (`badKey` is 5 on ops 70 and 71). Op 31 rejects invalid keys (`badInvite`) and active/disconnected groups (`alreadyJoined`); op 55 adds `groupRejoin`. Tag 39 (`moderation`) carries non-optional peers, and tag 48 adds `rolesChanged`. Op 8 (`clientRoom`) sets how many events the client can take now. v1 still omits `reliable` on tags 37 and 38, `ignored` and `route` on group members, `skipped` on ops 36 and 38, and the 3 newer conference queries, and leaves synthesised events on ops 34, 35, 45, 47, and 55 uncharged (all documented in `tox_engine.h`). |
| `hs-tox` `Lean.hs`: `Tox` (69) and `Event` (40) | Partial | 1,318 lines. All 69 `Tox` fields and 40 `Event`s (including `GroupRolesChanged`, also mapped from `C.GroupPeerNumber maxBound` in `C.hs`) are wired. File IDs are `Word64` across `hs-tox`, dropping `FileSlots` in `Lean.hs` (`Hs.hs` and `C.hs` reject IDs above 255 with `FileNotFound`). `Lean.hs` decodes typed engine error codes directly (removing pre-checks, `Hs.parseAddress`, and status scraping). `sizes` calls op 92, `traffic` calls op 93 (UDP datagrams only; skips `layerCounts` because TX and RX are merged), and `timings` reuses `Tox.Application.Lanes` (last completed 10 s wall-clock window). `conferenceSave` and `groupSave` call ops 20 and 54. Restores stay startup-only, and `AddFriendError` has no `BadKey` case for `friendAddNoRequest`. |
| `hs-tox` `Lean.hs`: `Options` (10) | Partial | `NoiseOnly` is enabled. `optLocalDiscovery` passes through without `&& udp`. `optIpv6Enabled` captures the IPv4 fallback when UDP is enabled. `optTcpPort` binds synchronously (`PortInUse` on error) and closes on failure and `kill`. Proxies remain unauthenticated, LAN broadcasts only to `255.255.255.255`, `optSeed` is ignored in `start` mode, and in-flight `Sockets.connect` is not cancelled on close. |
| `hs-tox` `Lean.hs`: loop and back-pressure | Partial | Fixed the `timeout`/`atomically` lost-job race (in both `Lean.hs` and `C.hs`), dropped the 1 s `maxWaitUs` cap, and added transient `IOException` retries for UDP `receiving` (10 ms) and TCP `listening` (1 s). `streamWritable` uses edge-triggered hysteresis on real sockets. The client gets 1,024 events at most before it has taken some (`clientRoom`), and the shared worker of hs-toxcore keeps at most 4,096 jobs. `contactWindow` (tag 47) is dropped. |
| Linux, Android, and browser builds | Partial | An earlier 2026-12-22 Android APK (`htox-20261222.apk`, built before the rename pass and these edits) ran on a phone with `hs-toxav` with no crash reported; see section I for the latest Linux `nix-build` and rebuilt APK (not yet phone-tested). Browser is `hs-toxcore` only. |

## E. Observability, tests, and measurements

| Item | Status | Notes |
| --- | --- | --- |
| Node call, event, and wake-up counts | Done | Counted per layer pair and per layer. Disabled-layer calls and `drain` runs are not counted. |
| Datagram, relay, and onion counts | Partial | `Session` and `OnionRouter` now report `counts`, `Bootstrap.layerCounts` exists, and `Rendezvous` no longer mixes inner `body.id` or double-counts. `Overlay`, `RelayServer`, and `Rendezvous` still merge TX and RX under v1 ABI. Raw TCP bytes are not counted. |
| `sizes` and limit tests | Done | Added missing sub-collections and byte counts across layers (including `group.introduced`, limit 64, and `onionRouter.ownGroups`), plus sweeps in `RelaysTest` and `SessionsTest`. `Overlay` bounds `group.relays` and `streams` limits with `min (... * maxRelays) maxTotalRelays`. |
| Step-time measurement and traces | Partial | `Client.stepTiming` times `node.step` calls (not `node.call`), and `Lean.hs` uses `Tox.Application.Lanes`. `Tox/Node/Trace.lean` records and replays `start`, `step`, and `stop` in `Type 0`. It omits `Node.call` because `Api.Op β α` is indexed by `α : Type`. |
| Standalone layer unit tests | Done | All 9 pure-core layers have standalone tests (including `api_test`), plus `io_test` and `client_test`. |
| Random scripts, outages, and hostile peers | Done | `node_script_test`, `group_script_test`, `conference_script_test`, `transfer_test`, `outage_test`, `meet_test`, `reunion_test`, `route_test`, `group_restart_test`, `conference_return_test`, `conference_recall_test`, `group_password_test`, and `hostile_test`. |
| `Delivers`, interop, laws, strict-import tests | Done | Session and group-delivery `Delivers` checks, 26 C interop tests, `dht_node_test`, `hs-tox` laws and testsuite, `rules_test`, and `lean_compile_test`. |
| Direct c-toxcore byte vectors | Done | `toxcore_test` compares 38 packets from internal c-toxcore functions (DHT, session, onion, relay, and group), two group checksums, and all packet numbers. Noise IK uses the canonical `noise-c-basic.txt` vector, and C interop runs full nodes. |
| c-toxcore security-audit checklist | Done | `doc/security-audit.md` maps all 45 items: 18 Fixed, 20 Absent by type, 5 Partial (H3, H7, H8, M8, L5), and 2 N/A (L14, B10). Three items have no finding test, and two absent-by-type items (B3 and B5) have only related tests. |
| Pacing simulator and scaling tests | Done | `pacing_test` checks each rule. `pacing_sim_test` runs 93 checks across 15 scenarios. `node_test` checks standalone 60 s idle wake-ups. `contact_test` checks 1-contact idle, 4-contact staggered UDP wake-up sharing, and call-count scaling (1 call on receive and 5 on send for 1, 4, and 24 contacts). |
| Speed profile | Not done | The 2 s group-join profile is not measured yet. |

## F. Proofs (Stage 4, `Proof/`)

| Item | Status | Notes |
| --- | --- | --- |
| `SodiumLaws` and axiom check | Done | 11 axioms in `Proof/SodiumLaws.lean`. `proof_axioms_test` checks constants via `Lean.collectAxioms` and runs `leanchecker` on all 5 `Proof.*` modules. |
| Symbolic model | Done (with limits) | Extended in `Proof/Symbolic.lean` with Noise primitives, byte-31 masking on `.pub`, and a `withPtrEqDecEq` fast path in `listDecEqRun`. `drawBytes` and `drawU64` stay deterministic, `byteAt?` returns `none` on atoms, key bit-ops use a 64-bit hash, and the model is idealized DY. |
| Counter-nonce channel non-reuse | Done (scoped) | Proved up to 2^192 seals for both `.classic` and `.noise` in `Channel` (plus `NoiseSender` and `NoiseReceiver`), including `rekey` and A-B-A. Assumes linear state use; not lifted over `Session.Layer` runs. |
| Handshake authenticity | Partial | Classic single-call over static knowledge, with `0x1c` rejected in `handshake_authenticity_from_wire`. `HandshakePolicy` is proved for `Cookie` senders, cookie requests, `Channel.seal` (classic and Noise), `NoiseIk` initiation and response, and unconfirmed replies. Still false whole-node, and `NoiseIk` authenticity is not proved. |
| Cookie reflection and contact-request confusion | Partial | Reflection uses a 16-line Lean model of unguarded c-toxcore. Contact-request confusion is proved at codec and body level on `SymBytes` and `ByteArray`, not end-to-end through Messaging and Rendezvous. |
| Group data packet reflection | Partial | `Proof/Laws.lean` proves `SharedKey.openUntaggedRaw` rejects packets from `SharedKey.sealTaggedRaw`; `Proof/Handshake.lean` proves random peer nonces and distinct tag keys are never falsely rejected symbolically. Not yet lifted through `Group/Send.lean` and `Group/Chat.lean`. |
| Shared-key separation | Partial | Only identity DH and cookie key have a policy. Nothing for node, group, member, onion, data, session, or `relaySession` keys. |
| `Bounded` | Partial | By construction only (totality plus `BoundedArray`, `BoundedMap`, and `SeqWindow`). No theorem over arbitrary packet sequences. |
| `Codec` combinator proofs | Done | `Proof/Codec.lean` proves all 29 combinators, 3 runners, `decodePrefix`, and 7 `Wire` instances in `Tox/Base/Codec.lean`. |
| `Delivers` and `fire` proofs | Not done | No theorems yet. |
| Dolev–Yao trace model and interface-event specs | Not done | Absent. |
| `Once`, `Secret`, `Forward secret`, group roles, `Hidden` | Not done | Absent. |

## G. Baseline bugs and unused config fields

All eight baseline items are now resolved:

- Unused config and flags: `Session.Config.handshakeMode` now drives Noise IK. `Rendezvous.Config.pendingSize` and `SessionConfig.maxTries` are removed. `App/ToxNode.lean` `--no-local-discovery` now sets `localDiscovery := false`.
- Session blocked sends: `handleData` calls `retryBlocked`, `enqueueAndSend` calls `resendPending` and skips pacing charge on unsent packets, `sendAlive` and `tryShareRelays` emit `window`, and `Op.send` schedules `windowNotifyAt`.
- Deleted online contact: `Messaging.callDeleteContact` queues `contactRemoved` for the next wake, and `Group` clears the removed contact.
- Shared relays: `Session/Layer.lean` now filters shared relay entries to TCP transport.
- Contact-request stall: `Messaging` now schedules `retryAt` when `dataReady` is true and `sendData` returns `notReady` or 0.
- Conference: `SessionState` enforces active epochs, and `acceptInvite` sends peers immediately to cover a same-step `peerQuery`.
- Overlay endpoint: `peerAddr` returns `bestAddr`. We keep the `byAddr` guess of another peer in `setPeerAddr`.
- `Lean.hs`: group send length checks (1,372 B public, 1,367 B private, 1,373 B custom) now come straight from the engine's typed `GroupError` replies instead of duplicated Haskell pre-checks.

## H. Line-count breakdown (`d50f475`, baseline, and current)

`Tox/` went from 14,623 lines at `d50f475` to 28,924 at the `06ef6a0` baseline
and 32,665 now (31,636 Lean, 668 C, and 361 header lines). `Proof/` grew from
5,280 to 7,860 lines. `App/` is 763 lines, and `Test/` is 24,589 lines (23,039
Lean and 1,550 C).

Deduplication merged three token buckets into `Tox/Base/Time.lean`, shared
`Node/Save.lean`, `Api.group*Events`, `Bootstrap` base helpers, and
`Io/{Dns,Proxy,Runtime}`, and split the largest files (`Group/{Send,Handlers}`,
`Conference/Chat`, `Rendezvous/Types`, `Session/{Noise,Types}`,
`Engine/Encode`). Net growth comes from Noise IK, I/O proxy and DNS,
security-audit and SSRF hardening, own-group announce storage, `Trace`,
`Client` wrappers, typed v1 engine errors, and group sync-retry and
unsettled-group logging.

| Area | `d50f475` | Baseline | Current | Notes |
| --- | ---: | ---: | ---: | --- |
| Group | 2,521 | 4,909 | 5,549 | Split `Chat` into `Chat`, `Send`, and `Handlers`; audit fixes, pending sends, `syncRetry`, `introduced`, `rolesChanged`, `rejoin`, unsettled logs. |
| Overlay + RelayServer | 2,064 | 4,818 | 5,020 | `Overlay` 4,320 plus `RelayServer` 700. |
| Session | 1,010 | 3,527 | 4,282 | Adds `Noise.lean` and `Types.lean`. |
| Messaging + Conference | 2,338 | 3,813 | 4,181 | `Messaging` 1,912 plus `Conference` 2,269 (adds `Chat.lean`). |
| Rendezvous + OnionRouter | 1,121 | 2,574 | 2,746 | `Rendezvous` 2,060 (adds `Types.lean`) plus `OnionRouter` 686. |
| Wire (shared) | 1,367 | 733 | 753 | Adds `noiseHandshake` (0x1c), `RelayPacket.plainSize`, and `maxZeroFrames`. |
| Save | 0 | 818 | 780 | Reuses `SavedGroupBody` and `AnyNode`. |
| Framework + Io interface + Api | 85 | 1,019 | 1,045 | `Framework` 888, `Api` 114, `Io/Interface.lean` 43. |
| Crypto | 580 | 1,431 | 1,931 | 1,511 Lean plus 420 C; adds `Noise.lean` and libsodium Noise calls. |
| Base | 484 | 1,222 | 1,250 | Adds `Duration.positive`, `Time.latest`, `Interval.periodic`, `TokenBucket`. |
| Engine | 1,291 | 1,636 | 1,649 | 1,040 Lean (`Engine` 633, `Encode` 407), 248 C, 361 header. |
| Node | 826 | 1,059 | 1,309 | Adds `Save.lean` and `Trace.lean`; shares `Bootstrap` helpers; signed `clientWindow`; wires `Group` to `OnionRouter`. |
| Client + Io runtime + Net | 936 | 1,365 | 2,170 | `Client` 1,058, `Io` runtime 938 (981 total with `Interface.lean`), `Net` 174. |
| Total `Tox/` | 14,623 | 28,924 | 32,665 | Plus 7,860 in `Proof/`, 763 in `App/`, and 24,589 in `Test/`. |

## I. Verification (2026-12-22)

- **Bazel, `lean-toxcore` and `hs-tox/lean`:**
  60 of 60 tests passing across `//lean-toxcore:all`, `//lean-toxcore/tools:all`,
  `//hs-tox/lean:laws`, and `//hs-tox/lean:testsuite` in invocation
  `efa92dea-c405-4419-8089-e6de8a497c79` (238 targets, 31 tests executed and 29
  cached, 149 s).
  - 31 Lean unit-test binaries: 3,185 of 3,185 checks passed (including
    `api_test` 15, `conference_test` 74, `dht_test` 139, `engine_test` 244,
    `group_chat_test` 271, `io_test` 217, `messaging_layer_test` 90,
    `messaging_test` 68, `node_test` 54, `onion_announce_test` 53,
    `onion_forward_test` 60, `pacing_sim_test` 79, `relay_test` 109,
    `relays_test` 212, `rendezvous_test` 123, `sessions_test` 161, and
    `symbolic_test` 60).
  - `engine_api_test`: passed (prints no check count).
  - `proof_axioms_test`: passed (`Proof.Handshake` 2,236 constants,
    `Proof.Codec` 266 constants, `Proof.SodiumLaws` 12 constants, plus
    `leanchecker` on all 5 `Proof.*` modules).
  - `//lean-toxcore/tools`: 22 `c_interop_*` tests (including mode `0600`
    verification on `lean.tox` in `c_interop_save_test`), `dht_node_test`,
    `forbidden_import_test`, and `rules_test` all passed against `c-toxcore`
    `240714de5` (with `--local-discovery` on `tox-c-peer` in localhost TCP relay
    modes for `c-toxcore` commit `c1d0cae24`).
  - `//hs-tox/lean:laws`: 12 examples, 0 failures.
  - `//hs-tox/lean:testsuite`: 27 examples, 0 failures.
  - Zero Lean, GHC, or C compiler warnings appeared in these Bazel logs. Note
    that `build_defs.bzl` passes `-w` on Lean-generated C, and cached actions
    were not re-emitted. Bazel printed its `size is too big` notice.
  - Zero `stayed eligible` or `remained due` matches across all 60 test logs.
- **Bazel, `hs-tox` core, C, and client (invocation `2e1b0702-0205-4520-9841-8c8e8d4a1779`):**
  3 of 3 tests passed in 76.3 s (no files they depend on changed afterwards):
  `//hs-tox:testsuite` (290 examples, 0 failures, 2 pending),
  `//hs-tox/c:testsuite` (3 examples, 0 failures), and
  `//hs-tox/apps/client:testsuite` (142 examples, 0 failures). Three GHC
  `-Wname-shadowing` warnings appeared, all in untouched files
  (`third_party/hatter/src/Hatter.hs:713:3`,
  `hs-tox/apps/client/src/HTox/Store.hs:661:52`, and
  `hs-tox/apps/client/src/HTox/App.hs:661:17`).
- **C syntax and warning check:** `cc -Wall -Wextra -Wpedantic -std=c11 -fsyntax-only`
  exited 0 on `Tox/Crypto/sodium.c`, `Tox/Engine/engine.c`,
  `Test/Engine/engine_test.c`, and `Tox/Engine/tox_engine.h` (and `c++` with
  `-std=c++17` exited 0 on `tox_engine.h`). The only warning was inside Lean's
  own header (`lean/lean.h:128:46`, `-Wpedantic` extra `;` when passed via `-I`)
  on `engine.c` and `sodium.c`.
- **Linux Nix engine build:** `nix-build --no-out-link` on
  `hs-tox/nix/lean-toxcore.nix` (via `hs-tox/nix/pkgs.nix`) exited 0 in 409 s
  (`buildPhase` 6 m 42 s), including `checkPhase`, `installPhase`, and
  `fixupPhase`. It produced
  `/nix/store/igiyhq6qq2vk37bwkhld2cf6d5qs6yjm-lean-toxcore-engine-checkout`
  (`libtoxengine.a` 82,796,730 B, `tox_engine.h` 20,274 B). The log had 7
  warnings, all in upstream Lean 4 `src/runtime/` (`object.cpp:2153,2627,2794`
  `-Wattributes`, `stack_overflow.cpp:74` `-Wunused-result`, `alloc.cpp:17`
  `extern` initializer, `uv/timer.cpp:207` and `uv/signal.cpp:241`
  `-Wreturn-type`), and none in `Tox/`.
- **Android APK build:** `hs-tox/apps/client/nix/build-apk.sh` exited 0 in
  663 s (11 m 3 s), building
  `/nix/store/2izswy9fxq7770jac40750qikf5ipydc-htox-apk` and signing
  `/src/workspace/tmp/htox-apk/htox-20261222-2.apk` (59,433,418 B, SHA-256
  `3f44f6169b3c964e4a44b180d69552e89d21fba4069168d42ab1a2479e3426e9`; the
  earlier `htox-20261222.apk` was left untouched). `apksigner verify` passed v2
  and v3 (certificate SHA-256
  `c2fd91ca2f886d7f4c4e3296c38010742efe47495ab919dd9c828472b12eb991`), and
  `zipalign -c 4` passed (build-tools 34.0.0 does not support `-P`). All three
  arm64 `.so` files (`libhatter.so` 234,993,656 B, `libgmp.so` 558,384 B,
  `libffi.so` 96,280 B) have 16,384-byte ELF `PT_LOAD` alignment and are stored
  deflated (method 8) by the existing APK packaging. No warnings appeared in
  `lean-toxcore-engine`, `tox`, `tox-lean`, or `tox-c`; the log had 27 GHC
  warnings in untouched `hs-toxcore` (23 `-Wderiving-typeable`, 4
  `-Wunused-imports`), 1 CMake unused-CLI warning
  (`CMAKE_EXPORT_NO_PACKAGE_REGISTRY`), 2 `-Wname-shadowing` warnings in
  untouched `htox` (`Store.hs:661:52`, `App.hs:661:17`), the `libhatter.so`
  232 MB > 200 MB warning (stripped to 224 MB), 1 `javac` `-source 11` options
  warning plus a deprecated-API note, 3 duplicate `META-INF` resource warnings,
  and the JDK `System::loadLibrary` warning from `apksigner.jar`.
- **Not run after this pass:** Linux Nix engine build, Android APK rebuild and
  phone test, and the 2 s group-join speed profile (previous Linux Nix and
  Android APK builds from earlier on 2026-12-22 remain recorded above; live
  Noise IK interop against `c-toxcore` now runs in `c_interop_noise_only_*`).

## J. `doc/design.md` lines to update

`doc/design.md` was left untouched. These lines drift from the current code:

- Lines 423 to 433: add the H4 non-public peer-relay filter (when `lan` is
  false), unassigned-connecting pruning, and `maxTotalRelays` (256).
- Lines 503 to 506: note that up to 4 unverified peers may share a node ID
  until a verified handshake claims it and calls `Rendezvous.Op.clearNodeId`
  (M8).
- Lines 586 to 607: lines 602 to 604 already cover the separate internal
  interface; only note that `Messaging` emits `contactRemoved` on the next
  wake-up after deleting an online contact.
- Lines 805 to 810: move the Noise handshake from planned to implemented
  (0x1c, v1), while keeping general extension negotiation marked as absent.
- Lines 827 to 830: note that `Tox/Node/Trace.lean` records `start`, `step`,
  and `stop`, and omits `Node.call`.
- Lines 847 to 850: note that `Node` counts datagrams at the I/O boundary, and
  `RelayServer`, `OnionRouter`, and `Session` also report `counts`.
- Lines 899 to 904: `Codec` combinator laws and `Channel` counter-nonce
  non-reuse (classic and Noise) are now proved (tracked in `doc/progress.md`,
  since `doc/design.md` states the end goal).
- Lines 960 to 967: open question on Lean #13113; the earlier 2026-12-22 APK
  ran on a phone with no crash reported, though the question stays open until
  the rebuilt APK and longer runs are checked.
