# c-toxcore security audit mapping

Date: 2026-12-22.

This document maps all 45 items from `c-toxcore/docs/security-audit.md` (35
security findings and 10 non-security bugs) against the current code and tests
in lean-toxcore. It follows the checklist rule in `doc/design.md`.

- Source audit: c-toxcore `docs/security-audit.md`, dated 2026-12-20, branch
  `array-params`, commit `13eae36b0` (reproduced on `45b8cbedc`). The local
  c-toxcore checkout is at `240714de5`.
- Checked code: lean-toxcore base commit `f410485`, plus local working-tree
  edits.
- Sibling hosts checked for H3, H4, L5, and B10: hs-tox `922e463` (plus local
  working-tree edits, including `Lean.hs` and `LeanSpec.hs`) and hs-toxcore
  `e972eda`.

Paths are relative to `lean-toxcore/` unless prefixed with `hs-tox/` or
`hs-toxcore/`. Code columns name definitions, because line numbers change too
often. Test columns list the test file and exact check label.
This file does not report test run results. Those are recorded in
`doc/status.md`.

## Status counts

Each item has one of five statuses (none is currently Vulnerable):

- **Fixed**: prevented by an explicit check, bound, or protocol-level guard.
- **Absent by type**: ruled out by Lean types, immutable values, or keyed maps
  with no zeroed slot reuse.
- **Partial**: mitigated in part. A real gap stays open.
- **Wire-breaking**: kept because the current Tox wire format requires it.
- **N/A**: the affected API or loop does not exist in lean-toxcore.

| Group | Fixed | Absent by type | Partial | Wire-breaking | N/A | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| High (H1-H8) | 3 | 2 | 3 | 0 | 0 | 8 |
| Medium (M1-M12) | 8 | 3 | 1 | 0 | 0 | 12 |
| Low (L1-L15) | 6 | 7 | 1 | 0 | 1 | 15 |
| Bugs (B1-B10) | 1 | 8 | 0 | 0 | 1 | 10 |
| Total | 18 | 20 | 5 | 0 | 2 | 45 |

## High (H1-H8)

| ID | Finding | Status | Code | Notes | Tests |
| --- | --- | --- | --- | --- | --- |
| H1 | NGC all-zero shared key bypass | Absent by type | `Tox/Group/Types.lean` (`adjustUnconfirmed`); `Tox/Group/Send.lean` (`addPeer`); `Tox/Group/Chat.lean` (`openWithPeer`, `handleHandshake`, `handleDataPacket`); `Tox/Crypto/sodium.c` (`tox_secret_shared`) | `shared` is `Option (SharedKey σ)` with no zero-key fallback. `tox_secret_shared` returns `none` when `crypto_box_beforenm` fails. `addPeer` is the sole caller of `insertPeer` and rejects `selfKey.encryption`. `handleHandshake` (before `keyOpen`) and `handleDataPacket` also reject `selfKey.encryption`. | `Test/Group/ChatTest.lean` "H1 self-sender handshake skipped before keyOpen"; "H1 zero-key dataHandshakeAck rejected" |
| H2 | Uninitialised stack read of `Mod_Sanction_Creds` | Absent by type | `Tox/Group/Wire.lean` (`credentialsSize`, `Credentials`, `SanctionList`, `exactCodec`, `packetCodec`); `Tox/Group/Handlers.lean` (`handleSanctions`, `handleSetObserver`); `Tox/Group/Moderation.lean` (`Moderation.credentials`) | Lean has no uninitialised memory. `handleSanctions` decodes `SanctionList.exactCodec` with `.toEnd` and rejects trailing bytes. `handleSetObserver` requires the full 134-byte `Credentials`, though it uses `getFrom` and ignores trailing bytes. The private `GC_State` restore path is absent. | `Test/Group/ChatTest.lean` "H2 truncated sanction creds and trailing bytes rejected" |
| H3 | Unbounded TCP relay sockets | Partial | `Tox/Overlay/Relays.lean` (`maxPeerRelays`, `wantedPeerRelays`, `keptRelays`, `Relays`, `pruneUnassignedConnecting`, `pruneIfUnused`, `runConnection`, `addRelay`, `addSharedRelay`, `addSavedRelay`, `addPeerRelay`, `fireEntry`); `Tox/Overlay/Layer.lean` (`Config.maxRelays`, `Config.maxTotalRelays`, `totalRelays`, `lendRelays`, `callNet`, `callEndpoint`, `handleEvent`, `init`, `stateSizes`); `Tox/Session/Types.lean` (`initialPeerRelays`, `PeerEntry.forwardedRelays`); `Tox/Session/Layer.lean` (`detachNodeId`, `addContactRelay`); `Tox/Io/Tcp.lean` (`serve`, `raceStop`, `connect`); `hs-tox/lean/src/Tox/Client/Toxcore/Lean.hs` | `addPeerRelay` checks `maxPeerRelays` (6), `wantedPeerRelays` (3), and endpoint `cap` before dialling. Each endpoint caps at `maxRelays` (64), including pending relays. `maxTotalRelays` (256) covers `addSharedRelay`, `addPeerRelay`, `lendRelays`, explicit `addRelay`, and startup `addSavedRelay`, and bounds `stateSizes` limits for `group.relays` and `streams`. Unassigned connecting relays are dropped when `keptRelays` (3) others are connected. `Session` caps `addSharedRelay` at 3 per peer entry, resets `forwardedRelays` on `detachNodeId`, and skips loopback when `nodeId` is `none`. See the partial-items section below for in-flight connect cancellation. | `Test/Relay/RelaysTest.lean` "maxRelays cap enforced"; "H3 maxTotalRelays enforced across endpoints"; "H3 settle prunes unassigned connecting relay"; "H3 assigned connecting relays kept"; "H3 removePeer keeps connecting relays until others work"; "H3 removePeer prunes all connecting when 3 connected"; "H3 addRelay dials all relays until others work"; "H3 addSharedRelay stops at keptRelays"; "unused relays over three pruned"; "peer has at most six relays"; "excess peer relays never dialled"; "excess peer relays not inserted"; `Test/Session/SessionsTest.lean` "bug: H3 skips loopback and caps addSharedRelay at 3"; "bug: H3 detachNodeId resets forwardedRelays"; `Test/Io/IoTest.lean` "H3 raceStop closes late-completing proxy socket" |
| H4 | Peer-supplied TCP relays allow private and loopback IPs | Fixed | `Tox/Net/Address.lean` (`isLan`, `isLoopback`, `isNonPublic`, `isRoutable`); `Tox/Overlay/Relays.lean` (`Relays.allowNonPublic`, `peerAddrAllowed`, `addSharedRelay`, `addPeerRelay`); `Tox/Overlay/Endpoint.lean` (`new`); `Tox/Overlay/Layer.lean` (`Config.lan`, `layerDeadlines`, `lendRelays`, `callEndpoint`, `handleEvent`, `init`); `Tox/Group/Types.lean` (`Config.udp`); `Tox/Group/Send.lean` (`addRelay`); `Tox/Group/Handlers.lean` (`handleRelays`); `Tox/Session/Layer.lean` (`addContactRelay`, `handleData`); `Tox/Node/Node.lean` (`Options.lan`, `start`); `Tox/Client/Client.lean` (`Options`, `initial`); `Tox/Engine/Engine.lean` (`parseOptions`); `Tox/Engine/tox_engine.h` (option `lan`); `hs-tox/lean/src/Tox/Client/Toxcore/Lean.hs` | `Ip.isNonPublic` blocks `isLan` (including `100.64.0.0/10`), `0.0.0.0/8`, `169.254.0.0/16`, `224.0.0.0/3`, `::`, `fc00::/7`, `ff00::/8`, and `::ffff:`-mapped forms. It leaves `198.18.0.0/15`, `192.0.2.0/24`, `198.51.100.0/24`, and `2001:db8::/32` allowed. `Overlay` wires `allowNonPublic` from `Config.lan` and checks it after `contains` in `addPeerRelay` and `addSharedRelay`. Explicit `addRelay`, `addSavedRelay`, and `lendRelays` stay allowed. `Group` enforces `transport == .tcp` in `Group.Send.addRelay` (covering `Handshake.relay`, `connectThrough`, `addDiscoveredPeer`, and `handleRelays`) and checks `Config.lan` and `p.confirmed` in `handleRelays`. `Lean.hs` passes `optLocalDiscovery` without `&& udp`. See caveats below. | `Test/Io/IoTest.lean` (`addressClassChecks`: "isNonPublic raw mapped loopback", "isNonPublic raw mapped private", "isNonPublic raw mapped zero", "isNonPublic raw mapped multicast", "isNonPublic raw mapped public", "isLanUnicast ...", "isRoutable ...", plus `isNonPublic <s>` and `isPublic <s>`); `Test/Relay/RelaysTest.lean` (`H4 addPeerRelay rejects <label>` and `H4 addSharedRelay rejects <label>` for 10 addresses); "H4 explicit addRelay and reassign allowed"; "H4 lendRelays and group reassign allowed"; "H4 addSavedRelay allows non-public"; "H4 lan=true allows non-public"; "H4 198.18.0.1 allowed"; `Test/Group/ChatTest.lean` "H4 non-public relays rejected when lan is false"; "H4 non-public relays allowed with lan or known endpointRelays key"; "H4 handleRelays requires confirmed peer and tcp transport"; "H4 Handshake.relay ignores non-TCP (UDP) relay"; `Test/Session/SessionsTest.lean` "loopback relay skipped without dhtAddr"; "loopback relay for selfNode kept"; "loopback relay rewritten to dhtAddr IP"; "bug: dataShareRelays ignores UDP entries" |
| H5 | Uncapped NGC `maxpeers` with eager per-peer allocation | Fixed | `Tox/Group/Interface.lean` (`maxPeersCap`); `Tox/Group/Types.lean` (`Config.lan`, `sendCap`, `localCap`, `sharedMaxPeers`, `peerLimit`, `updateReady`, `adjustUnconfirmed`, `insertPeer`, `setPeer`, `modifyPeer`, `erasePeer`); `Tox/Group/Send.lean` (`addPeer`); `Tox/Group/Handlers.lean` (`handleSyncResponse`); `Tox/Group/Delivery.lean` (`unhandshakedAhead`, `unconfirmedAhead`, `unconfirmedUnacked`, `unconfirmedFragmentLimit`, `Delivery`); `Tox/Group/Actions.lean` (`setPeerLimit`); `Tox/Group/Wire.lean` (`valid`); `Tox/Group/Layer.lean` (`indicesValid`, `init`, `collectSizes`); `Tox/Save/Group.lean` (`decodeAt?`); `Tox/Crypto/sodium.c` (`secret_finalize`, `secret_new`) | `maxPeersCap` is 4,096. `Layer.init` and `collectSizes` clamp to `min s.cfg.maxPeers maxPeersCap`. Peer buffers are lazy `BoundedMap` values. Unconfirmed peers are capped at 4 ahead before handshake, 16 ahead after handshake, 64 unacked, and 8,192 fragment bytes. `sodium.c` uses `malloc(32)` and `sodium_memzero`, not `sodium_malloc` or `mlock`. See caveats below. | `Test/Group/ChatTest.lean` "H5 maxPeers 65535 clamped and reported in sizes" (checks `sizes` with `maxPeers := 2`, and `localCap`/`peerLimit` with 65,535); "11 unhandshaked ahead bounded at 4"; "11 unconfirmed ahead bounded at 16"; "11 unconfirmed joiner cannot buffer unsolicited fragments"; "unconfirmed unacked bounded at 64 and syncPeerCursor drains" |
| H6 | NGC moderator list truncation | Fixed | `Tox/Group/Handlers.lean` (`handleModList`); `Tox/Group/Wire.lean` (`modListCodec`); `Tox/Group/Moderation.lean` (`hashOf`); `Tox/Save/Group.lean` (`decodeModerators?`) | `handleModList` uses `modListCodec.decode`, which rejects trailing bytes. It rejects duplicates and hashes only the unpacked moderator keys. `decodeModerators?` checks `bytes.size == count * 32`. | `Test/Group/ChatTest.lean` "H6 modList rejects num_mods 0 with trailing bytes and extra tail"; `Test/Messaging/SaveTest.lean` "group rejects short mod bytes"; "group rejects long mod bytes"; "group rejects 0 mods with non-empty bytes" |
| H7 | NGC plaintext password sent to unconfirmed peers | Partial | `canSendPassword`, `canSendSettings`, `goesFirst`, and `setShared` in `Tox/Group/Types.lean`; `sendInviteRequest`, `sendProof`, `introduce`, `sendSyncRequest`, `pendingPacket?`, and `sendSettings` in `Tox/Group/Send.lean`; `settingsProof` in `Tox/Group/Wire.lean`; `handleUnreliable` and `firePing` in `Tox/Group/Chat.lean` | A peer only gets the plaintext password if it has shown that it knows it, or if it is the founder. A new password resets this for everybody. We go first with members that knew it when we last met, and with members that one of these introduces. Our own clients prove it to each other without sending it. We answer a wrong password with a rejection. Only the founder tells members the new one, because others can have missed that somebody was kicked. See the wire-breaking section below for the remaining gap. | `strangerChecks` in `Test/Group/CrossingTest.lean`: "stranger doesn't get the password", "stranger with a wrong password gets a rejection", "peer with the password gets an invite and our password"; `passwordChangeChecks`: "a closed group rejects a contact with a wrong password", "also if packets get lost"; `kickChecks`: "a member that was away doesn't let a kicked one in", "they don't send the new password to a kicked member"; `searchChecks`: "we hear that our password is wrong, also if the founder finds us first"; `Test/Group/ScriptTest.lean`: random scripts with nodes that try to get in, and a check after every step that no member could send its password to somebody who never had it |
| H8 | NGC empty sanctions list replay | Partial | `handleSanctions` in `Tox/Group/Handlers.lean`; `sanctionsHash`, `credentialsValid`, and `signedByModerators` in `Tox/Group/Moderation.lean`; `syncFlags` in `Tox/Group/Chat.lean` | `sanctionsHash` returns `Hash32.zero` when the list is empty, omitting `version`. Once we have a list, we only take an empty one from the founder or a moderator. A list by a former moderator doesn't count. Fixed-endian `Codec.u32le` and `0xffffffff` to 0 wrap are implemented, so the list is not pinned forever. See the wire-breaking section below. | `emptySanctionsChecks` in `Test/Group/CrossingTest.lean`: "a user can't free observers with an old empty list", "a moderator can"; `Test/Group/ChatTest.lean` "credentials version wraps 0xffffffff to 0 with hasCredentials" |

## Medium (M1-M12)

| ID | Finding | Status | Code | Notes | Tests |
| --- | --- | --- | --- | --- | --- |
| M1 | NGC handshake request replay resets active sessions | Fixed | `Tox/Group/Types.lean` (`PendingRehandshake`); `Tox/Group/Send.lean` (`sendHandshakeOn`); `Tox/Group/Chat.lean` (`openWithPeer`, `stageRehandshake`, `tryPromoteRehandshake`, `handleHandshake`, `handleDataPacket`, `firePing`); `Tox/Group/Layer.lean` (`handleOverlay`) | `stageRehandshake` stores a `PendingRehandshake` with a fresh ephemeral session key (12 s TTL) and replies via `sendHandshakeOn` without changing the active session. `tryPromoteRehandshake` promotes it only when `dataHandshakeAck` (sequence 2 or 3) opens under the staged key. `handleHandshake` ignores `GH_RESPONSE` while handshaked. `joinPublic` in a closed group does not drop an active or confirmed peer. See caveats below. | `Test/Group/ChatTest.lean` "M1 replayed GH_REQUEST keeps active session intact"; "M1 replayed joinPublic GH_REQUEST does not drop peer"; "M1 unsolicited and duplicate GH_RESPONSE ignored"; "M1 real restart rejoins over UDP and relay-only" |
| M2 | NGC private-group `join_type` is peer-controlled | Fixed | `Tox/Group/Wire.lean` (`instance`); `Tox/Group/Types.lean` (`pingInterval`, `previousKeyGraceAfterNew`, `syncRequestLimit`, `syncPeerListLimit`, `syncRetryJitterMs`, `maxSyncRetries`, `maxPeerRelays`, `Chat.connectedAt`, `privacy`, `isOpen`, `isKnownPeer`, `recordIntroduced`, `eraseIntroduced`, `forgetKicked`, `peerBySig?`); `Tox/Group/Send.lean` (`removePeerQuiet`, `armSyncRetry`, `sendSyncRequest`); `Tox/Group/Handlers.lean` (`handleSyncRequest`, `handleSyncResponse`, `handlePeerInfo`, `handleKick`); `Tox/Group/Chat.lean` (`handlePing`, `handleHandshake`, `handleContactAccepted`, `handleContactProbeResponse`, `handleProbe`, `handleAnnounces`, `fireLoadPeers`, `fireSyncRetry`); `Tox/Group/Actions.lean` (`makeJoining`, `rejoin`, `leave`) | The `Handshake` codec enforces `join ≤ joinPrivate` (1). When `hasShared && !isOpen`, `handleHandshake` rejects unknown senders with `joinPublic` or `!isKnownPeer sender now` (checks `peers`, `saved` up to 100, `timedOut` up to 12, and `introduced` up to 64 within 60 s) before it adds a peer. We answer one unknown sender after a contact asked us about the group (`askedAt`), but only to tell it why it can't get in (`Peer.stranger`). `forgetKicked` drops kicked peers from `introduced`, `saved`, and `timedOut` whether they were online or offline when kicked. See caveats below for the 12 s sync delay, `syncRetry`, `introduced`, and `!hasShared`. | `Test/Group/ChatTest.lean` "M2 Handshake codec rejects join > 1"; "M2 closed group rejects uninvited joinPrivate"; "responder skips stamping lastSyncResponse on rate-limited syncPeers"; "requester retries unanswered syncPeers with jitter and clears on reply"; "closed-group M2 remembers introduced peers for 60 s and forgets on kick"; "M2 closed group ignores handshakes of strangers"; "M2 kick of offline member clears saved and timedOut and blocks rejoin" |
| M3 | NGC custom packets delivered from unconfirmed peers | Fixed | `Tox/Group/Handlers.lean` (`handleCustom`, `handleData`); `Tox/Group/Chat.lean` (`handleUnreliable`) | Both `handleCustom` and the unreliable branch in `Chat.lean` require `p.confirmed` for `dataCustom` and `dataCustomPrivate`. | `Test/Group/ChatTest.lean` "M3 unconfirmed custom packets rejected (unreliable and reliable)" |
| M4 | Invalid `Tox_User_Status` value accepted | Absent by type | `Tox/Messaging/Interface.lean` (`UserStatus`, `toUInt8`, `ofUInt8?`); `Tox/Messaging/Layer.lean` (`handleOnlinePacket`); `Tox/Engine/Engine.lean` (`parseOp`); `Tox/Save/Save.lean` (`savedContact`, `decode?`) | `UserStatus` has only `.none`, `.away`, and `.busy` (0 to 2). `ofUInt8?` returns `none` for 3 and above. `dataUserStatus` drops invalid bytes, engine op 66 returns `false`, and save loading defaults invalid bytes to `.none`. | `Test/Messaging/MessagingLayerTest.lean` "invalid UserStatus 3 emits no event" (also sends 255 and `[2, 0]`); "incoming profile validation"; `Test/Messaging/SaveTest.lean` "typeStatus byte 3 defaults to none"; "typeStatus byte 255 defaults to none"; `Test/Engine/EngineTest.lean` "step op 66 status 256"; "bad status" (sends 7 at `:743`) |
| M5 | Reused NGC slot treats friend 0 as invited | Absent by type | `Tox/Group/Layer.lean` (`State.chats`, `erase`); `Tox/Group/Types.lean` (`Chat.introduced`); `Tox/Group/Actions.lean` (`fromSaved`, `found`, `makeJoining`); `Tox/Framework/Timed.lean` (`TimerQueue`) | `chats` is a `TimerQueue` (`Std.TreeMap`) keyed by `GroupId` and erased on delete. `invited` starts empty on each new chat and is keyed by identity public key, not by a friend slot index. | `Test/Group/ChatTest.lean` "M5 recreated group has empty invited list" |
| M6 | TCP relay `lock_count` leak and `sleep_count` underflow | Absent by type | `Tox/Overlay/Relays.lean` (`onlySleepers`, `armSettleIfDue`, `fireEntry`); `Tox/Overlay/RelayConnection.lean` (`onlinePeers`, `setOnline`, `handlePacket`) | There are no `lock_count` or `sleep_count` fields. `onlySleepers` and `canPrune` derive directly from `connection.onlinePeers` and each peer's `asleep` flag. `RelayConnection` rejects duplicate or occupied `connectionResponse` frames, clears `byId` on ID 0, and sends `.disconnected id` for late responses on unknown peers. | `Test/Relay/RelaysTest.lean` "M6 duplicate connectionResponse does not leak"; "connectionResponse on occupied ID sends no disconnect"; "M6 duplicate connectionResponse does not block sleep"; "connectionResponse 0 unassigns peer" |
| M7 | Empty group announce poisons announce responses | Fixed | `Tox/Wire/Announce.lean` (`valid`, `codec`, `listCodec`); `Tox/OnionRouter/Announce.lean` (`StoredGroupAnnounce`, `GroupEntry`, `groupLive`, `setOwnGroup`, `liveEntryCount`, `liveGroupCount`, `find?`, `addGroupAnnounce`, `groupAnnounces`); `Tox/Rendezvous/Layer.lean` (`handleAnnounceResponse`); `Tox/Group/Send.lean` (`makeAnnounce`, `flushSyncPeers`); `Tox/Group/Handlers.lean` (`handleSyncResponse`); `Tox/Group/Chat.lean` (`handleAnnounces`) | `addGroupAnnounce` rejects `!p.announce.valid` before mutating identity entries. It stores one `StoredGroupAnnounce` per member with its own `seenAt` (60 s expiry). `listCodec.encode` is total. `Rendezvous` filters incoming announces by `valid` and skips empty events, and `Group` checks `valid` too. `GroupAnnounce.codec` itself still decodes empty entries. | `Test/Onion/AnnounceTest.lean` "invalid empty group announce does not mutate"; "addGroupAnnounce rejects empty announce"; "stale group member hidden on read at 60 s"; "stale group member pruned on insert at 60 s"; `Test/Rendezvous/RendezvousTest.lean` "mixed 0x88 filters out invalid group announces"; "all-invalid 0x88 emits no groupAnnounces event"; `Test/Base/CodecTest.lean` "GroupAnnounce empty invalid" |
| M8 | DHT public key squatting | Partial | `Tox/Session/Types.lean` (`maxDhtClaimants`, `Config.nodeIdTimeout`, `KnownNode`, `DhtIndex`, `canClaimDht`, `sessionsByGuess`, `sessionByGuess?`); `Tox/Session/Layer.lean` (`removeEndpointPeerIfSole`, `attachNodeId`, `detachNodeId`, `keepRelayEndpoint`, `adoptNodeIdQuiet`, `moveNodeId`, `claimVerifiedNode`, `handleCookieResponse`, `finishUnconfirmed`, `handleHandshake`, `respondNoiseInit`, `handleNoiseInit`, `tryNoiseResponse`, `handleNoiseResponse`, `handleOverlay`, `handleRendezvous`); `Tox/Rendezvous/Interface.lean` (`Op`); `Tox/Rendezvous/Layer.lean` (`applyNodeId`, `handleCoreCall`); `Tox/Conference/Chat.lean` (`addSession`, `handlePeers`); `Tox/Conference/Layer.lean` (`handleDirect`) | Up to `maxDhtClaimants` (4) unverified peers may share one node ID. A verified classic `0x1a` or Noise `0x1c` handshake calls `claimVerifiedNode`, detaches rivals, and calls `Rendezvous.Op.clearNodeId`. Rejected `Rendezvous.Event.nodeId` announcements now resync `Rendezvous` back to the prior node ID or clear it. See the partial-items section below for the four remaining gaps. | `Test/Session/SessionsTest.lean` "item 6a: unauthenticated claim keeps first owner"; "item 6a: claimants stay without node ID"; "item 6a: releasing claimants keeps owner in overlay"; "item 6a: owner stays online and delivers messages"; "item 6a: claiming self node ID rejected"; "item 6b: verified 0x1a displaces previous owner cleanly"; "item 6b: releasing displaced owner keeps endpoint peer"; "item 6b: new owner delivers messages"; "item 6c: verified 0x1a on routed relay keeps endpoint entry"; "bug: M8 mismatched relay peer drops stale endpoint entry"; "bug: M8 unverified claimants coexist and displace on verify"; "bug: M8 rejected Rendezvous nodeId clears Rendezvous nodeId"; `Test/Rendezvous/RendezvousTest.lean` "clearNodeId clears nodeId and DHT send state only"; "clearNodeId preserves replay protection and stops routing"; "setNodeId after clearNodeId routes promptly" |
| M9 | NGC `GP_PING` IP reflection and `GR_ACK_REQ` amplification | Fixed | `Tox/Group/Chat.lean` (`handlePing`, `handleUnreliable`, `recordAuth`, `handleDataPacket`); `Tox/Group/Send.lean` (`setPeerAddr`, `withRelay`); `Tox/Group/Delivery.lean` (`nackSlotCooldown`, `nackBurst`, `nackRefillInterval`, `Unacked.lastNackAt`, `Delivery.nackBucket`, `takeNack?`); `Tox/Base/Time.lean` (`TokenBucket`, `take`); `Tox/Overlay/Endpoint.lean` (`updateAddr`, `send`); `Tox/Overlay/Interface.lean` (`groupEndpointParams`) | `handlePing` and `setPeerAddr` ignore updates when `p.route == some .udp`. While direct UDP is inactive, `handlePing` also checks `addr.isRoutable (c.cfg.lan || c.selfAddr.any (·.ip.isLan))` so WAN peers cannot inject non-public or port-0 addresses. `setPeerAddr` reads back `EndpointOp.peerAddr`, and `Endpoint.PeerEntry.updateAddr` protects active slots. `Delivery.takeNack?` enforces a 200 ms per-slot cooldown plus a `TokenBucket` (burst 8, refill 50 ms). See caveats below for relayed public UDP probes and spoofed source IPs. | `Test/Group/ChatTest.lean` "M9 GP_PING addr and setPeerAddr ignored on active UDP"; "M9 GR_ACK_REQ cooldown and token bucket enforced"; "M9 WAN handlePing ignores non-public and port-0 ping.addr"; "11 unreliableAck resend request does not pin unconfirmed slot"; `Test/Relay/RelaysTest.lean` "3a group active route kept"; "3a group active addr kept"; "3a active route kept on wan2"; "3a active addr not overwritten"; "3a send stays on active addr"; "3a active setPeerAddr keeps relay asleep" |
| M10 | Cookie-request rate-limit starvation | Fixed | `Tox/Session/Cookie.lean` (`answerM`); `Tox/Session/Layer.lean` (`handleCookieRequest`) | We answer every valid request, so there is no limit that a stranger could use up. An answer costs about as much as the one to a DHT ping. `SessionPacket` `0x18` enforces the exact length of 145 bytes. | `Test/Session/SessionsTest.lean` "bug: M10 contacts connect during a flood of cookie requests"; `Test/Session/CookieTest.lean` "cookie request of the wrong length" |
| M11 | NGC unlocked-topic observer bypass | Fixed | `Tox/Group/Handlers.lean` (`topicValid`, `handleTopic`, `handleData`) | Follows audit option 2. `handleTopic` requires `p.confirmed`, `p.awaitingSync`, or `c.state == .connecting`. `topicValid` requires `info.setter.boxKey`, rejects observer senders, and checks `isObserver` on the setter's box key, `peerBySig?`, and self. A joiner connected only to an observer misses an unlocked topic. | `Test/Group/ChatTest.lean` "M11 unlocked topic observer bypass rejected" |
| M12 | NGC unlocked-topic `UINT32_MAX` version lock-out | Fixed | `Tox/Group/Handlers.lean` (`topicValid`); `Tox/Group/Actions.lean` (`changeTopic`, `changeSettings`, `setTopic`) | Follows audit option 1 and removes the 12 s `connectedAt` wildcard. Unlocked topics require `info.version == c.topicLockValue`, or `topicLockValue + 1` (when below `0xffffffff`) from the founder. Locked topics require `canModerate` and `info.version ≥ c.topicVersion`. `changeTopic` fails with `.full` at `0xffffffff`, and `changeSettings` guards `state.version == 0xffffffff`. A topic arriving before `shared_state` waits for the next sync. | `Test/Group/ChatTest.lean` "M12 unlocked topic UINT32_MAX and version wrap rejected" |

## Low (L1-L15)

| ID | Finding | Status | Code | Notes | Tests |
| --- | --- | --- | --- | --- | --- |
| L1 | NGC handshake mutates state before signature-key check | Fixed | `Tox/Group/Chat.lean` (`handleHandshake`) | `(KeyPairPub.mk sender h.sig).valid` runs right after `keyOpen`. It runs before DH, `addPeer`, and any peer mutation. Only lazy `decayConnections` runs earlier. | `Test/Group/ChatTest.lean` "L1 invalid sig key leaves peer state untouched" |
| L2 | Stale trailing bytes in NGC password and nick | Absent by type | `Tox/Group/Wire.lean` (`paddedRaw`, `padded`, `codec`, `SignedShared`); `Tox/Group/Types.lean` (`Peer.status`, `Chat.status`, `Chat.moderation`); `Tox/Group/Actions.lean` (`setNick`, `setPassword`); `Tox/Group/Send.lean` (`passwordField`, `sendInviteRequest`, `selfInfo`) | `password` and `nick` are variable-length values replaced as a whole. `paddedRaw.put` pads with fresh `WireBytes.zeros`. `SignedShared.raw` keeps a remote founder's exact signed bytes only for forwarding. | `Test/Group/ChatTest.lean` "L2 shortened password and nick are zero-padded"; "SignedShared preserves non-canonical padding" |
| L3 | Disconnect sent for unregistered TCP relay slot | Absent by type | `Tox/Overlay/RelayConnection.lean` (`PeerConnection`, `disconnectPeer`, `handlePacket`); `Tox/RelayServer/Layer.lean` (`removeConnection`) | `PeerConnection.id` is `Option UInt8`. `disconnectPeer` sends `.disconnected id` only when `id` is `some`. A late `connectionResponse` for a disconnected peer sends `.disconnected id` to clear the server connection. `RelayServer.removeConnection` ignores unknown and reserved IDs. | `Test/Relay/RelaysTest.lean` "L3 unroute pending sends no disconnect"; "L3 unroute unknown sends no disconnect"; "late connectionResponse sends disconnect and clears server route"; "late connectionResponse below firstConnectionId ignored"; `Test/Relay/RelayTest.lean` "unknown and reserved disconnect ignored" |
| L4 | TCP client dispatches data for inactive connection IDs | Fixed | `Tox/Overlay/RelayConnection.lean` (`disconnectPeer`, `handlePacket`); `Tox/Wire/Relay.lean` (`maxOobData`) | `.data` looks up `byId.get? id` and requires `(peerConnections.get? peer).any (·.online)`, ignoring both unassigned and offline connection IDs instead of routing to slot 0 or dispatching before `.connected` / after `.disconnected`. `.disconnected` keeps `id` registered with `online = false` for the same peer, matching c-toxcore status 1. Inbound `.oobReceive` also closes the connection if empty or over `maxOobData` (1,024 bytes). | `Test/Relay/RelaysTest.lean` "data on registered offline route is ignored"; "data after route disconnect is ignored"; "unassigned data ignored"; "empty data closes connection"; "inbound OOB 1024 accepted"; "inbound OOB 1025 closes connection" |
| L5 | Unbounded UDP and TCP receive loops | Partial | `Tox/Node/Node.lean` (`step`); `Tox/Client/Client.lean` (`loop`); `App/DhtNode.lean` (`step`, `iterate`, `loop`); `Tox/Io/Tcp.lean` (`maxRead`, `eventCapacity`, `new`, `tell`, `tellWait`, `reader`, `serve`, `acceptAll`); `Tox/Io/Proxy.lean` (`maxHttpHeader`, `parseHttpReply`, `recvReply`); `Tox/Wire/Relay.lean` (`maxZeroFrames`, `RelayChannel.zeroFrames`, `read`); `Tox/Engine/Engine.lean` (`defaultClientWindow`, `parseOp`); `Tox/Engine/tox_engine.h` (`streamData`); `hs-toxcore/native/Tox/Application/Sockets.hs`; `hs-toxcore/src/Tox/Application/Proxy.hs`; `hs-tox/lean/src/Tox/Client/Toxcore/Lean.hs` | `Node.step` handles one `Io.Event` per step, and the loops check timers between arrivals. `Io/Tcp.lean` caps reads at 16,384 bytes and bounds `events` at 1,024. `hs-toxcore` reads at most 4,096 bytes. `RelayChannel.read` closes a stream after `maxZeroFrames` (64) consecutive zero-length frames, and Engine op 5 enforces a 65,536-byte chunk cap. See the partial-items section below for the two remaining gaps. | `Test/Io/IoTest.lean` "tcp events bounded"; "tcp flushAndClose while full prompt"; `Test/Relay/RelayTest.lean` "L5: a few zero-length frames are skipped cleanly"; "L5: excessive consecutive zero-length frames mark channel broken"; `Test/Engine/EngineTest.lean` "step op 5 streamData at 65536 accepted"; "step op 5 streamData above 65536 rejected" |
| L6 | Stale `friend_connection_id` after switching NGC group to private | Absent by type | `Tox/Group/Send.lean` (`stopSearch`, `applyPrivacy`); `Tox/Group/Layer.lean` (`releaseResources`); `Tox/Rendezvous/Types.lean` (`Core.groups`); `Tox/Rendezvous/Layer.lean` (`handleCoreCall`) | There is no `friend_connection_id`. `searchGroup` and `stopGroup` use a separate `groups` `TimerQueue` keyed by `GroupId`. `stopSearch` clears `searching := false`. | `Test/Rendezvous/RendezvousTest.lean` "handleNodeId ignores group search keys"; "stopGroup removes entry"; `Test/Group/ChatTest.lean` "L6 open-to-closed-to-leave stops search and removes group cleanly" |
| L7 | Uncapped `GROUP_INVITE` name length | Fixed | `Tox/Group/Wire.lean` (`nameTail`); `Tox/Group/Interface.lean` (`maxName`) | `ContactPacket.nameTail` caps decoded invite names at `maxName` (48) by truncating to `min stop (pos + maxName)` rather than rejecting the invite. | `Test/Group/ChatTest.lean` "invite name bounded to maxName" |
| L8 | Conference thaw bypasses `MAX_GROUP_PEERS` | Absent by type | `Tox/Conference/Interface.lean` (`maxPeers`); `Tox/Conference/Chat.lean` (`Chat.peers`, `noteActive`) | `peers` has type `BoundedArray maxPeers (Member β)` with `maxPeers = 1024`. `noteActive` inserts through `BoundedArray.push` and returns `(g, none)` when full. | `Test/Conference/ConferenceTest.lean` "maxPeers blocks thaw, rejoin, and inviteAccept without side effects"; "offline peer thaws once a slot opens" |
| L9 | Group probe replies while leaving | Fixed | `Tox/Group/Chat.lean` (`handleContactProbeResponse`, `handleProbe`); `Tox/Group/Types.lean` (`active`) | `handleProbe` requires `c.active && c.canAdmit`. `active` is true only for `.connecting` and `.connected`, so `.leaving`, `.disconnected`, and deleted chats stay silent. | `Test/Group/ChatTest.lean` "L9 no probe reply while leaving" |
| L10 | Stale `tcp_connection_num` on NGC peer deletion | Absent by type | `Tox/Group/Send.lean` (`remember`, `removePeerQuiet`); `Tox/Overlay/Endpoint.lean` (`removePeer`); `Tox/Overlay/Relays.lean` (`removePeer`, `setPeerAsleep`) | There is no `tcp_connection_num` or `pending_delete`. `removePeerQuiet` calls `EndpointOp.removePeer` (keyed by member public key) and erases the peer right away. | `Test/Group/ChatTest.lean` "exit ACK sent before removePeer"; "L10 peer deletion removes endpoint peer immediately and next peer joins cleanly" |
| L11 | Zeroed onion friend slot read after deletion | Absent by type | `Tox/Rendezvous/Types.lean` (`Core.contacts`); `Tox/Rendezvous/Layer.lean` (`applyNodeId`, `handleCoreCall`); `Tox/Node/Node.lean` (`step`) | `contacts` is a `TimerQueue` keyed by public key and erased on `unwatch`, with no zeroed slots. `Node.step` delivers rendezvous events to `Session` only after `Rendezvous` returns, and `askNode` reads the immutable `announce.key`. | `Test/Rendezvous/RendezvousTest.lean` "unwatch after dhtpk removes contact and timers"; "dhtpk ignored while unwatched"; "rewatch starts with clean state"; "rewatch ignores stale lookup reply and accepts fresh dhtpk" (does not assert on `askNode` directly) |
| L12 | No cooldown on failed NGC key-rotation requests | Fixed | `Tox/Group/Types.lean` (`handshakeInterval`, `keyRotationInterval`, `keyRotationAttemptCooling`, `canAcceptKeyRotation`, `peerDeadlines`); `Tox/Group/Handlers.lean` (`handleKeyRotation`, `keyRotationBlocked`); `Tox/Group/Send.lean` (`tryStartKeyRotation`) | A separate `lastKeyRotationAttempt` field enforces `keyRotationCooldown` (150 s) on failed DH for both `flag == 0` and `flag == 1`. `lastKeyRotation` stays untouched for the 312 s rotation timeout. `keyRotationBlocked` mirrors this via `canAcceptKeyRotation`. `sodium.c` also uses `malloc(32)`, not `sodium_malloc`. | `Test/Group/ChatTest.lean` "L12 failed key rotation uses separate cooldown" |
| L13 | NGC invite confirmation accepts own public key | Fixed | `Tox/Group/Chat.lean` (`connectThrough`, `handleContactAccepted`, `handleContactConfirmed`, `handleContactProbeResponse`); `Tox/Group/Send.lean` (`addPeer`); `Tox/Group/Layer.lean` (`handleCall`) | `handleContactAccepted` rejects `key == c.selfKey.encryption` before erasing `contact` from `c.invited`. `handleContactConfirmed`, `handleContactProbeResponse`, and `addPeer` also reject `selfKey.encryption`. | `Test/Group/ChatTest.lean` "L13 self key rejected in invite accept and confirm" |
| L14 | Restored locked NGC topic skips moderator check | N/A | `Tox/Group/Actions.lean` (`fromSaved`); `Tox/Save/Group.lean` (`decodeModerators?`, `decodeAt?`) | The private `GC_State` API (`gc_get_state` and `gc_group_join_as`) is not implemented. Section-7 saved-group restore skips saved signature checks in `decodeAt?` (`Tox/Save/Group.lean` (`decodeModerators?`)) and does not check `moderation.canModerate` in `fromSaved` (`Tox/Group/Actions.lean` (`fromSaved`)). | None (N/A). `Test/Messaging/SaveTest.lean` "group accepts exact max field sizes and empty bin mods" and "group accepts redundant nameLen, selfPub, and signature" exercise unchecked section-7 decode. |
| L15 | Unvalidated saved NGC self role and status | Absent by type | `Tox/Save/Group.lean` (`decodeAt?`, `decodeEntries?`); `Tox/Group/Interface.lean` (`Role`, `toUInt8`, `ofUInt8?`, `Status`) | Decoding uses `MsgPack.u8?` with `Role.ofUInt8?` (0 to 3) and `Status.ofUInt8?` (0 to 2). Invalid group entries return `none` and are kept in `unread`. | `Test/Messaging/SaveTest.lean` "group rejects role 4"; "group rejects role 256"; "group rejects status 3"; "group rejects status 256"; `Test/Engine/EngineTest.lean` "step op 41 status 3"; "step op 41 status 256"; "step op 44 role 4"; "step op 44 role 256" |

## Non-security bugs (B1-B10)

| ID | Finding | Status | Code | Notes | Tests |
| --- | --- | --- | --- | --- | --- |
| B1 | `GR_ACK_REQ` resends empty slot 0 | Absent by type | `Tox/Group/Delivery.lean` (`Delivery.sendSequence`, `Delivery.unacked`, `maxSeq`, `hasRoomFor`, `unacked?`, `takeNack?`); `Tox/Group/Chat.lean` (`handleUnreliable`) | `unacked` is a sparse `BoundedMap`. `sendSequence` starts at 1 and cannot exceed `maxSeq`. `takeNack?` and `unacked?` return `none` for 0. | `Test/Group/ChatTest.lean` "B1 GR_ACK_REQ for seq 0 sends nothing" |
| B2 | Conference AV relay echoes to slot 0 | Fixed | `Tox/Conference/Chat.lean` (`relayUnreliable`); `Tox/Conference/Layer.lean` (`handleUnreliable`) | `relayUnreliable` filters `l.online && some l.peer != except`. It folds `nearest` and `furthest` from `none` and deduplicates `furthest` against `nearest`. | `Test/Conference/ConferenceTest.lean` "B2: 3-peer AV unreliable relay does not echo back to sender" |
| B3 | Self-`memcpy` in `gc_set_topic` | Absent by type | `Tox/Group/Actions.lean` (`changeTopic`, `changeSettings`); `Tox/Crypto/sodium.c` (`tox_secret_of_bytes`, `tox_secret_to_bytes`, `noise_hkdf`, `tox_noise_mix_key`, `tox_noise_split`); `Tox/Engine/engine.c` (`make_bytes`, `copy_reply`) | `changeTopic` passes an immutable `ByteArray`. All 12 C `memcpy` calls in `Tox/` (10 in `sodium.c`, 2 in `engine.c`) copy between distinct fresh heap buffers or distinct local stack arrays. | `Test/Group/ChatTest.lean` "relock keeps topic" (functional only; no C `memcpy` wrapper test; absent by type) |
| B4 | `dht_addfriend` wraps `num_friends` | Absent by type | `Tox/Overlay/Dht.lean` (`Dht.tableRandomAt`, `closest`, `addSearchWith`); `Tox/Framework/Timed.lean` (`TimerQueue`, `empty`, `size`) | `searches` is a `TimerQueue` (`Std.TreeMap`) with a `Nat` size and no `UInt16` counter. | None; absent by type (no 65,536-search test). |
| B5 | `friend_connection` wraps `lock_count` | Absent by type | `Tox/Session/Types.lean` (`PeerEntry.messagingUsed`, `PeerEntry.conferenceUsers`); `Tox/Session/Layer.lean` (`handleCall`) | `messagingUsed` is `Bool` and `conferenceUsers` is `Nat` (arbitrary precision with saturating subtraction). | `Test/Session/SessionsTest.lean` "conference over-release cannot drop messaging"; "messaging release closes and kills peer" (no wrap test past 65,535; absent by type) |
| B6 | `break_files` leaves `num_sending_files` non-zero | Absent by type | `Tox/Messaging/Files.lean` (`size`, `hasWantingChunk`); `Tox/Messaging/Layer.lean` (`OnlineState.files`, `ContactStateData`, `putContact`, `requestChunks`, `goOffline`, `handleReliable`) | There is no separate counter (`Files.size` counts the entries). `files` lives only in `ContactStateData.online`. `goOffline` drops `OnlineState`, `putContact` clears `waitingContacts`, and reconnect starts from `Files.empty f.nextFileId`. `requestChunks` returns early when `!hasWantingChunk` and breaks on `!progress`. | `Test/Messaging/MessagingLayerTest.lean` "down cancels waiting file transfers"; "FileId never reused across disconnect and delete"; `Test/Messaging/FilesTest.lean` "the contact kills" |
| B7 | Deleted conference matches all-zero ID | Absent by type | `Tox/Conference/Chat.lean` (`State.chats`, `State.byId`, `find?`, `getChat?`, `putChat`, `eraseChat`); `Tox/Conference/Layer.lean` (`handleClientCall`) | `eraseChat` removes the chat from both `chats` (`TimerQueue`) and `byId` (`TreeMap`) on `leave`. There are no zeroed `NONE` slots. | `Test/Conference/ConferenceTest.lean` "B7: deleted conference does not match all-zero ID" |
| B8 | Reused conference slot drops offline peers | Absent by type | `Tox/Conference/Interface.lean` (`maxOffline`, `maxOfflineCap`); `Tox/Conference/Chat.lean` (`Chat.offline`, `Chat.offlineLimit`, `freeNumber`); `Tox/Conference/Layer.lean` (`handleClientCall`) | `create` and `join` always build a fresh `Chat` record, even when `freeNumber` reuses a `UInt16`. `offline` starts empty (type cap `maxOfflineCap` = 1,024) and `offlineLimit` defaults to `maxOffline` (128). | `Test/Conference/ConferenceTest.lean` "B8: rejoined conference resets offline list and default limit"; "init caps at maxOfflineCap, keeps default 128, and aligns with toSaved"; "offline list respects default 128 and raised limit, and disabled stubs match" |
| B9 | Conference title length truncates modulo 256 | Absent by type | `Tox/Conference/Interface.lean` (`maxTitleLength`); `Tox/Conference/Wire.lean` (`boundedLitRest`); `Tox/Conference/Layer.lean` (`handleClientCall`); `Tox/Save/Conference.lean` (`encodeOne`, `decodeAt?`) | `ByteArray.size` is `Nat`, not `UInt8`. `boundedLitRest 1 maxTitleLength` (128) rejects oversized `Direct.title` and `MessageBody.title`. Save encoding clamps to 128 before `.toUInt8`, and save decoding rejects lengths over 128. | `Test/Conference/ConferenceTest.lean` "B9: 260-byte Direct.title and MessageBody.title are rejected"; "directTitle rejects empty and oversized"; `Test/Messaging/SaveTest.lean` "conf rejects titleLen 129"; "conf encodeOne truncates title and name to 128" |
| B10 | Bind loop wraps when `port_to` is 65,535 | N/A | `Tox/Io/Udp.lean` (`«open»`); `Tox/Io/Tcp.lean` (`listenPort`, `listen`); `hs-tox/lean/src/Tox/Client/Toxcore/Lean.hs`; `hs-toxcore/native/Tox/Application/Sockets.hs` | lean-toxcore has no port-range bind loop. It binds a single `port : UInt16`. In hs-tox, `[firstPort .. lastPort]` on `Word16` uses Haskell `Enum` and stops at 65,535 without wrapping, and `openDatagrams` recurses over that finite list. | None (N/A; no port-65,535 bind test). |

## Wire-breaking items

Under `doc/design.md`, we record why the protocol requires each kept
finding and which extension removes it.

- **H7 (plaintext NGC password).** We send `passwordField` in plaintext in
  `dataInviteRequest`, `dataPeerInfoResponse`, and `dataSyncRequest`. A newcomer
  goes first, and anyone can announce itself for a public group. A member sends
  a password that its user entered to all members that it remembers, and in an
  open group to all that it contacts. One of them can have been kicked. Between
  members with the same settings, `unreliableProof` replaces the password.
  c-toxcore requires those bytes to verify and join a password-protected group,
  so dropping them breaks interop. Removing the rest requires a negotiated NGC
  protocol extension that replaces the plaintext password with a PAKE. No such
  extension exists yet.
- **H8 (empty NGC sanctions list replay).** `sanctionsHash` returns
  `Hash32.zero` for an empty list and omits `version`. c-toxcore peers compute
  and verify the same all-zero digest, so an attacker can still replay a signed
  empty list with a higher version to a newcomer that has no list yet. Removing
  this requires a new or versioned NGC sanctions-hash extension that hashes the
  fixed-endian `version` with SHA-256 even when the list is empty, and rejects
  legacy all-zero hashes. No such extension exists yet.

## Remaining partial items

### H3: Unbounded TCP relay sockets

All core gaps from the c-toxcore audit are closed. The core checks for a free
slot before dialling, caps `addSharedRelay`, `addPeerRelay`, `lendRelays`,
explicit `addRelay`, and startup `addSavedRelay` at `maxTotalRelays` (256),
bounds `stateSizes` limits for `group.relays` and `streams` by `maxTotalRelays`,
resets `forwardedRelays` on `Session.detachNodeId`, and drops unassigned new
relays when `keptRelays` (3) others are connected. Until then, `maxRelays` (64)
bounds them, also when contacts tell us many relays and leave. `addSharedRelay`
only dials while fewer than three relays are connected or new. H3 stays Partial
because neither I/O host can cancel an in-flight OS connect:

- Lean 4.35 `Std.Internal.UV.TCP` exposes `cancelRecv` and `cancelAccept`, not
  `cancelConnect`. `Io/Tcp.lean` uses `raceStop` to shut down late sockets
  after `stop` closes, so the OS file descriptor stays open until the kernel
  connect or DNS lookup finishes.
- `Lean.hs` also does not cancel an in-flight `Sockets.connect` on
  close.
- `maxTotalRelays` defaults to 256, while the audit suggests 64 (each endpoint
  uses 64).

### M8: DHT public key squatting

`DhtIndex` lets up to `maxDhtClaimants` (4) unverified peers share a node ID.
`handleCookieResponse` matches `cookieEcho` across `sessionsByGuess`. Once a
peer finishes a verified `0x1a` or `0x1c` handshake, `claimVerifiedNode`
detaches the other claimants and calls `Rendezvous.Op.clearNodeId`. When
`moveNodeId` rejects an unverified `Rendezvous.Event.nodeId` (`handleRendezvous`
in `Tox/Session/Layer.lean`), `Session` now calls `setNodeId` or `clearNodeId`
so `Rendezvous` does not keep the rejected node ID. Four gaps remain:

- Four unverified claimants still block a fifth peer's outgoing claim, even over
  UDP. Each claim stays for up to `nodeIdTimeout` (122 s) and can be refreshed
  at `handleRendezvous` in `Tox/Session/Layer.lean`.
- Co-claimants share one `Overlay` node-endpoint entry. That entry holds one
  6-relay budget and one unauthenticated address slot. It also fans out
  `nodePeerRoute` to all claimants.
- `keepRelayEndpoint` (`Tox/Session/Layer.lean`) keeps the endpoint
  entry when a verified packet arrives on `.relay _ peer` with `peer == node`.
  `Endpoint.authRelay` cannot reassign a relay after `removePeer` disconnects
  it, so stale relays and addresses from displaced claimants stay in that entry.
- A full fix needs proof of possession of the DHT secret key in DHT-key
  announcements, which is a wire-breaking change.

### L5: Unbounded UDP and TCP receive loops

`Node.step` processes one `Io.Event` per step. `Client.loop`, `DhtNode.loop`,
and `Lean.hs` `running` check and run timers between single arrivals. In Lean
4.35, `Std.Async.Selectable.one` shuffles selectors on each poll and register
for fairness. `Io/Tcp.lean` caps each read at `maxRead` (16,384 bytes) and
bounds `events` at `eventCapacity` (1,024). `reader` and `acceptAll` use
`tellWait` for back-pressure, while `.closed` uses non-blocking `tell`. Proxy
leftover bytes are at most 4,095 bytes in both `Io/Proxy.lean` and
`hs-toxcore`. Native TCP reads in `hs-toxcore` are capped at `readSize` (4,096
bytes). `RelayChannel.read` marks the channel broken after `maxZeroFrames` (64)
consecutive zero-length frames, and Engine op 5 (`streamData`) enforces a hard
65,536-byte chunk cap. In `Lean.hs`, `receiving` and `listening` also sleep
`readRetryDelay` (10 ms) and `acceptRetryDelay` (1 s) after an `IOException` so
a lasting failure does not spin. Two gaps remain:

- `RelayChannel.read` decodes all complete non-zero frames in one chunk during a
  single step (`fuel = total`). One 16 KiB read holds up to 819 20-byte
  `connected` or `disconnected` frames, or up to 862 19-byte empty
  `onionResponse` or `data` frames before `RelayConnection` rejects empty data.
- In `hs-tox`, the `loopJobs` and `loopEvents` `TQueue` values in `Lean.hs` are
  unbounded, so a fast TCP or UDP sender gets no read-side back-pressure.

## Caveats on fixed and N/A items

- **H4 (stored relays and defaults).** `Session.addContactRelay` still stores
  non-public relays in `l.relays` (up to 24), though `Overlay` does not dial
  them when `lan` is false and they are not re-shared. `Group.Send.addRelay` now
  enforces `transport == .tcp` across all group relay paths (`Handshake.relay`,
  `connectThrough`, `addDiscoveredPeer`, and `handleRelays`). When `lan` is
  false and a relay is non-public, `Group.Send.addRelay` looks up the local
  `NodeInfo` in `endpointRelays` or `sharedRelays`, and saves it only when it is
  in `endpointRelays`. `Client.Options.localDiscovery` defaults to `true`, while
  `Node.Options.lan` defaults to `false`. `tools/c_interop_test.sh` and
  `tools/dht_node_test.sh` pass `--local-discovery` or `--lan` for local-relay
  interop tests.
- **H5 (cap value and unconfirmed peers).** `maxPeersCap` is 4,096, above the
  audit's 1,024 candidate. `setPeerLimit`, `SharedState.valid`, and
  `Save/Group` still accept values up to 65,535 and clamp them locally.
  `addPeer` allows confirmed plus unconfirmed peers up to `2 * peerLimit`,
  bounded by `localCap`, and reads the cached O(1) `unconfirmedCount` field
  (maintained in `insertPeer`, `setPeer`, and `erasePeer` in
  `Tox/Group/Types.lean`, and checked in the test-only `indicesValid`
  helper in `Tox/Group/Layer.lean`; `confirmedCount` in
  `Tox/Group/Types.lean` still folds over `peers`).
- **M1 (staged re-handshake limits).** Each peer has one `pendingRehandshake`
  slot, so a replayed old `GH_REQUEST` with a different session key can keep a
  real rejoin out (not the active session). `stageRehandshake` replaces it at
  most every 3 seconds (`handshakeInterval`). `handleOverlay` in
  `Tox/Group/Layer.lean` drops `.data` packets on unassigned OOB routes, and
  `stageRehandshake` defers relay assignment, so a restarted peer reachable only
  via an unassigned OOB relay cannot deliver `dataHandshakeAck` until the old
  session expires after `confirmedTimeout` (58 s). A `dataInviteRequest` that
  arrives before `dataHandshakeAck` under the staged key is dropped until
  resent. Before `p.handshaked`, `GH_RESPONSE` still has no wire freshness
  challenge.
- **M2 (closed-group propagation).** `introduceToOthers` sends the announce of a
  new member to all other members of a closed group. `handleSyncResponse`
  accepts this without a request if the sender is confirmed. If the inviter is
  another implementation, existing members wait for a periodic `GP_PING`
  (`pingInterval` = 12 s, initial stagger 6 to 11 s at `addPeer` in
  `Tox/Group/Send.lean`), then `GP_SYNC_REQUEST` and `GP_SYNC_RESPONSE`, before
  admitting the newcomer. If it tries to connect twice, they ask at once
  (`askWho` in `Tox/Group/Send.lean`). They do this up to `maxQuestions` = 3
  times a minute. To avoid lockstep starvation, `handleSyncRequest`
  skips stamping `lastSyncResponse` when `syncPeerListLimit` (3 s) suppresses
  `syncPeers` (unless `syncState` or `syncTopic` was also answered,
  `handleSyncRequest` in `Tox/Group/Handlers.lean`), and `sendSyncRequest` /
  `handlePing` arm a jittered, zero-slack `syncRetry` timer (`syncRequestLimit`
  = 13 s plus under `syncRetryJitterMs` = 6,000 ms, up to `maxSyncRetries` = 4;
  `armSyncRetry` in `Tox/Group/Send.lean`, `handlePing` and `fireSyncRetry` in
  `Tox/Group/Chat.lean`). `Chat.introduced` (`BoundedArray` of `maxIntroduced` =
  64, evicting oldest, `introducedTtl` = 60 s; `recordIntroduced` in
  `Tox/Group/Types.lean`) keeps recently introduced keys admissible after an
  unconfirmed slot expires. The key of an accepted invite has no expiry. It is
  recorded only from `handleSyncResponse` (when the sender is confirmed, or when
  the group is closed or joining with `joinPrivate` before `SharedState`
  arrives; `handleSyncResponse` in `Tox/Group/Handlers.lean`) and
  `handleContactAccepted` (`Tox/Group/Chat.lean`), not from unauthenticated DHT
  announces (`handleAnnounces`, `Tox/Group/Chat.lean`). Entries are erased on
  confirm (`handlePeerInfo` in `Tox/Group/Handlers.lean`) and kick via
  `forgetKicked` (`kick` in `Tox/Group/Actions.lean`, and `handleKick` in
  `Tox/Group/Handlers.lean`, also for untracked
  non-founder/non-moderator/non-observer targets), which also clears `saved` and
  `timedOut`, and cleared on `leave`, `rejoin`, and `teardownDisconnected`
  (`resetConnection` in `Tox/Group/Types.lean`). `handleProbe` does not learn
  the prober's member key, so a returning member evicted from `saved`,
  `timedOut`, and `introduced` needs a new invite or sync. Before `SharedState`
  arrives (`!hasShared`), `c.join == joinPrivate` is not checked in
  `handleHandshake`. Full membership proof for unknown senders would be
  wire-breaking.
- **M9 (relayed probes and source spoofing).** While direct UDP is inactive,
  `handlePing` now checks `addr.isRoutable (c.cfg.lan || c.selfAddr.any
  (·.ip.isLan))`, blocking non-public IPs and port 0 on WAN.
  `groupEndpointParams` still sets `probeInterval := 1 s` and `probeMaxSize :=
  none`, so a relayed peer can still cause one full-size UDP probe per second to
  a claimed public address. `takeNack?` also serves unconfirmed handshaked peers
  under the same rate limits, without refreshing `lastReceived`. A peer that can
  spoof UDP source IPs can still rebind via a fresh `0x5b` packet and trigger up
  to 8 burst resends (20 per second sustained).
- **L14 (section-7 saves).** Only the private `GC_State` API is absent.
  `decodeAt?` intentionally skips saved signature checks so valid c-toxcore and
  hs-toxcore saves load (`Tox/Save/Group.lean`). `fromSaved` also does
  not check `moderation.canModerate` on a restored locked topic
  (`Tox/Group/Actions.lean`).

## Items without a dedicated test

- No test at all for the finding: L14 (N/A), B4 (absent by type), and B10
  (N/A).
- Only related or partial tests (all absent by type): B3 (no C `memcpy` wrapper
  test) and B5 (no wrap test past 65,535).
- Partial test gaps on tested items: L5 has no per-step non-zero frame-cap test.
