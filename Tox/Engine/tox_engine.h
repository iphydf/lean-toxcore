// Versioned single-step C API for embedding the Tox engine in a host program.
//
// The host owns all sockets, clocks, and randomness. Each engine is a pure
// state machine driven through MessagePack buffers. Every call that runs the
// engine takes a monotonic clock in microseconds (`now_us`), a Unix wall clock
// in whole seconds (`unix_s`), and 32 fresh random bytes (`seed`).
//
// The monotonic clock must also count while the device sleeps. On Linux, this is
// `CLOCK_BOOTTIME`.
//
// Call `tox_engine_init` before any other function, and `tox_engine_thread`
// once on each additional OS thread that calls into the engine. An engine must
// only be used from one thread at a time. Keeping an engine on the thread that
// started it avoids cross-thread marking and lets the engine reuse state memory
// in place.
//
// Buffers returned by `tox_engine_start`, `tox_engine_step`, and
// `tox_engine_stop` must be freed with `tox_engine_free`, which zeroes the
// buffer before releasing it. Do not pass them directly to `free`.
//
// ## Start options (12-element MessagePack array)
//
//     [version, udp, ipv6, lan, relayServer, onionRouter, conferences, groups,
//      handshake, save, secretKey, clientWindow]
//
//   0  version      uint           must equal `tox_engine_version()` (1)
//   1  udp          bool           enable UDP transport
//   2  ipv6         bool           enable IPv6 addresses
//   3  lan          bool           enable local discovery and non-public peer relays
//   4  relayServer  bool           enable the TCP relay server
//   5  onionRouter  bool           enable onion forwarding and announce store
//   6  conferences  bool           enable the legacy conference layer
//   7  groups       bool           enable the group chat layer
//   8  handshake    uint           0 classic, 1 preferNoise, 2 noiseOnly
//   9  save         bin | nil      c-toxcore savedata (exclusive with 10)
//   10 secretKey    bin(32) | nil  identity secret key (exclusive with 9)
//   11 clientWindow u64 | nil      initial event budget; nil refills each step
//
// Passing both `save` and `secretKey` is rejected. Passing nil for both
// generates a new identity key from `seed`. Setting `lan` to true also allows
// peer-supplied non-public (LAN, loopback, link-local, or ULA) TCP relay
// addresses. Explicit `addRelay` calls and saved relays are always allowed.
//
// `tox_engine_start` writes a 4-element MessagePack array to `*out`:
//
//     [publicKey, nodeId, due_us, [output, ...]]
//
// Both keys are bin(32). The identity secret key is not returned at startup;
// call opcode 94 (`exportSecretKey`) when a host needs it. `due_us` is either
// a uint monotonic deadline in microseconds (saturated at UINT64_MAX; 0 means
// due at time 0) or nil when no tick is scheduled.
//
// ## Step inputs and replies
//
// `tox_engine_step` takes a MessagePack array `[op, arg, ...]` with exact
// argument count and no trailing bytes. On success it returns `TOX_ENGINE_OK`
// and writes a 3-element array to `*out`:
//
//     [value, due_us, [output, ...]]
//
// Malformed input, an unknown opcode, wrong argument counts or types, or
// out-of-range integers return `TOX_ENGINE_BAD_INPUT` with `*out = NULL` and
// `*out_size = 0`, leaving the engine state unchanged. `TOX_ENGINE_OOM` also
// sets `*out = NULL` and `*out_size = 0`, and means reply allocation failed
// after the engine state already advanced.
//
// Shorthand below: `ip` = bin(4 or 16), `user` = bin(32) identity key,
// `conf` = bin(33) (type byte 0 or 1 plus 32-byte ID), `grp` = bin(32) group
// signing key, `mem` = bin(32) per-group encryption key. Text is always `bin`.
// `res(T, E)` is a 2-element MessagePack array: `[true, T]` on success
// (`[true, nil]` when `T` is `nil`) or `[false, uint E]` on error, using the
// 0-based error codes below.
//
// Enums:
//   route/connection: 0 none, 1 TCP, 2 UDP
//   user/group status: 0 none/online, 1 away, 2 busy
//   role: 0 founder, 1 moderator, 2 user, 3 observer
//   voice: 0 all, 1 moderators, 2 founder
//   layer: 0 io, 1 overlay, 2 relayServer, 3 onionRouter, 4 rendezvous,
//          5 session, 6 messaging, 7 conference, 8 group, 9 api, 10 client
//
// Error enums (0-based):
//   ProfileError: 0 tooLong
//   AddError: 0 tooLong, 1 noMessage, 2 ownKey, 3 alreadySent, 4 newNospam,
//             5 badKey
//   SendError: 0 unknownContact, 1 offline, 2 empty, 3 tooLong, 4 badType,
//              5 full, 6 noRoute
//   FileSendError: 0 unknownContact, 1 offline, 2 nameTooLong, 3 tooMany,
//                  4 full
//   FileControlError: 0 unknownContact, 1 offline, 2 unknownFile,
//                     3 invalidState, 4 badPosition, 5 full
//   ChunkError: 0 unknownContact, 1 offline, 2 unknownFile, 3 notTransferring,
//               4 badPosition, 5 badLength, 6 later
//   ConferenceError: 0 unknown, 1 notConnected, 2 contactNotOnline,
//                    3 badCookie, 4 alreadyJoined, 5 full, 6 empty, 7 tooLong,
//                    8 noOnlineSessions, 9 sendFailed, 10 wrongType
//   GroupError: 0 unknownGroup, 1 unknownMember, 2 disconnected,
//               3 notConnected, 4 empty, 5 tooLong, 6 badNick, 7 badPassword,
//               8 badInvite, 9 alreadyJoined, 10 permissions, 11 muted,
//               12 noChange, 13 invalidArg, 14 full, 15 contactNotOnline,
//               16 sendFailed, 17 keyError
//
// System and I/O inputs (0..8):
//   0  tick              ()                                    -> nil
//   1  datagram          ip, u16 port, bin data                -> nil
//   2  bootstrap         ip, u16 port, bin(32) nodeId          -> nil
//   3  addRelay          ip, u16 port, bin(32) nodeId          -> nil
//   4  streamAccepted    u64 number                            -> nil
//   5  streamData        bool accepted, u64 num, bin data      -> nil
//   6  streamClosed      bool accepted, u64 num                -> nil
//   7  streamWritable    bool accepted, u64 num, bool writable -> nil
//   8  clientTook        u64 count                             -> nil
//
//   Op 5 `streamData` enforces a hard 65,536-byte chunk cap and returns
//   TOX_ENGINE_BAD_INPUT above that limit; hosts should still feed smaller
//   chunks (for example 4 to 16 KiB) because all complete frames in `data` are
//   decoded in one step. When `clientWindow` is nil (auto-refill mode), op 8 is
//   capped so the event budget does not grow past the default budget
//   (1,000,000).
//
// Conferences (10..20):
//   10 conferenceNew            bool audio                  -> res(conf, ConferenceError)
//   11 conferenceInvite         conf, user                  -> res(nil, ConferenceError)
//   12 conferenceJoin           user, bin cookie            -> res(conf, ConferenceError)
//   13 conferenceLeave          conf, bool permanent        -> res(nil, ConferenceError)
//   14 conferenceSendMessage    conf, bool action, bin text -> res(nil, ConferenceError)
//   15 conferenceSetTitle       conf, bin title             -> res(nil, ConferenceError)
//   16 conferenceSendUnreliable conf, bin data              -> res(nil, ConferenceError)
//   17 conferenceMembers        conf                        -> [[user, bin, bool], ...]
//   18 conferenceTitle          conf                        -> bin | nil
//   19 conferences              ()                          -> [conf, ...]
//   20 conferenceSaveOne        conf                        -> bin | nil
//
// Groups (30..55):
//   30 groupNew               bool closed, bin name, bin nick      -> res(grp, GroupError)
//   31 groupJoin              bin grp, bin nick, bin password      -> res(nil, GroupError)
//   32 groupAccept            user, bin invite, bin nick, bin pass -> res(grp, GroupError)
//   33 groupInvite            grp, user                            -> res(nil, GroupError)
//   34 groupLeave             grp, bin partMessage                 -> res(nil, GroupError)
//   35 groupDisconnect        grp                                  -> res(nil, GroupError)
//   36 groupSendMessage       grp, bool action, bin text           -> res(u32, GroupError)
//   37 groupSendPrivate       grp, mem, bool action, bin text      -> res(u32, GroupError)
//   38 groupSendPacket        grp, bool reliable, bin data         -> res(nil, GroupError)
//   39 groupSendPrivatePacket grp, mem, bool reliable, bin data    -> res(nil, GroupError)
//   40 groupSetNick           grp, bin nick                        -> res(nil, GroupError)
//   41 groupSetStatus         grp, u8 status (0..2)                -> res(nil, GroupError)
//   42 groupSetTopic          grp, bin topic                       -> res(nil, GroupError)
//   43 groupIgnore            grp, mem, bool ignored               -> res(nil, GroupError)
//   44 groupSetRole           grp, mem, u8 role (0..3)             -> res(nil, GroupError)
//   45 groupKick              grp, mem                             -> res(nil, GroupError)
//   46 groupSetPeerLimit      grp, u16 limit                       -> res(nil, GroupError)
//   47 groupSetClosed         grp, bool closed                     -> res(nil, GroupError)
//   48 groupSetPassword       grp, bin password                    -> res(nil, GroupError)
//   49 groupSetVoice          grp, u8 voice (0..2)                 -> res(nil, GroupError)
//   50 groupSetTopicLock      grp, bool locked                     -> res(nil, GroupError)
//   51 groups                 ()                                   -> [grp, ...]
//   52 groupInfo              grp                                  -> info12 | nil
//   53 groupMembers           grp                                  -> [[mem, bin, uint role, uint status], ...]
//   54 groupSaveOne           grp                                  -> bin | nil (a save file with only this group)
//   55 groupRejoin            grp, bin nick, bin password          -> res(nil, GroupError)
//
//   `info12` is [bin name, bin topic, bool closed, uint peerLimit, uint voice,
//   bool topicLocked, bin password, mem self, bin nick, uint role, uint status,
//   bool connected]. Op 31 returns `[false, 8]` (`badInvite`) when `grp` is not
//   a valid 32-byte group signing key and `[false, 9]` (`alreadyJoined`) for an
//   active or disconnected group; use op 55 to reconnect (an empty `nick` keeps
//   the current nick, and an empty `password` clears any earlier join
//   password). Op 32 returns `[false, 8]` (`badInvite`) for an invalid invite
//   payload. Ops 34, 35, 45, 47, and 55 emit matching tag 31, 41, or 45 events
//   in `outputs` synthesised from the call's return value. Those events are
//   emitted even when `clientWindow` is 0 or negative and are not charged
//   against `clientWindow` (they never make `clientWindow` negative), so a
//   bounded host should not credit them back with op 8. Ops 36 and 38 return
//   `[true, id]` or `[true, nil]` whenever at least one confirmed peer accepted
//   the packet (or no other confirmed peers exist), even when some peers were
//   skipped because their send window was full.
//
// Self and profile (60..69):
//   60 address           ()         -> bin(38)
//   61 nospam            ()         -> bin(4)
//   62 setNospam         bin value  -> bool (false if size != 4)
//   63 connectionStatus  ()         -> uint (0 none, 1 TCP, 2 UDP)
//   64 setName           bin name   -> res(nil, ProfileError)
//   65 setStatusMessage  bin msg    -> res(nil, ProfileError)
//   66 setStatus         u8 status  -> bool (false for 3..255)
//   67 name              ()         -> bin
//   68 statusMessage     ()         -> bin
//   69 userStatus        ()         -> uint (0..2)
//
// Contacts (70..80):
//   70 contactAdd              bin toxId, bin message      -> res(user, AddError)
//   71 contactAddNoRequest     bin key                     -> res(nil, AddError)
//   72 contactDelete           user                        -> bool
//   73 contactSendMessage      user, bool action, bin text -> res(u32, SendError)
//   74 contactSetTyping        user, bool typing           -> bool
//   75 contactKnown            user                        -> bool
//   76 contactConnectionStatus user                        -> uint (0..2)
//   77 contactSendReliable     user, bin data              -> res(nil, SendError)
//   78 contactSendUnreliable   user, bin data              -> res(nil, SendError)
//   79 contacts                ()                          -> [user, ...]
//   80 contactInfo             user                        -> cinfo7 | nil
//
//   On success, op 70 returns the 32-byte identity key from `toxId`. For ops 70
//   and 71, `AddError` code 5 (`badKey`) covers wrong length, bad checksum, or
//   a public key with byte 31 >= 128; op 71 only reports codes 2, 3, or 5.
//   `cinfo7` is [uint state (0 added, 1 requested, 2 offline, 3 online),
//   uint route (0..2), bin name, bin statusMessage, uint userStatus (0..2),
//   bool typing, u64 lastSeen_s | nil].
//
// Files (85..87):
//   85 fileSend       user, u32 kind, u64 size, bin(32) id, bin name -> res(u64, FileSendError)
//   86 fileControl    user, bool incoming, u64 file, u8 ctl, u64 pos -> res(nil, FileControlError)
//   87 fileSendChunk  user, u64 file, u64 pos, bin data              -> res(nil, ChunkError)
//
//   `size` of UINT64_MAX denotes an unknown (streaming) size. `file` is an
//   opaque u64 transfer ID, not a wire byte. `ctl` is 0 accept, 1 pause,
//   2 cancel, 3 seek to `pos` (4..255 rejected as malformed).
//
//   Each chunk is requested once (output 12). Answer the requests of a file in
//   order, also while the file is paused, and try again after error 6.
//
// Persistence and diagnostics (90..94):
//   90 save            () -> bin (c-toxcore savedata)
//   91 status          () -> bin (UTF-8 status lines)
//   92 sizes           () -> [[bin name, uint count, uint limit | nil, uint bytes | nil], ...]
//   93 metrics         () -> [calls, events, wakeups, datagramsIn, datagramsOut, layerCounts]
//   94 exportSecretKey () -> bin(32) | nil (nil only if absent from the key ring)
//
//   In `metrics`, `calls` and `events` are [[uint from, uint to, uint n], ...],
//   `wakeups` is [[uint layer, uint n], ...], `datagramsIn` and `datagramsOut`
//   are [[uint type, uint packets, uint bytes], ...], and `layerCounts` is
//   [[uint layer, [[uint type, uint packets, uint bytes], ...]], ...].
//
// ## Outputs (MessagePack array `[tag, ...]`)
//
//   0  send                  ip, u16 port, bin datagram
//   1  self connection       uint status (0 none, 1 TCP, 2 UDP)
//   2  contact connection    user, uint status (0 none, 1 TCP, 2 UDP)
//   3  contact request       user, bin message
//   4  contact message       user, bool action, bin message
//   5  read receipt          user, u32 messageId
//   6  contact name          user, bin name
//   7  status message        user, bin message
//   8  contact status        user, uint status (0..2)
//   9  contact typing        user, bool typing
//   10 file offer            user, u64 file, u32 kind, u64 size, bin(32) id, bin name
//   11 file data             user, u64 file, u64 position, bin data
//   12 chunk request         user, u64 file, u64 position, uint length
//   13 file control          user, bool incoming, u64 file, uint ctl (0..2)
//   14 reliable packet       user, bin data
//   15 unreliable packet     user, bin data
//   16 connect               u64 stream, ip, u16 port
//   17 write                 bool accepted, u64 stream, bin bytes
//   18 close                 bool accepted, u64 stream
//   19 broadcast             u16 port, bin datagram
//   20 conference invite     user, uint type (0 text, 1 audio), bin cookie
//   21 conference connected  conf
//   22 conference message    conf, user, bool action, bin message
//   23 conference peer name  conf, user, bin name
//   24 conference peers      conf
//   25 conference title      conf, user | nil, bin title
//   26 conference unreliable conf, user, bin data
//   27 group invite          user, bin(64) inviteData, bin name
//   28 group joined          grp
//   29 group rejected        grp, uint reason (0 full, 1 password, 2 other)
//   30 group peer joined     grp, mem
//   31 group peer exited     grp, mem, uint reason (0..5), bin nick, bin msg
//   32 group peer name       grp, mem, bin nick
//   33 group peer status     grp, mem, uint status (0..2)
//   34 group topic           grp, mem | nil, bin topic
//   35 group message         grp, mem, bool action, bin message, u32 id
//   36 group private message grp, mem, bool action, bin message, u32 id
//   37 group packet          grp, mem, bin data (omits reliable flag)
//   38 group private packet  grp, mem, bin data (omits reliable flag)
//   39 group moderation      grp, mem src, mem dst, uint act (0..3)
//   40 group peer limit      grp, u16 limit
//   41 group privacy         grp, bool closed
//   42 group password        grp, bin password
//   43 group topic lock      grp, bool locked
//   44 group voice           grp, uint voice (0..2)
//   45 group removed         grp
//   46 log                   uint level (0..3), uint layer | nil, bin message
//   47 contact window        user
//   48 group roles changed   grp
//
//   Exit reasons: 0 quit, 1 timeout, 2 disconnected, 3 selfDisconnected,
//   4 kicked, 5 syncError. Moderation actions: 0 kick, 1 observer, 2 user,
//   3 moderator. Log levels: 0 debug, 1 info, 2 warn, 3 error.
//
//   Stream numbers are never reused. The engine assigns numbers to outgoing
//   streams (`accepted` = false); the host assigns numbers to accepted streams
//   (`accepted` = true). A broadcast must be sent to every broadcast address on
//   the host networks.
#ifndef TOX_ENGINE_H
#define TOX_ENGINE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define TOX_ENGINE_VERSION 1u
#define TOX_ENGINE_SEED_SIZE 32u

typedef struct Tox_Engine Tox_Engine;

typedef enum Tox_Engine_Status {
  TOX_ENGINE_OK = 0,
  TOX_ENGINE_BAD_INPUT = 1,
  TOX_ENGINE_OOM = 2,
} Tox_Engine_Status;

// Initialise the Lean runtime and engine module. Safe to call more than once;
// returns true when initialisation succeeded.
bool tox_engine_init(void);

// Initialise the current OS thread for Lean. Call once on every thread other
// than the thread that ran `tox_engine_init`.
void tox_engine_thread(void);

// Zero and free a buffer returned by `tox_engine_start`, `tox_engine_step`, or
// `tox_engine_stop`. Passing NULL is a no-op.
void tox_engine_free(uint8_t *data);

// Return the protocol version of the linked engine library.
uint32_t tox_engine_version(void);

// Start a new engine from a versioned MessagePack options array. On success,
// returns the engine handle and writes the startup reply buffer to `*out` and
// its length to `*out_size`. On failure (including version mismatch, malformed
// options, invalid seed, or out-of-memory), sets `*out = NULL` and
// `*out_size = 0` (when non-NULL) and returns NULL.
Tox_Engine *tox_engine_start(const uint8_t *options, size_t options_size,
                             uint64_t now_us, uint64_t unix_s,
                             const uint8_t *seed, size_t seed_size,
                             uint8_t **out, size_t *out_size);

// Run one step on `engine` with a MessagePack input array. On success, returns
// `TOX_ENGINE_OK` and writes the encoded `[value, due_us, [output, ...]]`
// buffer to `*out` and its length to `*out_size`. On failure, sets
// `*out = NULL` and `*out_size = 0` (when non-NULL). `TOX_ENGINE_BAD_INPUT`
// covers invalid arguments and malformed input, and leaves the engine state
// unchanged. `TOX_ENGINE_OOM` means reply allocation failed after the engine
// state already advanced.
Tox_Engine_Status tox_engine_step(Tox_Engine *engine, uint64_t now_us,
                                  uint64_t unix_s, const uint8_t *seed,
                                  size_t seed_size, const uint8_t *input,
                                  size_t input_size, uint8_t **out,
                                  size_t *out_size);

// Stop `engine`, release its state, and free the handle. Returns a MessagePack
// array `[output, ...]` of shutdown outputs to flush before closing sockets,
// and writes its length to `*out_size`. Passing NULL is a no-op returning NULL.
// If `seed` is invalid or `out_size` is NULL, the engine is still freed and
// NULL is returned without emitting shutdown outputs.
uint8_t *tox_engine_stop(Tox_Engine *engine, uint64_t now_us, uint64_t unix_s,
                         const uint8_t *seed, size_t seed_size,
                         size_t *out_size);

#ifdef __cplusplus
}
#endif

#endif  // TOX_ENGINE_H
