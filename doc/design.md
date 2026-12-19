---
title: lean-toxcore
authors: iphydf
first_proposed: 2026-12-19
last_revision: 2026-12-19
state: DRAFT
---

A Tox implementation in Lean, written by hand alongside hs-toxcore, so we can
later prove properties of the protocol.

# Objective

We will build lean-toxcore in five stages:

1. Write lean-toxcore from scratch, using hs-toxcore as a reference. Like
   hs-toxcore, it will be pure logic with a small I/O layer at the top, so most
   of the code is ready for proofs later. The only proofs in this stage are the
   ones the code needs.
2. Add lean-toxcore as a third engine in hTox, alongside c-toxcore and
   hs-toxcore, and use it until we're happy with it. We will start this on
   desktop before the rest of stage 1 is done.
3. Check statically that lean-toxcore and hs-toxcore are logically equivalent.
4. Prove properties of toxcore.
5. Fix any issues found by the proofs, and see whether the static check catches
   the same issues in hs-toxcore.

Goals:

- Safer code and better protocol properties across all our implementations.
- Implementations that remain roughly equivalent in behaviour. The checks don't
  need to be perfect for this.

Non-goals:

- Generating lean-toxcore from hs-toxcore.
- Proving properties of Tox before stage 4.
- Static checks of the C code (for now).
- Replacing hs-toxcore.
- Building a separate Lean app.

# Background

hs-toxcore is a full Tox implementation, including spec prose. It interoperates
with c-toxcore, checked by interop tests to keep them functionally equivalent.
The libraries are organised in tiers: base, routing, peers, chats, and the
wiring on top. A pure core (`Tox.Application.Node`) computes the new state,
outputs, and events for each input or due time. A shell (`Tox.Application.Tox`)
is the only code that uses threads, sockets, and clocks.

hTox runs on Android, desktop (Linux, macOS, Windows), the terminal, and in the
browser. Each build includes a list of engines: hs-toxcore and c-toxcore (in
the browser only hs-toxcore). Calls (hs-toxav) only need custom packets and
friend connection status from the engine, so that code is pure. hTox manages
the profile itself. It passes the secret key to the engine and saves each group
and conference in the c-toxcore save format, which allows a profile to move
between engines.

The 2016 test framework design (`designs/testing.md` on the website) used
hs-toxcore as a model for testing other implementations, though those early
tests have since been removed.

We'll use Lean4 from pinned nixpkgs. It includes the Lean runtime as static
libraries and `lean.h`. The same nixpkgs has Batteries in its binary cache.
Mathlib is also available, but it isn't in the cache.

## Out of scope

hs-toxcore doesn't implement forwarding and the announce store (packet kinds
0x90 to 0x98), or audio in conferences. lean-toxcore won't, either.

# Requirements

- Use the same modules, names, and layers as hs-toxcore. This makes the two
  easy to compare by eye, and the static check can pair functions by name.
- Match the behaviour of hs-toxcore. A bug found in one implementation should
  be fixed in both.
- Write clean Lean in every module, not Haskell in Lean syntax (nor vice
  versa).
- Follow the same design rules as hs-toxcore:
  - Improve on c-toxcore where that's simple. We only look at c-toxcore to stay
    compatible with it.
  - Derive constants from peer requirements or our own state.
  - Network settings are fixed when Tox starts.
- Stay compatible with c-toxcore on the wire and in save files, including the
  group and conference saves stored by hTox.
- Provide all toolchains through Nix.

# Design Ideas

## Layout

lean-toxcore is built with Bazel and has one Lean file per hs-toxcore module.
The protocol spec remains in the hs-toxcore prose.

## The pure core

The pure core follows the same structure as hs-toxcore. Each step reads the
current time once, uses a random generator in the state, and returns logs as
outputs. Layers also report the sizes and limits of any state that peers can
grow.

Crypto calls libsodium through a small C library built with Bazel. We trust
libsodium, just like the other implementations.

Later proofs will need total functions, so we will avoid `partial` and `panic!`
on anything controlled by a peer.

## The shell

The shell is written in Lean:

- UDP uses `Std.Internal.UV.UDP`. This may change between Lean releases.
- TCP, DNS, timers, and waiting on multiple events use `Std.Async`.
- Everything runs on a single libuv event loop. The Lean runtime already links
  libuv.
- Each received datagram is delivered as a promise. We will measure the cost of
  this early.

## Tests

- Run the hs-toxcore interop harness with a lean-toxcore node against c-toxcore
  peers.
- Test against our c-toxcore branch in toktok-stack, like our other projects.
  Changes to c-toxcore can take weeks or months to merge, and we don't want to
  wait for them.
- Feed the same inputs through both pure cores and compare the outputs.

## hTox

- Add lean-toxcore as a third engine in the list, in a new package in hs-tox
  next to `c/`.
- Export one C function per operation with plain C argument types. Exported
  Lean functions must own their arguments, because Lean doesn't allow borrowed
  arguments there.
- Run every call on a single loop thread, like the C engine. This will be a
  bound thread so that all Lean code runs on one OS thread. The Lean runtime
  initialises that thread with `lean_initialize_thread`.
- Start with desktop and terminal, where the static Lean runtime from nixpkgs
  links into a GHC program. Android will follow, building the Lean runtime and
  generated C with the NDK. The browser build will stay on hs-toxcore only.

## Order of work

Bottom up:

1. Core, crypto, and the packet codecs.
2. A DHT node that bootstraps from the real network and finds nodes.
3. Onion, sessions, and Messenger: friend requests and messages with a
   c-toxcore peer.
4. The hTox engine on desktop.
5. Conferences, group chats, file transfers, and saves. Android after that.

## The static check (stage 3)

- Lower GHC Core (before the optimiser) and elaborated Lean definitions into a
  small common representation: state passing for monads, the same fixed-width
  integers, and maps as abstract finite maps.
- Pair functions by name and compare each pair structurally first. If that
  fails, compare the pair with an SMT solver, assuming that called functions
  are already equal.
- Report any functions that can't be compared. Each difference found by the
  solver becomes a test.

## Proofs (stage 4)

Candidates:

- Packet codecs: reading a written packet returns the original packet.
- Bounded state: every peer-controlled list has a limit that no input can
  exceed.
- Lossless channel: every packet is delivered once and in order.
- Group state: peers with equal sets of signed updates agree on roles,
  sanctions, and the topic.

# Alternatives Considered

- Doing nothing: hs-toxcore has tests, but no proofs.
- Proofs on hs-toxcore itself:
  - Liquid Haskell ties hs-toxcore to the GHC versions supported by Liquid
    Haskell. It also adds annotations to the code and struggles with theorems
    over state.
  - hs-to-coq only translates a subset of Haskell and would have to track every
    change to hs-toxcore.
  - agda2hs would mean generating hs-toxcore from Agda.
- Sockets in a separate C file: this adds more C to maintain outside any proof,
  and it introduces a second event loop alongside libuv.
- Also testing against c-toxcore releases:
  - This catches code that only works with fixes from our branch, and it tests
    the legacy handshake against a real legacy peer.
  - It requires a second C peer, because the release lacks functions that the
    test peer calls.
- A Haskell shell in the hTox package around a Lean core:
  - This reuses the hs-toxcore shell (relay threads, proxies, and
    backpressure).
  - lean-toxcore is no longer a standalone Tox node. The interop tests and an
    echobot need a Haskell driver.
  - Every datagram, output, and event has to cross the C boundary as bytes.
  - A bug in the shared shell affects both implementations.

# Open Questions

- Do the proofs need Mathlib, or is `Std` with Batteries and Aesop enough? We
  will skip Mathlib for now and decide per proof in stage 4. The proofs will
  live in a separate library that the engine never imports, so Mathlib can be
  added later.
- Android tags the top byte of heap pointers for apps targeting API 30+ (which
  includes hTox). The Lean runtime stores the deletion list in 48 bits of the
  object header, which drops the tag (Lean issue #13113). We will find out
  whether this is a problem when we run on a phone:
  - Try mimalloc first (used by our Lean build). Objects allocated by mimalloc
    may not come from `malloc` at all, so they might not be tagged.
  - If that crashes, patch the runtime to keep full pointers on Android, like
    kotlean, and send the fix upstream to Lean.
  - Avoid the manifest opt-out (`allowNativeHeapPointerTagging`), because it
    disables this protection for all of hTox.
