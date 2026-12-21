import Std.Data.HashMap
import Std.Data.TreeMap
import Proof.Symbolic
import Tox.Messaging.Layer
import Tox.Session.Channel
import Tox.Session.Cookie
import Tox.Session.Noise
import Tox.Session.Session
import Tox.Wire.Common

/-!
Stage 1 symbolic security, format, handler-equivalence, and session proofs for
`Tox.Session.{Wire,Cookie,Noise,Channel,Session}`, `Tox.Messaging.Layer`, and
`Tox.Crypto.{Box,Noise}`.

Scope: the authenticity theorems here are single-call stage 1 statements over a
fixed adversary `Knowledge`, and they cover only the classic `0x1a` handshake.
`NoiseIk` handshake authenticity is not yet proved. For Noise, this file proves
`HandshakePolicy` preservation, `Channel` nonce non-reuse, and rejection of
classic handshakes on Noise `unconfirmed` sessions. Multi-step runs, dynamic key
compromise, secrecy, freshness, and replay belong to stage 4 in `doc/design.md`.
`HandshakePolicy` is proved to hold for the `Session` senders listed below, whereas
`contactRequest_opens_as_handshake` and `contactRequest_opens_as_handshake_bytes`
show that the whole-node policy fails for the classic protocol if `Rendezvous`
seals an attacker-chosen 227-byte contact request under the shared `DH(idA, idB)`
key.

Covers:
- Static `Type` universe, container synthesis, and two-kind `Codec` checks.
- Mid-term slicing round-trip for a 64-byte symbolic `Signature` and a joined
  packet, plus verification and non-atomicity of a 17-byte prefix.
- Literal coalescing and cross-protocol decoding of a 232-byte
  `Wire.RequestBody` contact request (`Messaging.onionContactRequest` plus a
  4-byte `Nospam` and 227-byte message) as `HandshakeContents`, proved against
  `Messaging.contactRequestCodec` on both `SymBytes` and `ByteArray`.
  `Messaging.ClientOp.addContact` takes `β` directly, so symbolic payloads can
  pass through `addContact`; `Messaging` forwards the encoded payload to
  `Session.Op.sendData`, and an end-to-end node proof still needs `Rendezvous`.
- Dolev-Yao `DerivesKey` and `Derives` relations (including the Noise X25519,
  HKDF, AEAD, XChaCha20, and BLAKE2b primitives), single-call cookie and classic
  handshake authenticity (including from raw `SessionPacket` wire bytes),
  honest-send preservation of `HandshakePolicy` for `CookieJar.makeWith`,
  `CookieJar.answerWith`, `makeHandshakeWith`, `CookieRequest` sealing
  (including `Session.startOutgoing`), `Channel.seal` (classic and Noise),
  `NoiseIk.createInitiationWith`, `NoiseIk.respondWith`, and
  `Session.onHandshakeUnconfirmedReply`, the `CookieJar.isOurs` and
  `selfIdentity` guard proofs, and a constructive cookie-reflection attack on
  `makeHandshakeUnguarded` (a small Lean reference builder omitting `isOurs`,
  not the `c-toxcore` C source).
- `Program.run` equivalence theorems tying the monadic `CookieJar.make`,
  `CookieJar.answer`, `makeHandshake`, and `openHandshake` handlers to their
  pure `...With` counterparts, plus lifted authenticity, policy, and guard
  theorems.
- `Channel` and `Session` theorems for both classic and Noise channels using
  `Channel.nextNonce`: `rekey`, `seal`, generic and Noise nonce non-reuse,
  `onHandshakeUnconfirmed` (including Noise rejection and A-B-A nonce
  non-reuse), `onHandshakeUnconfirmedReply`, and `onData` on `unconfirmed`
  sessions.
- `Nonce.add`, `Nonce.tail`, `WindowedReceiver`, and `CounterSender`
  round-trips over `SymBytes`.
-/

namespace Proof

open Tox Tox.Crypto Tox.Framework Tox.Session

/-! ### Static universe, container, and two-kind `Codec` checks -/

section StaticChecks

variable (β σ : Type) [WireBytes β]

example : Type := WireBytes β
example : Type := Primitives β σ
example : Type := Fixed β 32
example : Type := PublicKey β .identity
example : Type := SignPublicKey β .member
example : Type := SecretKey σ .identity
example : Type := SignSecretKey σ .member
example : Type := SharedKey σ
example : Type := Nonce β
example : Type := Signature β
example : Type := Hash32 β
example : Type := Hash64 β
example : Type := Tag32 β
example : Type := Entropy β σ
example : Type := Cookie β
example : Type := Handshake β
example : Type := SessionPacket β
example : Type := CookieJar σ
example : Type := Codec β .bounded UInt8
example : Type := Codec β .toEnd β
example : Type := Std.HashMap (PublicKey β .identity) Nat
example : Type := Std.TreeMap (PublicKey β .identity) Nat
example : Type := Std.HashMap β Nat
example : Type := Std.HashMap ByteArray Nat
example : Type := Std.HashMap SymBytes Nat

example : (WireBytes.toBEq (β := ByteArray)) = ByteArray.instBEq := rfl

/--
error: Application type mismatch: The argument
  Codec.rest
has type
  Codec β Span.toEnd β
but is expected to have type
  Codec β Span.bounded β
in the application
  Codec.rest.pair
-/
#guard_msgs in
example := Codec.pair (α := β) (Codec.rest (β := β)) (Codec.u8 (β := β))

end StaticChecks

/-! ### (a) Mid-term slicing round-trip -/

/-- Cutting a 64-byte symbolic `Signature` at byte 17 and appending both halves
recovers the original `SymBytes`. -/
theorem sig_slice_17_roundtrip {role : SignRole} (sk : SignSecretKey SymKey role)
    (msg : SymBytes) :
    let sig := (sk.sign msg).bytes.data
    WireBytes.append (WireBytes.slice sig 0 17) (WireBytes.slice sig 17 64) = sig := by
  intro sig
  have hsz : WireBytes.size sig = 64 := (sk.sign msg).bytes.size_eq
  have h := slice_cut_rejoin sig 17 (by omega)
  rwa [hsz] at h

/-- Rejoining a 64-byte symbolic `Signature` cut at byte 17 still verifies. -/
theorem sig_slice_17_verifies {role : SignRole} (sk : SignSecretKey SymKey role)
    (msg : SymBytes) :
    let sig := (sk.sign msg).bytes.data
    let rejoined := WireBytes.append (WireBytes.slice sig 0 17) (WireBytes.slice sig 17 64)
    ∃ b : Fixed SymBytes 64,
      Fixed.of? rejoined = some b
      ∧ (sk.publicKey : SignPublicKey SymBytes role).verify msg ⟨b⟩ = true := by
  intro sig rejoined
  have hEq : rejoined = sig := sig_slice_17_roundtrip sk msg
  refine ⟨(sk.sign msg).bytes, ?_, ?_⟩
  · simp only [hEq, Fixed.of?, sig, (sk.sign msg).bytes.size_eq, ↓reduceDIte]
  · exact LawfulPrimitives.verify_sign sk.secret msg

/-- Cutting a joined packet `hdr ++ sig ++ tail` at byte 17 or at
`hdr.length + 17` and appending both halves recovers the packet. -/
theorem packet_sig_slice_17_roundtrip {role : SignRole}
    (hdr : SymBytes) (sk : SignSecretKey SymKey role) (msg tail : SymBytes) :
    let pkt := WireBytes.append (WireBytes.append hdr (sk.sign msg).bytes.data) tail
    WireBytes.append (WireBytes.slice pkt 0 17)
        (WireBytes.slice pkt 17 (WireBytes.size pkt)) = pkt
    ∧ WireBytes.append (WireBytes.slice pkt 0 (hdr.length + 17))
        (WireBytes.slice pkt (hdr.length + 17) (WireBytes.size pkt)) = pkt := by
  intro pkt
  have hsig : WireBytes.size (sk.sign msg).bytes.data = 64 := (sk.sign msg).bytes.size_eq
  have hpkt : WireBytes.size pkt = hdr.length + 64 + tail.length := by
    simp only [pkt, LawfulWireBytes.size_append, hsig]; rfl
  exact ⟨slice_cut_rejoin pkt 17 (by omega), slice_cut_rejoin pkt (hdr.length + 17) (by omega)⟩

/-- A 17-byte prefix of a 64-byte symbolic `Signature` is not an intact `Atom`. -/
theorem sig_slice_17_not_atom {role : SignRole} (sk : SignSecretKey SymKey role)
    (msg : SymBytes) :
    asAtom? (WireBytes.slice (sk.sign msg).bytes.data 0 17) = none := by
  cases ha : asAtom? (WireBytes.slice (sk.sign msg).bytes.data 0 17) with
  | none => rfl
  | some a =>
    have heq := asAtom?_eq_some ha
    have hlen := congrArg List.length heq
    have hsig : (sk.sign msg).bytes.data = ofAtom (.sign sk.secret msg) := rfl
    have h0 : (WireBytes.slice (ofAtom (.sign sk.secret msg)) 0 17)[0]? =
        some (.atom (.sign sk.secret msg) 0) := by
      simp [WireBytes.slice, ofAtom, Atom.wireLen]
    have h0' : (ofAtom a)[0]? = some (.atom a 0) := by
      obtain ⟨r, hr⟩ := ofAtom_eq_cons a
      rw [hr]; rfl
    rw [hsig] at heq hlen
    rw [heq, h0'] at h0
    cases h0
    simp [WireBytes.slice, Atom.wireLen] at hlen

/-! ### Codec helpers for `SymBytes` -/

private theorem list_drop_take_mid (pre mid post : List α) :
    ((pre ++ mid ++ post).drop pre.length).take mid.length = mid := by
  rw [List.append_assoc, List.drop_left, List.take_left]

private theorem u32_bytes_recombine (x : UInt32) :
    (x >>> 24).toUInt8.toUInt32 <<< 24 ||| (x >>> 16).toUInt8.toUInt32 <<< 16
      ||| (x >>> 8).toUInt8.toUInt32 <<< 8 ||| x.toUInt8.toUInt32 = x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8]
  simp [hi]
  by_cases h1 : i < 8
  · simp [h1, show i < 16 by omega, show i < 24 by omega]
  · by_cases h2 : i < 16
    · simp [h1, h2, show i < 24 by omega, show i - 8 < 8 by omega]
      congr 1; dsimp only; omega
    · by_cases h3 : i < 24
      · simp [h1, h2, h3, show ¬ i - 8 < 8 by omega, show i - 16 < 8 by omega]
        congr 1; dsimp only; omega
      · simp [h1, h2, h3, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
          show i - 24 < 8 by omega]
        congr 1; dsimp only; omega

private theorem u64_halves_recombine (x : UInt64) :
    (x >>> 32).toUInt32.toUInt64 <<< 32 ||| x.toUInt32.toUInt64 = x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32]
  simp [hi]
  by_cases h1 : i < 32
  · simp [h1]
  · simp [h1, show i - 32 < 32 by omega]
    congr 1; dsimp only; omega

private def u32Lits (x : UInt32) : List UInt8 :=
  [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

private def u64Lits (x : UInt64) : List UInt8 :=
  u32Lits (x >>> 32).toUInt32 ++ u32Lits x.toUInt32

private theorem sym_u32_put (x : UInt32) (acc : SymBytes) :
    (Codec.u32 (β := SymBytes)).put x acc = acc ++ (u32Lits x).map .lit := by
  simp [Codec.u32, WireBytes.push, u32Lits, List.append_assoc]

private theorem sym_u64_put (x : UInt64) (acc : SymBytes) :
    (Codec.u64 (β := SymBytes)).put x acc = acc ++ (u64Lits x).map .lit := by
  simp [Codec.u64, sym_u32_put, u64Lits, List.map_append, List.append_assoc]

private theorem sym_u32_get (pre post : SymBytes) (x : UInt32) (stop : Nat)
    (hstop : pre.length + 4 ≤ stop) :
    (Codec.u32 (β := SymBytes)).get (pre ++ (u32Lits x).map .lit ++ post) pre.length stop =
      some (x, pre.length + 4) := by
  simp only [Codec.u32, hstop, ↓reduceIte, WireBytes.byteAt?, List.append_assoc]
  have g0 : (pre ++ ((u32Lits x).map .lit ++ post))[pre.length]? =
      some (.lit (x >>> 24).toUInt8) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]; simp [u32Lits]
  have g1 : (pre ++ ((u32Lits x).map .lit ++ post))[pre.length + 1]? =
      some (.lit (x >>> 16).toUInt8) := by
    rw [List.getElem?_append_right (by omega)]; simp [u32Lits]
  have g2 : (pre ++ ((u32Lits x).map .lit ++ post))[pre.length + 2]? =
      some (.lit (x >>> 8).toUInt8) := by
    rw [List.getElem?_append_right (by omega)]; simp [u32Lits]
  have g3 : (pre ++ ((u32Lits x).map .lit ++ post))[pre.length + 3]? =
      some (.lit x.toUInt8) := by
    rw [List.getElem?_append_right (by omega)]; simp [u32Lits]
  simp only [g0, g1, g2, g3, bind, Option.bind, u32_bytes_recombine]

private theorem sym_u64_get (pre post : SymBytes) (x : UInt64) (stop : Nat)
    (hstop : pre.length + 8 ≤ stop) :
    (Codec.u64 (β := SymBytes)).get (pre ++ (u64Lits x).map .lit ++ post) pre.length stop =
      some (x, pre.length + 8) := by
  have h1 := sym_u32_get pre ((u32Lits x.toUInt32).map .lit ++ post)
    (x >>> 32).toUInt32 stop (by omega)
  have h2 := sym_u32_get (pre ++ (u32Lits (x >>> 32).toUInt32).map .lit) post x.toUInt32 stop
    (by simp [u32Lits]; omega)
  have hlen : (pre ++ (u32Lits (x >>> 32).toUInt32).map SymByte.lit).length = pre.length + 4 := by
    simp [u32Lits]
  rw [hlen] at h2
  simp only [u64Lits, List.map_append, List.append_assoc] at h1 h2 ⊢
  simp only [Codec.u64, bind, Option.bind, h1, h2, u64_halves_recombine, Nat.add_assoc]

private theorem sym_fixed_get (n : Nat) (data : SymBytes) (pos stop : Nat)
    (h1 : pos + n ≤ stop) (h2 : stop ≤ data.length) :
    (Codec.fixed (β := SymBytes) n).get data pos stop =
      some (⟨(data.drop pos).take n, by
        change ((data.drop pos).take n).length = n
        rw [List.length_take, List.length_drop]; omega⟩, pos + n) := by
  have hbound : pos + n ≤ WireBytes.size data := by
    change pos + n ≤ data.length; omega
  have hlen : WireBytes.size (WireBytes.slice data pos (pos + n)) = n := by
    change ((data.drop pos).take (pos + n - pos)).length = n
    rw [List.length_take, List.length_drop]; omega
  simp only [Codec.fixed, h1, ↓reduceIte, Fixed.slice?, hbound, Fixed.of?, hlen,
    ↓reduceDIte, Option.map]
  congr 2; apply Fixed.ext; simp [WireBytes.slice]

private theorem sym_fixed_get_mid (pre post : SymBytes) (b : Fixed SymBytes n) (stop : Nat)
    (h1 : pre.length + n ≤ stop) (h2 : stop ≤ (pre ++ b.data ++ post).length) :
    (Codec.fixed (β := SymBytes) n).get (pre ++ b.data ++ post) pre.length stop =
      some (b, pre.length + n) := by
  rw [sym_fixed_get n _ _ _ h1 h2]
  congr 2; apply Fixed.ext; dsimp only
  have h := list_drop_take_mid pre b.data post
  have hb : b.data.length = n := b.size_eq
  rwa [hb] at h

private theorem sym_fixed_get_eq_some {n : Nat} {data : SymBytes} {pos stop pos' : Nat}
    {b : Fixed SymBytes n}
    (h : (Codec.fixed (β := SymBytes) n).get data pos stop = some (b, pos')) :
    pos + n ≤ stop ∧ pos' = pos + n ∧ b.data = WireBytes.slice data pos (pos + n) := by
  simp only [Codec.fixed, Fixed.slice?, Fixed.of?] at h
  by_cases h1 : pos + n ≤ stop
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : pos + n ≤ WireBytes.size data
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : WireBytes.size (WireBytes.slice data pos (pos + n)) = n
      · simp only [h3, ↓reduceDIte, Option.map] at h
        cases h; exact ⟨h1, rfl, rfl⟩
      · simp [h3] at h
    · simp [h2] at h
  · simp [h1] at h

private theorem sym_cookieContents_encode (c : CookieContents SymBytes) :
    Wire.encode (β := SymBytes) c =
      (u64Lits c.time).map .lit ++ c.identity.bytes.data ++ c.nodeId.bytes.data := by
  simp [Wire.encode, Codec.encode, Wire.codec, Codec.map, Codec.pair, Codec.fixed,
    sym_u64_put, WireBytes.empty, WireBytes.append, List.append_assoc]

private theorem sym_cookieContents_encode_len (c : CookieContents SymBytes) :
    (Wire.encode (β := SymBytes) c).length = 72 := by
  rw [sym_cookieContents_encode]
  have h1 : c.identity.bytes.data.length = 32 := c.identity.bytes.size_eq
  have h2 : c.nodeId.bytes.data.length = 32 := c.nodeId.bytes.size_eq
  simp [u64Lits, u32Lits, h1, h2]

private theorem sym_cookieContents_roundtrip (c : CookieContents SymBytes) :
    Wire.decode (β := SymBytes) (Wire.encode (β := SymBytes) c) = some c := by
  have hlen := sym_cookieContents_encode_len c
  have h1 : c.identity.bytes.data.length = 32 := c.identity.bytes.size_eq
  have h2 : c.nodeId.bytes.data.length = 32 := c.nodeId.bytes.size_eq
  simp only [Wire.decode, Codec.decode, WireBytes.size, hlen]
  rw [sym_cookieContents_encode]
  have hu := sym_u64_get [] (c.identity.bytes.data ++ c.nodeId.bytes.data) c.time 72 (by simp)
  have hi := sym_fixed_get_mid ((u64Lits c.time).map .lit) c.nodeId.bytes.data c.identity.bytes 72
    (by simp [u64Lits, u32Lits]) (by simp [u64Lits, u32Lits, h1, h2])
  have hd := sym_fixed_get_mid ((u64Lits c.time).map .lit ++ c.identity.bytes.data) []
    c.nodeId.bytes 72 (by simp [u64Lits, u32Lits, h1]) (by simp [u64Lits, u32Lits, h1, h2])
  simp only [List.nil_append, List.append_nil, List.length_nil, List.append_assoc,
    List.length_map, List.length_append, h1] at hu hi hd
  have h8 : (u64Lits c.time).length = 8 := rfl
  rw [h8] at hi hd
  simp only [Wire.codec, Codec.map, Codec.pair, List.append_assoc, hu, hi, hd,
    Option.map, ↓reduceIte]

private theorem sym_cookieQuery_encode (q : CookieRequestContents SymBytes) :
    Wire.encode (β := SymBytes) q =
      q.identity.bytes.data ++ (Fixed.zero (β := SymBytes) 32).data ++ (u64Lits q.echo).map .lit := by
  simp [Wire.encode, Codec.encode, Wire.codec, Codec.map, Codec.pair, Codec.fixed,
    sym_u64_put, WireBytes.empty, WireBytes.append, List.append_assoc]

private theorem sym_cookieQuery_encode_len (q : CookieRequestContents SymBytes) :
    (Wire.encode (β := SymBytes) q).length = 72 := by
  have h1 : q.identity.bytes.data.length = 32 := q.identity.bytes.size_eq
  have hz : (Fixed.zero (β := SymBytes) 32).data.length = 32 :=
    (Fixed.zero (β := SymBytes) 32).size_eq
  rw [sym_cookieQuery_encode]; simp [h1, hz, u64Lits, u32Lits]

private theorem sym_cookieQuery_roundtrip (q : CookieRequestContents SymBytes) :
    Wire.decode (β := SymBytes) (Wire.encode (β := SymBytes) q) = some q := by
  have h1 : q.identity.bytes.data.length = 32 := q.identity.bytes.size_eq
  have hz : (Fixed.zero (β := SymBytes) 32).data.length = 32 :=
    (Fixed.zero (β := SymBytes) 32).size_eq
  have hlen := sym_cookieQuery_encode_len q
  simp only [Wire.decode, Codec.decode, WireBytes.size, hlen]
  rw [sym_cookieQuery_encode]
  have hi := sym_fixed_get_mid [] ((Fixed.zero 32).data ++ (u64Lits q.echo).map .lit)
    q.identity.bytes 72 (by simp) (by simp [h1, hz, u64Lits, u32Lits])
  have hp := sym_fixed_get_mid q.identity.bytes.data ((u64Lits q.echo).map .lit)
    (Fixed.zero 32) 72 (by simp [h1]) (by simp [h1, hz, u64Lits, u32Lits])
  have he := sym_u64_get (q.identity.bytes.data ++ (Fixed.zero 32).data) [] q.echo 72
    (by simp [h1, hz])
  simp only [List.nil_append, List.append_nil, List.length_nil, List.append_assoc,
    List.length_append, h1, hz] at hi hp he
  simp only [Wire.codec, Codec.map, Codec.pair, List.append_assoc, hi, hp, he,
    Option.map, ↓reduceIte]

private theorem sym_cookieAnswer_encode (a : CookieResponseContents SymBytes) :
    Wire.encode (β := SymBytes) a =
      a.cookie.bytes.data ++ (u64Lits a.echo).map .lit := by
  simp [Wire.encode, Codec.encode, Wire.codec, Codec.map, Codec.pair, Codec.fixed,
    sym_u64_put, WireBytes.empty, WireBytes.append]

private theorem sym_cookieAnswer_roundtrip (a : CookieResponseContents SymBytes) :
    Wire.decode (β := SymBytes) (Wire.encode (β := SymBytes) a) = some a := by
  have h1 : a.cookie.bytes.data.length = 112 := a.cookie.bytes.size_eq
  have hlen : (Wire.encode (β := SymBytes) a).length = 120 := by
    rw [sym_cookieAnswer_encode]; simp [h1, u64Lits, u32Lits]
  simp only [Wire.decode, Codec.decode, WireBytes.size, hlen]
  rw [sym_cookieAnswer_encode]
  have hc := sym_fixed_get_mid [] ((u64Lits a.echo).map .lit) a.cookie.bytes 120
    (by simp [cookieSize]) (by simp [h1, u64Lits, u32Lits])
  have he := sym_u64_get a.cookie.bytes.data [] a.echo 120 (by simp [h1])
  simp only [List.nil_append, List.append_nil, List.length_nil, h1] at hc he
  simp only [Wire.codec, Codec.map, Codec.pair, hc, Option.map]
  simp only [cookieSize, Nat.zero_add, he, ↓reduceIte]

/-- Exact decoding of `HandshakeContents` for any 232-byte `SymBytes`. -/
theorem sym_handshakeContents_decode_of_len {p : SymBytes} (hp : p.length = 232) :
    Wire.decode (β := SymBytes) (α := HandshakeContents SymBytes) p =
      some ⟨⟨⟨(p.drop 0).take 24, by change ((p.drop 0).take 24).length = 24; simp [hp]⟩⟩,
            ⟨⟨(p.drop 24).take 32, by change ((p.drop 24).take 32).length = 32; simp [hp]⟩⟩,
            ⟨⟨(p.drop 56).take 64, by change ((p.drop 56).take 64).length = 64; simp [hp]⟩⟩,
            ⟨⟨(p.drop 120).take 112, by
              change ((p.drop 120).take 112).length = 112; simp [hp]⟩⟩⟩ := by
  simp only [Wire.decode, Codec.decode, WireBytes.size, hp, Wire.codec, Codec.map, Codec.pair]
  rw [sym_fixed_get 24 p 0 232 (by omega) (by omega)]
  simp only [Option.map, Nat.zero_add]
  rw [sym_fixed_get 32 p 24 232 (by omega) (by omega)]
  simp only [show (24 : Nat) + 32 = 56 by rfl]
  rw [sym_fixed_get 64 p 56 232 (by omega) (by omega)]
  simp only [show (56 : Nat) + 64 = 120 by rfl]
  rw [sym_fixed_get cookieSize p 120 232 (by simp [cookieSize]) (by omega)]
  simp [cookieSize]

/-- Inversion of `HandshakeContents` decoding. -/
theorem sym_handshakeContents_decode_eq_some {p : SymBytes} {inner : HandshakeContents SymBytes}
    (h : Wire.decode (β := SymBytes) p = some inner) :
    p.length = 232
    ∧ inner.baseNonce.bytes.data = WireBytes.slice p 0 24
    ∧ inner.sessionKey.bytes.data = WireBytes.slice p 24 56
    ∧ inner.cookieHash.bytes.data = WireBytes.slice p 56 120
    ∧ inner.cookie.bytes.data = WireBytes.slice p 120 232 := by
  simp only [Wire.decode, Codec.decode, WireBytes.size, Wire.codec, Codec.map, Codec.pair] at h
  cases h0 : (Codec.fixed (β := SymBytes) 24).get p 0 p.length with
  | none => simp [h0] at h
  | some r0 =>
    rcases r0 with ⟨b0, p0⟩
    obtain ⟨_, rfl, hb0⟩ := sym_fixed_get_eq_some h0
    simp only [h0, Option.map, Nat.zero_add] at h
    cases h1 : (Codec.fixed (β := SymBytes) 32).get p 24 p.length with
    | none => simp [h1] at h
    | some r1 =>
      rcases r1 with ⟨b1, p1⟩
      obtain ⟨_, rfl, hb1⟩ := sym_fixed_get_eq_some h1
      simp only [h1] at h
      cases h2 : (Codec.fixed (β := SymBytes) 64).get p 56 p.length with
      | none => simp [h2] at h
      | some r2 =>
        rcases r2 with ⟨b2, p2⟩
        obtain ⟨_, rfl, hb2⟩ := sym_fixed_get_eq_some h2
        simp only [h2] at h
        cases h3 : (Codec.fixed (β := SymBytes) cookieSize).get p 120 p.length with
        | none => simp [h3] at h
        | some r3 =>
          rcases r3 with ⟨b3, p3⟩
          obtain ⟨_, rfl, hb3⟩ := sym_fixed_get_eq_some h3
          simp only [h3] at h
          by_cases hlen : 232 = p.length
          · simp only [show (120 : Nat) + cookieSize = 232 by rfl, hlen, ↓reduceIte] at h
            cases h
            exact ⟨hlen.symm, hb0, hb1, hb2, hb3⟩
          · simp [cookieSize, hlen] at h

theorem sym_handshakeContents_encode (inner : HandshakeContents SymBytes) :
    Wire.encode (β := SymBytes) inner =
      inner.baseNonce.bytes.data ++ inner.sessionKey.bytes.data
        ++ inner.cookieHash.bytes.data ++ inner.cookie.bytes.data := by
  simp [Wire.encode, Codec.encode, Wire.codec, Codec.map, Codec.pair, Codec.fixed,
    WireBytes.empty, WireBytes.append, List.append_assoc]

theorem sym_handshakeContents_encode_len (inner : HandshakeContents SymBytes) :
    (Wire.encode (β := SymBytes) inner).length = 232 := by
  have h0 : inner.baseNonce.bytes.data.length = 24 := inner.baseNonce.bytes.size_eq
  have h1 : inner.sessionKey.bytes.data.length = 32 := inner.sessionKey.bytes.size_eq
  have h2 : inner.cookieHash.bytes.data.length = 64 := inner.cookieHash.bytes.size_eq
  have h3 : inner.cookie.bytes.data.length = 112 := inner.cookie.bytes.size_eq
  rw [sym_handshakeContents_encode]; simp [h0, h1, h2, h3]

theorem sym_handshakeContents_roundtrip (inner : HandshakeContents SymBytes) :
    Wire.decode (β := SymBytes) (Wire.encode (β := SymBytes) inner) = some inner := by
  have h0 : inner.baseNonce.bytes.data.length = 24 := inner.baseNonce.bytes.size_eq
  have h1 : inner.sessionKey.bytes.data.length = 32 := inner.sessionKey.bytes.size_eq
  have h2 : inner.cookieHash.bytes.data.length = 64 := inner.cookieHash.bytes.size_eq
  have h3 : inner.cookie.bytes.data.length = 112 := inner.cookie.bytes.size_eq
  rw [sym_handshakeContents_decode_of_len (sym_handshakeContents_encode_len inner)]
  congr 1
  cases inner with | mk bn sk ch oc =>
  cases bn with | mk bn => cases sk with | mk sk => cases ch with | mk ch => cases oc with | mk oc =>
  dsimp only at h0 h1 h2 h3 ⊢
  congr 1 <;> congr 1 <;> apply Fixed.ext <;> dsimp only <;>
    rw [sym_handshakeContents_encode] <;> dsimp only
  · simp [h0, List.append_assoc]
  · simp [h0, h1, List.append_assoc]
  · have := list_drop_take_mid (bn.data ++ sk.data) ch.data oc.data
    simpa [h0, h1, h2, List.append_assoc] using this
  · have := list_drop_take_mid (bn.data ++ sk.data ++ ch.data) oc.data []
    simpa [h0, h1, h2, h3, List.append_assoc] using this

private theorem sym_cookie_split (cookie : Cookie SymBytes) :
    CookieJar.split cookie =
      some (⟨⟨WireBytes.slice cookie.bytes.data 0 24, by
        rw [LawfulWireBytes.size_slice, cookie.bytes.size_eq]; decide⟩⟩,
        WireBytes.slice cookie.bytes.data 24 112) := by
  have hb : 0 + 24 ≤ WireBytes.size cookie.bytes.data := by
    rw [cookie.bytes.size_eq]; decide
  have hs : WireBytes.size (WireBytes.slice cookie.bytes.data 0 24) = 24 := by
    rw [LawfulWireBytes.size_slice, cookie.bytes.size_eq]; decide
  simp [CookieJar.split, Fixed.slice?, hb, Fixed.of?, hs, cookieSize]

/-- `CookieJar.makeWith` always succeeds on `SymBytes` and produces
`nonce || seal(key, nonce, encode(contents))`. -/
theorem sym_cookie_makeWith (jar : CookieJar SymKey) (now : Time)
    (idPk : PublicKey SymBytes .identity) (dhtPk : PublicKey SymBytes .node)
    (e : Entropy SymBytes SymKey) :
    ∃ c : Cookie SymBytes,
      jar.makeWith now idPk dhtPk e = (some c, e.nonce.2)
      ∧ c.bytes.data = e.nonce.1.bytes.data ++
          ofAtom (.seal jar.key.secret e.nonce.1.bytes.data
            (Wire.encode (β := SymBytes)
              (⟨now.toSeconds.toUInt64, idPk, dhtPk⟩ : CookieContents SymBytes))) := by
  let cc : CookieContents SymBytes := ⟨now.toSeconds.toUInt64, idPk, dhtPk⟩
  have hn : e.nonce.1.bytes.data.length = 24 := e.nonce.1.bytes.size_eq
  have hcc : (Wire.encode (β := SymBytes) cc).length = 72 := sym_cookieContents_encode_len cc
  have hsz : WireBytes.size (e.nonce.1.bytes.data ++
      ofAtom (.seal jar.key.secret e.nonce.1.bytes.data (Wire.encode (β := SymBytes) cc))) =
      cookieSize := by
    change (e.nonce.1.bytes.data ++ ofAtom _).length = 112
    simp [hn, Atom.wireLen, macSize, hcc]
  refine ⟨⟨⟨_, hsz⟩⟩, ?_, rfl⟩
  change ((if h : WireBytes.size (e.nonce.1.bytes.data ++
      ofAtom (.seal jar.key.secret e.nonce.1.bytes.data (Wire.encode (β := SymBytes) cc))) =
      cookieSize then some ⟨_, h⟩ else none).map Cookie.mk, e.nonce.2) = _
  simp [hsz]

/-- Opening a freshly made cookie at the same timestamp succeeds when
`now.toSeconds < 2^64`. -/
theorem sym_cookie_open_makeWith (jar : CookieJar SymKey) (now : Time)
    (idPk : PublicKey SymBytes .identity) (dhtPk : PublicKey SymBytes .node)
    (e : Entropy SymBytes SymKey) {c : Cookie SymBytes}
    (hmake : (jar.makeWith now idPk dhtPk e).1 = some c)
    (htime : now.toSeconds < 2 ^ 64) :
    jar.open now c = some (idPk, dhtPk) := by
  obtain ⟨c', hc', hdata⟩ := sym_cookie_makeWith jar now idPk dhtPk e
  rw [hc'] at hmake; cases hmake
  have hn : e.nonce.1.bytes.data.length = 24 := e.nonce.1.bytes.size_eq
  let cc : CookieContents SymBytes := ⟨now.toSeconds.toUInt64, idPk, dhtPk⟩
  have hcc : (Wire.encode (β := SymBytes) cc).length = 72 := sym_cookieContents_encode_len cc
  have hs0 : WireBytes.slice c.bytes.data 0 24 = e.nonce.1.bytes.data := by
    change (c.bytes.data.drop 0).take 24 = e.nonce.1.bytes.data
    rw [hdata, List.drop_zero, List.take_left' hn]
  have hs1 : WireBytes.slice c.bytes.data 24 112 =
      ofAtom (.seal jar.key.secret e.nonce.1.bytes.data (Wire.encode (β := SymBytes) cc)) := by
    change (c.bytes.data.drop 24).take 88 = _
    rw [hdata, List.drop_left' hn]
    apply List.take_of_length_le
    simp [Atom.wireLen, macSize, hcc, cc]
  have ht : now.toSeconds.toUInt64.toNat = now.toSeconds := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt htime]
  simp only [CookieJar.open, sym_cookie_split, SharedKey.openWire, SharedKey.openRaw,
    Primitives.open, hs1, asAtom?_ofAtom, hs0, and_self, ↓reduceIte,
    sym_cookieContents_roundtrip, cc, ht, bind, Option.bind, guard]
  simp

private theorem sym_shared_pub {r1 r2 : KeyRole} (a b : SymKey) :
    (SecretKey.mk (role := r1) a).shared
      (SecretKey.publicKey (β := SymBytes) (role := r2) ⟨b⟩) = some ⟨SymKey.mkDh a b⟩ := by
  simp [SecretKey.shared, SecretKey.publicKey, Primitives.shared, Primitives.publicKey]

private theorem sym_sealed_open_seal {α : Type} {s : Span} [Wire SymBytes α s]
    (k : SymKey) (n : Nonce SymBytes) (p : SymBytes) :
    (Sealed.mk (α := α) (Primitives.seal k n.bytes p)).open ⟨k⟩ n =
      Wire.decode (β := SymBytes) p := by
  simp [Sealed.open, SharedKey.openWire, SharedKey.openRaw, Primitives.open, Primitives.seal]

/-! ### Pure unfolding lemmas for `Tox.Session.Cookie` -/

private theorem openHandshakeWith_eq {β σ : Type} [WireBytes β] [Primitives β σ]
    (jar : CookieJar σ) (identity : SecretKey σ .identity) (now : Time)
    (hs : Handshake β) :
    openHandshakeWith jar identity now hs =
      if WireBytes.size hs.payload.cipher != handshakeCipherSize then none
      else match jar.open now hs.cookie with
        | none => none
        | some (peer, nodeId) =>
          if peer == identity.publicKey then none
          else match (identity.shared peer).bind (fun sh => hs.payload.open sh hs.nonce) with
            | none => none
            | some contents => finishOpenHandshake peer nodeId hs.cookie contents := by
  simp only [openHandshakeWith, openHandshakeM, openPeerWith, Id.run, bind, pure]
  split
  · rfl
  · cases jar.open now hs.cookie with
    | none => rfl
    | some pd =>
      rcases pd with ⟨peer, nodeId⟩
      dsimp only
      split
      · rfl
      · cases (identity.shared peer).bind (fun sh => hs.payload.open sh hs.nonce) <;> rfl

private theorem makeHandshakeWith_eq {β σ : Type} [WireBytes β] [Primitives β σ]
    (jar : CookieJar σ) (now : Time) (identity : SecretKey σ .identity)
    (cookie : Cookie β) (baseNonce : Nonce β) (sessionKey : PublicKey β .session)
    (peer : PublicKey β .identity) (peerNodeId : PublicKey β .node) (e : Entropy β σ) :
    makeHandshakeWith jar now identity cookie baseNonce sessionKey peer peerNodeId e =
      if jar.isOurs cookie || peer == identity.publicKey then (none, e)
      else match jar.makeWith now peer peerNodeId e with
        | (none, e') => (none, e')
        | (some reply, e') =>
          let body : HandshakeContents β :=
            ⟨baseNonce, sessionKey, sha512 cookie.bytes.data, reply⟩
          match sealPeerWith identity peer body e' with
          | (none, e'') => (none, e'')
          | (some (nonce, sealed), e'') => (some ⟨cookie, nonce, sealed⟩, e'') := by
  unfold makeHandshakeWith makeHandshakeM
  by_cases hg : (jar.isOurs cookie || peer == identity.publicKey) = true
  · simp [hg, StateT.run, pure, StateT.pure]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, StateT.run, bind, StateT.bind, pure]
    cases jar.makeWith now peer peerNodeId e with
    | mk r e' =>
      cases r with
      | none => rfl
      | some reply =>
        dsimp only [StateT.bind, bind]
        cases sealPeerWith identity peer
            (HandshakeContents.mk baseNonce sessionKey (sha512 cookie.bytes.data) reply) e' with
        | mk s e'' =>
          cases s with
          | none => rfl
          | some p => cases p; rfl

private theorem answerWith_eq {β σ : Type} [WireBytes β] [Primitives β σ]
    (jar : CookieJar σ) (now : Time) (dhtSecret : SecretKey σ .node)
    (selfIdentity : PublicKey β .identity) (request : CookieRequest β) (e : Entropy β σ) :
    jar.answerWith now dhtSecret selfIdentity request e =
      if WireBytes.size request.payload.cipher != cookieRequestCipherSize then (none, e)
      else match openPeerWith dhtSecret request.sender request.nonce request.payload with
        | none => (none, e)
        | some query =>
          if query.identity == selfIdentity then (none, e)
          else match jar.makeWith now query.identity request.sender e with
            | (none, e1) => (none, e1)
            | (some cookie, e1) =>
              match sealPeerWith dhtSecret request.sender
                  (CookieResponseContents.mk cookie query.echo) e1 with
              | (none, e2) => (none, e2)
              | (some (nonce, sealed), e2) => (some ⟨nonce, sealed⟩, e2) := by
  unfold CookieJar.answerWith CookieJar.answerM
  by_cases hsz : (WireBytes.size request.payload.cipher != cookieRequestCipherSize) = true
  · simp [hsz, StateT.run, pure, StateT.pure]
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte, StateT.run, bind, StateT.bind, pure, StateT.pure]
    cases openPeerWith dhtSecret request.sender request.nonce request.payload with
    | none => rfl
    | some query =>
      by_cases hself : (query.identity == selfIdentity) = true
      · simp only [hself, ↓reduceIte]; rfl
      · simp only [hself, Bool.false_eq_true, ↓reduceIte]
        dsimp only [StateT.bind, bind]
        cases jar.makeWith now query.identity request.sender e with
        | mk c? e1 =>
          cases c? with
          | none => rfl
          | some cookie =>
            dsimp only [StateT.bind, bind]
            cases sealPeerWith dhtSecret request.sender
                (CookieResponseContents.mk cookie query.echo) e1 with
            | mk s? e2 =>
              cases s? with
              | none => rfl
              | some p => cases p; rfl

/-! ### Generic `LawfulWireBytes` codec helpers -/

section GenericCodec

variable {β : Type} [WireBytes β] [LawfulWireBytes β]

private theorem wb_slice_mid (pre mid post : β) :
    WireBytes.slice (WireBytes.append (WireBytes.append pre mid) post)
        (WireBytes.size pre) (WireBytes.size pre + WireBytes.size mid) = mid := by
  rw [LawfulWireBytes.append_assoc,
    LawfulWireBytes.slice_append_right pre _ (Nat.le_refl _),
    Nat.sub_self, Nat.add_sub_cancel_left,
    LawfulWireBytes.slice_append_left mid post (Nat.le_refl _),
    LawfulWireBytes.slice_full]

private theorem wb_fixed_get_mid {n : Nat} (pre post : β) (b : Fixed β n) (stop : Nat)
    (h1 : WireBytes.size pre + n ≤ stop)
    (h2 : stop ≤ WireBytes.size (WireBytes.append (WireBytes.append pre b.data) post)) :
    (Codec.fixed n).get (WireBytes.append (WireBytes.append pre b.data) post)
        (WireBytes.size pre) stop = some (b, WireBytes.size pre + n) := by
  have hbound : WireBytes.size pre + n ≤
      WireBytes.size (WireBytes.append (WireBytes.append pre b.data) post) := Nat.le_trans h1 h2
  have hsl : WireBytes.slice (WireBytes.append (WireBytes.append pre b.data) post)
      (WireBytes.size pre) (WireBytes.size pre + n) = b.data := by
    have hm := wb_slice_mid pre b.data post
    rwa [b.size_eq] at hm
  simp only [Codec.fixed, h1, ↓reduceIte, Fixed.slice?, hbound, Fixed.of?, hsl, b.size_eq,
    ↓reduceDIte, Option.map]

private theorem wb_handshakeContents_encode (inner : HandshakeContents β) :
    Wire.encode (β := β) inner =
      WireBytes.append
        (WireBytes.append
          (WireBytes.append inner.baseNonce.bytes.data inner.sessionKey.bytes.data)
          inner.cookieHash.bytes.data)
        inner.cookie.bytes.data := by
  simp [Wire.encode, Codec.encode, Wire.codec, Codec.map, Codec.pair, Codec.fixed,
    LawfulWireBytes.empty_append]

private theorem wb_handshakeContents_encode_size (inner : HandshakeContents β) :
    WireBytes.size (Wire.encode (β := β) inner) = 232 := by
  rw [wb_handshakeContents_encode]
  simp only [LawfulWireBytes.size_append, inner.baseNonce.bytes.size_eq,
    inner.sessionKey.bytes.size_eq, inner.cookieHash.bytes.size_eq,
    inner.cookie.bytes.size_eq, cookieSize]

private theorem wb_handshakeContents_roundtrip (inner : HandshakeContents β) :
    Wire.decode (β := β) (Wire.encode (β := β) inner) = some inner := by
  have hsz := wb_handshakeContents_encode_size inner
  have h0 := inner.baseNonce.bytes.size_eq
  have h1 := inner.sessionKey.bytes.size_eq
  have h2 := inner.cookieHash.bytes.size_eq
  have h3 := inner.cookie.bytes.size_eq
  let a0 := inner.baseNonce.bytes.data
  let a1 := inner.sessionKey.bytes.data
  let a2 := inner.cookieHash.bytes.data
  let a3 := inner.cookie.bytes.data
  have g0 := wb_fixed_get_mid WireBytes.empty
    (WireBytes.append a1 (WireBytes.append a2 a3)) inner.baseNonce.bytes 232
    (by simp [LawfulWireBytes.size_empty])
    (by simp [a1, a2, a3, LawfulWireBytes.size_append, LawfulWireBytes.size_empty,
      h0, h1, h2, h3, cookieSize])
  have g1 := wb_fixed_get_mid a0 (WireBytes.append a2 a3) inner.sessionKey.bytes 232
    (by simp [a0, h0])
    (by simp [a0, a2, a3, LawfulWireBytes.size_append, h0, h1, h2, h3, cookieSize])
  have g2 := wb_fixed_get_mid (WireBytes.append a0 a1) a3 inner.cookieHash.bytes 232
    (by simp [a0, a1, LawfulWireBytes.size_append, h0, h1])
    (by simp [a0, a1, a3, LawfulWireBytes.size_append, h0, h1, h2, h3, cookieSize])
  have g3 := wb_fixed_get_mid (WireBytes.append (WireBytes.append a0 a1) a2) WireBytes.empty
    inner.cookie.bytes 232
    (by simp [a0, a1, a2, LawfulWireBytes.size_append, h0, h1, h2, cookieSize])
    (by simp [a0, a1, a2, LawfulWireBytes.size_append, LawfulWireBytes.size_empty,
      h0, h1, h2, h3, cookieSize])
  simp only [a0, a1, a2, a3, LawfulWireBytes.empty_append, LawfulWireBytes.append_empty,
    LawfulWireBytes.append_assoc, LawfulWireBytes.size_empty, LawfulWireBytes.size_append,
    h0, h1, h2] at g0 g1 g2 g3
  simp only [Wire.decode, Codec.decode, hsz]
  simp only [wb_handshakeContents_encode, LawfulWireBytes.append_assoc, Wire.codec, Codec.map,
    Codec.pair]
  simp only [g0, g1, g2, g3, Option.map]
  simp [cookieSize]

private theorem wb_friendRequestCodec_encode (nospam : Messaging.Nospam) (msg : β) :
    Messaging.contactRequestCodec.encode (nospam, msg) =
      WireBytes.append (WireBytes.ofBytes nospam.data) msg := by
  simp [Messaging.contactRequestCodec, Codec.encode, Codec.filterMap, Codec.pair,
    Codec.bytes, Codec.rest, LawfulWireBytes.empty_append]

private theorem wb_friendRequestCodec_roundtrip (nospam : Messaging.Nospam) (msg : β)
    (hlo : 1 ≤ WireBytes.size msg)
    (hhi : WireBytes.size msg ≤ Messaging.maxRecvContactRequestLength) :
    Messaging.contactRequestCodec.decode
        (Messaging.contactRequestCodec.encode (nospam, msg)) = some (nospam, msg) := by
  have hns : WireBytes.size (WireBytes.ofBytes (β := β) nospam.data) = 4 := by
    rw [size_ofBytes, nospam.size_eq]
  let enc := WireBytes.append (WireBytes.ofBytes (β := β) nospam.data) msg
  have hlen : WireBytes.size enc = 4 + WireBytes.size msg := by
    simp [enc, LawfulWireBytes.size_append, hns]
  have hsl0 : WireBytes.slice enc 0 4 = WireBytes.ofBytes nospam.data := by
    dsimp only [enc]
    rw [LawfulWireBytes.slice_append_left _ _ (by omega)]
    have hf := LawfulWireBytes.slice_full (WireBytes.ofBytes (β := β) nospam.data)
    rwa [hns] at hf
  have hsl1 : WireBytes.slice enc 4 (4 + WireBytes.size msg) = msg := by
    dsimp only [enc]
    rw [LawfulWireBytes.slice_append_right _ _ (by omega), hns, Nat.sub_self,
      Nat.add_sub_cancel_left, LawfulWireBytes.slice_full]
  have hof : Bytes.ofByteArray? (n := 4) nospam.data = some nospam := by
    simp [Bytes.ofByteArray?, nospam.size_eq]
  rw [wb_friendRequestCodec_encode]
  change Messaging.contactRequestCodec.decode enc = some (nospam, msg)
  simp only [Codec.decode, hlen, Messaging.contactRequestCodec, Codec.filterMap, Codec.pair,
    Codec.bytes, Codec.rest, Nat.zero_add, show 4 ≤ 4 + WireBytes.size msg by omega,
    Nat.le_refl, decide_true, Bool.and_self, ↓reduceIte, hsl0, hsl1,
    LawfulWireBytes.toBytes?_ofBytes, hof, bind, Option.bind, hlo, hhi, Option.map]

private theorem wb_friendRequest_decodes [Primitives β σ]
    (nospam : Messaging.Nospam) (pad19 : Fixed β 19)
    (sessPk : PublicKey β .session) (cookie fakeCookie : Cookie β) :
    let msg :=
      WireBytes.append
        (WireBytes.append
          (WireBytes.append pad19.data sessPk.bytes.data)
          (sha512 cookie.bytes.data).bytes.data)
        fakeCookie.bytes.data
    let payload := Messaging.contactRequestCodec.encode (nospam, msg)
    let plain := Wire.encode (⟨Messaging.onionContactRequest, payload⟩ : Wire.RequestBody β)
    WireBytes.size msg = 227
    ∧ 227 ≤ Messaging.maxSendContactRequestLength
    ∧ Messaging.contactRequestCodec.decode payload = some (nospam, msg)
    ∧ WireBytes.size plain = 232
    ∧ ∃ inner : HandshakeContents β,
        Wire.decode (β := β) plain = some inner
        ∧ inner.baseNonce.bytes.data =
            WireBytes.append
              (WireBytes.append
                (WireBytes.push WireBytes.empty Messaging.onionContactRequest)
                (WireBytes.ofBytes nospam.data))
              pad19.data
        ∧ inner.sessionKey = sessPk
        ∧ inner.cookieHash = sha512 cookie.bytes.data
        ∧ inner.cookie = fakeCookie := by
  intro msg payload plain
  have hmsg : WireBytes.size msg = 227 := by
    simp only [msg, LawfulWireBytes.size_append, pad19.size_eq, sessPk.bytes.size_eq,
      (sha512 cookie.bytes.data).bytes.size_eq, fakeCookie.bytes.size_eq, cookieSize]
  have hsend : 227 ≤ Messaging.maxSendContactRequestLength := by decide
  have hdecRaw : Messaging.contactRequestCodec.decode payload = some (nospam, msg) :=
    wb_friendRequestCodec_roundtrip nospam msg (by omega)
      (by rw [hmsg]; decide)
  let bnData : β :=
    WireBytes.append
      (WireBytes.append
        (WireBytes.push WireBytes.empty Messaging.onionContactRequest)
        (WireBytes.ofBytes nospam.data))
      pad19.data
  have hbn : WireBytes.size bnData = 24 := by
    simp only [bnData, LawfulWireBytes.size_append, LawfulWireBytes.size_push,
      LawfulWireBytes.size_empty, size_ofBytes, nospam.size_eq, pad19.size_eq]
  let inner : HandshakeContents β :=
    ⟨⟨⟨bnData, hbn⟩⟩, sessPk, sha512 cookie.bytes.data, fakeCookie⟩
  have heq : plain = Wire.encode (β := β) inner := by
    rw [wb_handshakeContents_encode]
    simp only [plain, payload, msg, inner, bnData, Wire.encode, Codec.encode, Wire.codec,
      Codec.map, Codec.pair, Codec.u8, Codec.rest, wb_friendRequestCodec_encode,
      LawfulWireBytes.append_assoc]
  refine ⟨hmsg, hsend, hdecRaw, ?_, inner, ?_, rfl, rfl, rfl, rfl⟩
  · rw [heq, wb_handshakeContents_encode_size]
  · rw [heq, wb_handshakeContents_roundtrip]

private theorem wb_cookie_split (cookie : Cookie β) :
    CookieJar.split cookie =
      some (⟨⟨WireBytes.slice cookie.bytes.data 0 24, by
        rw [LawfulWireBytes.size_slice, cookie.bytes.size_eq]; decide⟩⟩,
        WireBytes.slice cookie.bytes.data 24 112) := by
  have hb : 0 + 24 ≤ WireBytes.size cookie.bytes.data := by
    rw [cookie.bytes.size_eq]; decide
  have hs : WireBytes.size (WireBytes.slice cookie.bytes.data 0 24) = 24 := by
    rw [LawfulWireBytes.size_slice, cookie.bytes.size_eq]; decide
  simp [CookieJar.split, Fixed.slice?, hb, Fixed.of?, hs, cookieSize]

private theorem wb_byteAt?_singleton (b : UInt8) :
    WireBytes.byteAt? (WireBytes.ofBytes (β := β) (ByteArray.empty.push b)) 0 = some b := by
  rw [LawfulWireBytes.byteAt?_ofBytes]
  rfl

private theorem wb_byteAt?_push_mid (pre post : β) (b : UInt8) :
    WireBytes.byteAt? (WireBytes.append (WireBytes.push pre b) post) (WireBytes.size pre) =
      some b := by
  rw [LawfulWireBytes.byteAt?_append, LawfulWireBytes.size_push,
    ite_eq_left (Nat.lt_succ_self _), LawfulWireBytes.push_eq_append,
    LawfulWireBytes.byteAt?_append, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self,
    wb_byteAt?_singleton]

private theorem wb_u32_put_size (x : UInt32) (acc : β) :
    WireBytes.size ((Codec.u32 (β := β)).put x acc) = WireBytes.size acc + 4 := by
  simp only [Codec.u32, LawfulWireBytes.size_push, Nat.add_assoc]

private theorem wb_u32_get_put (pre post : β) (x : UInt32) (stop : Nat)
    (hstop : WireBytes.size pre + 4 ≤ stop) :
    (Codec.u32 (β := β)).get (WireBytes.append ((Codec.u32 (β := β)).put x pre) post)
        (WireBytes.size pre) stop = some (x, WireBytes.size pre + 4) := by
  let b0 := (x >>> 24).toUInt8
  let b1 := (x >>> 16).toUInt8
  let b2 := (x >>> 8).toUInt8
  let b3 := x.toUInt8
  let p0 := WireBytes.push pre b0
  let p1 := WireBytes.push p0 b1
  let p2 := WireBytes.push p1 b2
  let p3 := WireBytes.push p2 b3
  have step : ∀ (a rest : β) (c : UInt8),
      WireBytes.append (WireBytes.push a c) rest =
        WireBytes.append a (WireBytes.append (WireBytes.ofBytes (ByteArray.empty.push c)) rest) := by
    intro a rest c
    rw [LawfulWireBytes.push_eq_append, LawfulWireBytes.append_assoc]
  have g3 : WireBytes.byteAt? (WireBytes.append p3 post) (WireBytes.size pre + 3) = some b3 := by
    have h := wb_byteAt?_push_mid p2 post b3
    simpa [p3, p2, p1, p0, LawfulWireBytes.size_push, Nat.add_assoc] using h
  have g2 : WireBytes.byteAt? (WireBytes.append p3 post) (WireBytes.size pre + 2) = some b2 := by
    have h := wb_byteAt?_push_mid p1
      (WireBytes.append (WireBytes.ofBytes (ByteArray.empty.push b3)) post) b2
    rw [show WireBytes.append p3 post = _ from step p2 post b3]
    simpa [p2, p1, p0, LawfulWireBytes.size_push, Nat.add_assoc] using h
  have g1 : WireBytes.byteAt? (WireBytes.append p3 post) (WireBytes.size pre + 1) = some b1 := by
    rw [show WireBytes.append p3 post = _ from step p2 post b3,
      show WireBytes.append p2 _ = _ from step p1 _ b2]
    have h := wb_byteAt?_push_mid p0
      (WireBytes.append (WireBytes.ofBytes (ByteArray.empty.push b2))
        (WireBytes.append (WireBytes.ofBytes (ByteArray.empty.push b3)) post)) b1
    simpa [p1, p0, LawfulWireBytes.size_push] using h
  have g0 : WireBytes.byteAt? (WireBytes.append p3 post) (WireBytes.size pre) = some b0 := by
    rw [show WireBytes.append p3 post = _ from step p2 post b3,
      show WireBytes.append p2 _ = _ from step p1 _ b2,
      show WireBytes.append p1 _ = _ from step p0 _ b1]
    exact wb_byteAt?_push_mid pre _ b0
  change (if WireBytes.size pre + 4 ≤ stop then do
      let y0 ← WireBytes.byteAt? (WireBytes.append p3 post) (WireBytes.size pre)
      let y1 ← WireBytes.byteAt? (WireBytes.append p3 post) (WireBytes.size pre + 1)
      let y2 ← WireBytes.byteAt? (WireBytes.append p3 post) (WireBytes.size pre + 2)
      let y3 ← WireBytes.byteAt? (WireBytes.append p3 post) (WireBytes.size pre + 3)
      some (y0.toUInt32 <<< 24 ||| y1.toUInt32 <<< 16 ||| y2.toUInt32 <<< 8 ||| y3.toUInt32,
        WireBytes.size pre + 4)
    else none) = some (x, WireBytes.size pre + 4)
  simp only [hstop, ↓reduceIte, g0, g1, g2, g3, bind, Option.bind, b0, b1, b2, b3,
    u32_bytes_recombine]

private theorem wb_u32_put_append (x : UInt32) (acc : β) :
    (Codec.u32 (β := β)).put x acc =
      WireBytes.append acc ((Codec.u32 (β := β)).put x WireBytes.empty) := by
  simp only [Codec.u32, LawfulWireBytes.push_eq_append, LawfulWireBytes.empty_append,
    LawfulWireBytes.append_assoc]

private theorem wb_cookieContents_encode_size (c : CookieContents β) :
    WireBytes.size (Wire.encode (β := β) c) = 72 := by
  simp only [Wire.encode, Codec.encode, Wire.codec, Codec.map, Codec.pair, Codec.fixed,
    Codec.u64, LawfulWireBytes.size_append, wb_u32_put_size, LawfulWireBytes.size_empty,
    c.identity.bytes.size_eq, c.nodeId.bytes.size_eq]

private theorem wb_cookieContents_roundtrip (c : CookieContents β) :
    Wire.decode (β := β) (Wire.encode (β := β) c) = some c := by
  let tHi := (Codec.u32 (β := β)).put (c.time >>> 32).toUInt32 WireBytes.empty
  let tAll := (Codec.u32 (β := β)).put c.time.toUInt32 tHi
  let tail := WireBytes.append c.identity.bytes.data c.nodeId.bytes.data
  have htHi : WireBytes.size tHi = 4 := by
    simp [tHi, wb_u32_put_size, LawfulWireBytes.size_empty]
  have htAll : WireBytes.size tAll = 8 := by
    simp [tAll, wb_u32_put_size, htHi]
  have henc : Wire.encode (β := β) c = WireBytes.append tAll tail := by
    simp only [Wire.encode, Codec.encode, Wire.codec, Codec.map, Codec.pair, Codec.fixed,
      Codec.u64, tAll, tHi, tail, LawfulWireBytes.append_assoc]
  have hsz := wb_cookieContents_encode_size c
  have hu0 : (Codec.u32 (β := β)).get (WireBytes.append tAll tail) 0 72 =
      some ((c.time >>> 32).toUInt32, 4) := by
    have h := wb_u32_get_put WireBytes.empty
      (WireBytes.append ((Codec.u32 (β := β)).put c.time.toUInt32 WireBytes.empty) tail)
      (c.time >>> 32).toUInt32 72 (by simp [LawfulWireBytes.size_empty])
    rw [LawfulWireBytes.size_empty] at h
    rw [show tAll = WireBytes.append tHi
        ((Codec.u32 (β := β)).put c.time.toUInt32 WireBytes.empty) from wb_u32_put_append _ _,
      LawfulWireBytes.append_assoc]
    exact h
  have hu1 : (Codec.u32 (β := β)).get (WireBytes.append tAll tail) 4 72 =
      some (c.time.toUInt32, 8) := by
    have h := wb_u32_get_put tHi tail c.time.toUInt32 72 (by omega)
    rwa [htHi] at h
  have hi := wb_fixed_get_mid tAll c.nodeId.bytes.data c.identity.bytes 72
    (by omega)
    (by simp [LawfulWireBytes.size_append, htAll, c.identity.bytes.size_eq,
      c.nodeId.bytes.size_eq])
  have hd := wb_fixed_get_mid (WireBytes.append tAll c.identity.bytes.data) WireBytes.empty
    c.nodeId.bytes 72
    (by simp [LawfulWireBytes.size_append, htAll, c.identity.bytes.size_eq])
    (by simp [LawfulWireBytes.size_append, LawfulWireBytes.size_empty, htAll,
      c.identity.bytes.size_eq, c.nodeId.bytes.size_eq])
  simp only [LawfulWireBytes.append_empty, LawfulWireBytes.append_assoc,
    LawfulWireBytes.size_append, htAll, c.identity.bytes.size_eq] at hi hd
  simp only [Wire.decode, Codec.decode, hsz]
  simp only [henc, Wire.codec, Codec.map, Codec.pair, Codec.u64, bind, Option.bind,
    hu0, hu1, u64_halves_recombine]
  simp only [tail, hi, hd, Option.map, ↓reduceIte]

/-- Under `LawfulWireBytes` and `LawfulPrimitives`, `CookieJar.makeWith` always
succeeds and `CookieJar.open` accepts the resulting cookie at the same timestamp
when `now.toSeconds < 2^64`. -/
theorem cookie_open_makeWith {σ : Type} [Primitives β σ] [LawfulPrimitives β σ]
    (jar : CookieJar σ) (now : Time) (idPk : PublicKey β .identity)
    (dhtPk : PublicKey β .node) (e : Entropy β σ) (htime : now.toSeconds < 2 ^ 64) :
    ∃ c : Cookie β,
      jar.makeWith now idPk dhtPk e = (some c, e.nonce.2)
      ∧ jar.open now c = some (idPk, dhtPk) := by
  let cc : CookieContents β := ⟨now.toSeconds.toUInt64, idPk, dhtPk⟩
  let ct := Primitives.seal jar.key.secret e.nonce.1.bytes (Wire.encode (β := β) cc)
  have hn : WireBytes.size e.nonce.1.bytes.data = 24 := e.nonce.1.bytes.size_eq
  have hct : WireBytes.size ct = 88 := by
    simp only [ct, LawfulPrimitives.seal_size, wb_cookieContents_encode_size, macSize]
  have hsz : WireBytes.size (WireBytes.append e.nonce.1.bytes.data ct) = cookieSize := by
    simp only [LawfulWireBytes.size_append, hn, hct, cookieSize]
  let c : Cookie β := ⟨⟨WireBytes.append e.nonce.1.bytes.data ct, hsz⟩⟩
  refine ⟨c, ?_, ?_⟩
  · change ((if h : WireBytes.size (WireBytes.append e.nonce.1.bytes.data ct) = cookieSize
      then some ⟨_, h⟩ else none).map Cookie.mk, e.nonce.2) = (some c, e.nonce.2)
    simp [hsz, c]
  · have hs0 : WireBytes.slice c.bytes.data 0 24 = e.nonce.1.bytes.data := by
      dsimp only [c]
      rw [LawfulWireBytes.slice_append_left _ _ (by omega)]
      have hf := LawfulWireBytes.slice_full e.nonce.1.bytes.data
      rwa [hn] at hf
    have hs1 : WireBytes.slice c.bytes.data 24 112 = ct := by
      dsimp only [c]
      rw [LawfulWireBytes.slice_append_right _ _ (by omega), hn, Nat.sub_self,
        show (112 : Nat) - 24 = WireBytes.size ct by omega, LawfulWireBytes.slice_full]
    have hnf : (⟨WireBytes.slice c.bytes.data 0 24, by
        rw [LawfulWireBytes.size_slice, c.bytes.size_eq]; decide⟩ : Fixed β 24) =
        e.nonce.1.bytes := Fixed.ext hs0
    have ht : now.toSeconds.toUInt64.toNat = now.toSeconds := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt htime]
    simp only [CookieJar.open, wb_cookie_split, SharedKey.openWire, SharedKey.openRaw,
      hnf, hs1, ct, LawfulPrimitives.open_seal, wb_cookieContents_roundtrip, cc, ht,
      bind, Option.bind, guard]
    simp

end GenericCodec

/-! ### (b) Literal coalescing and cross-protocol contact-request confusion

`Messaging.ClientOp.addContact` and `Messaging.contactRequestCodec` are generic
over `β`, so `SymBytes` can carry a symbolic `sha512` or `PublicKey` directly.
Below, `contactRequest_decodes_as_handshakeContents` and
`contactRequest_opens_as_handshake` target `Messaging.contactRequestCodec`
wrapped in `Wire.RequestBody` over `SymBytes`, and
`contactRequest_opens_as_handshake_bytes` gives the concrete `ByteArray`
counterpart under `LawfulPrimitives ByteArray σ`. -/

/-- Adjacent literal `ofBytes` chunks coalesce with no join boundary retained. -/
theorem lit_coalesce (a b : ByteArray) :
    WireBytes.append (WireBytes.ofBytes (β := SymBytes) a) (WireBytes.ofBytes b) =
      WireBytes.ofBytes (a ++ b) :=
  (LawfulWireBytes.ofBytes_append a b).symm

/-- A 232-byte `Wire.RequestBody` carrying `Messaging.onionContactRequest` (32)
and a `Messaging.contactRequestCodec` payload (4-byte `nospam` plus a 227-byte
message embedding `sessPk` and `sha512(cookie)`) stays within
`Messaging.maxSendContactRequestLength`, round-trips through
`Messaging.contactRequestCodec.decode`, and decodes as `HandshakeContents`.
The 24-byte `baseNonce` straddles the tag byte, `nospam`, and the first 19 bytes
of `msg`, showing `SymBytes` creates no fake disjointness. -/
theorem contactRequest_decodes_as_handshakeContents
    (nospam : Messaging.Nospam) (pad19 : Fixed SymBytes 19)
    (sessPk : PublicKey SymBytes .session) (cookie fakeCookie : Cookie SymBytes) :
    let msg := pad19.data ++ sessPk.bytes.data
      ++ (sha512 cookie.bytes.data).bytes.data ++ fakeCookie.bytes.data
    let payload := Messaging.contactRequestCodec.encode (nospam, msg)
    let plain := Wire.encode (⟨Messaging.onionContactRequest, payload⟩ : Wire.RequestBody SymBytes)
    WireBytes.size msg = 227
    ∧ 227 ≤ Messaging.maxSendContactRequestLength
    ∧ Messaging.contactRequestCodec.decode payload = some (nospam, msg)
    ∧ plain.length = 232
    ∧ ∃ inner : HandshakeContents SymBytes,
        Wire.decode (β := SymBytes) plain = some inner
        ∧ inner.baseNonce.bytes.data =
            [.lit 0x20] ++ WireBytes.ofBytes nospam.data ++ pad19.data
        ∧ inner.sessionKey = sessPk
        ∧ inner.cookieHash = sha512 cookie.bytes.data
        ∧ inner.cookie = fakeCookie :=
  wb_friendRequest_decodes nospam pad19 sessPk cookie fakeCookie

/-- A 227-byte contact request encoded with `Messaging.contactRequestCodec` and
`Wire.RequestBody` and sealed under `DH(idA, idB)` passes `openHandshakeWith`
with attacker-chosen `sessPk` when `idA ≠ idB`. This shows the whole-node
`HandshakePolicy` fails for the classic protocol if `Rendezvous` seals an
attacker-chosen 227-byte contact request under the shared identity DH key. -/
theorem contactRequest_opens_as_handshake
    (jarB : CookieJar SymKey) (idA idB : SymKey) (hne : idA ≠ idB)
    (now : Time) (htime : now.toSeconds < 2 ^ 64)
    (eCk : Entropy SymBytes SymKey) (frNonce : Nonce SymBytes)
    (dhtPk : PublicKey SymBytes .node)
    (nospam : Messaging.Nospam) (pad19 : Fixed SymBytes 19)
    (sessPk : PublicKey SymBytes .session) (fakeCookie : Cookie SymBytes)
    {cookieB : Cookie SymBytes}
    (hck : (jarB.makeWith now (SecretKey.publicKey ⟨idA⟩) dhtPk eCk).1 = some cookieB) :
    let msg := pad19.data ++ sessPk.bytes.data
      ++ (sha512 cookieB.bytes.data).bytes.data ++ fakeCookie.bytes.data
    let payload := Messaging.contactRequestCodec.encode (nospam, msg)
    let frPlain := Wire.encode (⟨Messaging.onionContactRequest, payload⟩ : Wire.RequestBody SymBytes)
    let frCipher := Primitives.seal (SymKey.mkDh idA idB) frNonce.bytes frPlain
    WireBytes.size msg = 227
    ∧ 227 ≤ Messaging.maxSendContactRequestLength
    ∧ Messaging.contactRequestCodec.decode payload = some (nospam, msg)
    ∧ ∃ opened, openHandshakeWith jarB ⟨idB⟩ now ⟨cookieB, frNonce, ⟨frCipher⟩⟩ = some opened
        ∧ opened.identity = SecretKey.publicKey ⟨idA⟩
        ∧ opened.sessionKey = sessPk := by
  intro msg payload frPlain frCipher
  obtain ⟨hmsg, hsend, hraw, hlen, inner, hdec, _, hsk, hch, _⟩ :=
    contactRequest_decodes_as_handshakeContents nospam pad19 sessPk cookieB fakeCookie
  have hopen :=
    sym_cookie_open_makeWith jarB now (SecretKey.publicKey ⟨idA⟩) dhtPk eCk hck htime
  have hcsz : WireBytes.size frCipher = handshakeCipherSize := by
    change (ofAtom (.seal _ _ frPlain)).length = 248
    simp only [ofAtom_length, Atom.wireLen, macSize, frPlain, payload, msg, hlen]
  have hpkNe : (SecretKey.publicKey (β := SymBytes) (role := .identity) ⟨idA⟩) ≠
      SecretKey.publicKey ⟨idB⟩ := fun h => hne (sym_publicKey_inj h)
  refine ⟨hmsg, hsend, hraw,
    ⟨SecretKey.publicKey ⟨idA⟩, dhtPk, inner.baseNonce, inner.sessionKey, inner.cookie⟩,
    ?_, rfl, hsk⟩
  rw [openHandshakeWith_eq]
  simp only [hcsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hopen, beq_iff_eq, hpkNe,
    sym_shared_pub, SymKey.mkDh_comm idB idA, Option.bind, frCipher, sym_sealed_open_seal,
    frPlain, payload, msg, hdec, finishOpenHandshake, hch, beq_self_eq_true]

/-- Concrete `ByteArray` counterpart of `contactRequest_opens_as_handshake`,
stated directly against `Messaging.contactRequestCodec` (the codec used for
`Messaging.ClientOp.addContact`) under `LawfulPrimitives ByteArray σ`. -/
theorem contactRequest_opens_as_handshake_bytes
    {σ : Type} [Primitives ByteArray σ] [LawfulPrimitives ByteArray σ]
    (jarB : CookieJar σ) (idA idB : SecretKey σ .identity)
    (hne : (idA.publicKey : PublicKey ByteArray .identity) ≠ idB.publicKey)
    (shared : SharedKey σ)
    (hsh : idA.shared (idB.publicKey : PublicKey ByteArray .identity) = some shared)
    (now : Time) (htime : now.toSeconds < 2 ^ 64)
    (eCk : Entropy ByteArray σ) (frNonce : Nonce ByteArray)
    (dhtPk : PublicKey ByteArray .node)
    (nospam : Messaging.Nospam) (pad19 : Fixed ByteArray 19)
    (sessPk : PublicKey ByteArray .session) (fakeCookie : Cookie ByteArray)
    {cookieB : Cookie ByteArray}
    (hck : (jarB.makeWith now idA.publicKey dhtPk eCk).1 = some cookieB) :
    let msg : ByteArray := pad19.data ++ sessPk.bytes.data
      ++ (sha512 cookieB.bytes.data).bytes.data ++ fakeCookie.bytes.data
    let payload : ByteArray := Messaging.contactRequestCodec.encode (nospam, msg)
    let frPlain : ByteArray :=
      Wire.encode (⟨Messaging.onionContactRequest, payload⟩ : Wire.RequestBody ByteArray)
    let frCipher : ByteArray := Primitives.seal shared.secret frNonce.bytes frPlain
    msg.size = 227
    ∧ msg.size ≤ Messaging.maxSendContactRequestLength
    ∧ Messaging.contactRequestCodec.decode payload = some (nospam, msg)
    ∧ ∃ opened, openHandshakeWith jarB idB now ⟨cookieB, frNonce, ⟨frCipher⟩⟩ = some opened
        ∧ opened.identity = idA.publicKey
        ∧ opened.sessionKey = sessPk := by
  intro msg payload frPlain frCipher
  obtain ⟨hmsg, hsend, hraw, hlen, inner, hdec, _, hsk, hch, _⟩ :=
    wb_friendRequest_decodes (β := ByteArray) nospam pad19 sessPk cookieB fakeCookie
  have hmsgSz : msg.size = 227 := hmsg
  have hdecCodec : Messaging.contactRequestCodec.decode payload = some (nospam, msg) := hraw
  obtain ⟨c', hc', hopen'⟩ :=
    cookie_open_makeWith jarB now idA.publicKey dhtPk eCk htime
  rw [hc'] at hck; cases hck
  have hshBA : idB.shared (idA.publicKey : PublicKey ByteArray .identity) = some shared := by
    simp only [SecretKey.shared, SecretKey.publicKey] at hsh ⊢
    rw [LawfulPrimitives.shared_comm idB.secret idA.secret]
    exact hsh
  have hcsz : WireBytes.size frCipher = handshakeCipherSize := by
    rw [show frCipher = Primitives.seal shared.secret frNonce.bytes frPlain from rfl,
      LawfulPrimitives.seal_size]
    have hplen : WireBytes.size frPlain = 232 := hlen
    rw [hplen]; rfl
  have hdec' : Wire.decode (β := ByteArray) frPlain = some inner := hdec
  refine ⟨hmsgSz, by omega, hdecCodec,
    ⟨idA.publicKey, dhtPk, inner.baseNonce, inner.sessionKey, inner.cookie⟩, ?_, rfl, hsk⟩
  rw [openHandshakeWith_eq]
  simp only [hcsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hopen', beq_iff_eq, hne,
    hshBA, Option.bind, Sealed.open, SharedKey.openWire, SharedKey.openRaw, frCipher,
    LawfulPrimitives.open_seal, bind, hdec', finishOpenHandshake, hch, beq_self_eq_true]

/-! ### (c) Dolev-Yao adversary, authenticity, guards, and reflection -/

/-- Initial adversary knowledge: compromised secret keys and observed messages. -/
structure Knowledge where
  keys : SymKey → Prop
  msgs : SymBytes → Prop

mutual
  /-- Secret keys derivable by a Dolev-Yao adversary. -/
  inductive DerivesKey (K : Knowledge) : SymKey → Prop where
    | init {k} : K.keys k → DerivesKey K k
    | adv (id : Nat) : DerivesKey K (.adv id)
    | derive {s} : DerivesKey K s → (idx : Nat) → DerivesKey K (.derived s idx)
    | signBox {s} : DerivesKey K s → DerivesKey K (.signBox s)
    | dh {k k'} : DerivesKey K k → Derives K (ofAtom (.pub k')) →
        DerivesKey K (SymKey.mkDh k k')
    | x25519 {k k'} : DerivesKey K k → Derives K (ofAtom (.pub k')) →
        DerivesKey K (SymKey.mkX25519 k k')
    | noiseInit (b : Bytes 64) (half : Bool) : DerivesKey K (.noiseInit b half)
    | noiseMix {ck0 ck1 dh} : DerivesKey K ck0 → DerivesKey K ck1 → DerivesKey K dh →
        (which : Fin 3) → DerivesKey K (.noiseMix ck0 ck1 dh which)
    | noiseSplit {ck0 ck1} : DerivesKey K ck0 → DerivesKey K ck1 →
        (which : Bool) → DerivesKey K (.noiseSplit ck0 ck1 which)

  /-- Symbolic wire-byte strings derivable by a Dolev-Yao adversary. -/
  inductive Derives (K : Knowledge) : SymBytes → Prop where
    | init {m} : K.msgs m → Derives K m
    | empty : Derives K []
    | lit (b : UInt8) : Derives K [.lit b]
    | append {a b} : Derives K a → Derives K b → Derives K (a ++ b)
    | slice {a} : Derives K a → (lo hi : Nat) → Derives K (WireBytes.slice a lo hi)
    | pub {k} : DerivesKey K k → Derives K (ofAtom (.pub k))
    | signPub {k} : DerivesKey K k → Derives K (ofAtom (.signPub k))
    | signBoxPub {k} : Derives K (ofAtom (.signPub k)) →
        Derives K (ofAtom (.pub (.signBox k)))
    | seal {k n p} : DerivesKey K k → Derives K n → Derives K p →
        Derives K (ofAtom (.seal k n p))
    | «open» {k n p} : DerivesKey K k → Derives K (ofAtom (.seal k n p)) →
        Derives K p
    | aeadSeal {k ad p} : DerivesKey K k → Derives K ad → Derives K p →
        Derives K (ofAtom (.aead k ad p))
    | aeadOpen {k ad p} : DerivesKey K k → Derives K (ofAtom (.aead k ad p)) →
        Derives K p
    | xchachaSeal {k n p} : DerivesKey K k → Derives K n → Derives K p →
        Derives K (ofAtom (.xchacha k n p))
    | xchachaOpen {k n p} : DerivesKey K k → Derives K (ofAtom (.xchacha k n p)) →
        Derives K p
    | sha256 {m} : Derives K m → Derives K (ofAtom (.sha256 m))
    | sha512 {m} : Derives K m → Derives K (ofAtom (.sha512 m))
    | blake2b {m} : Derives K m → Derives K (ofAtom (.blake2b m))
    | sign {k m} : DerivesKey K k → Derives K m → Derives K (ofAtom (.sign k m))
    | mac {k m} : DerivesKey K k → Derives K m → Derives K (ofAtom (.mac k m))
    | nonce {s} : DerivesKey K s → (idx : Nat) →
        Derives K (ofAtom (.nonce s idx zeroOff))
    | nonceAdd {n : Fixed SymBytes 24} : Derives K n.data → (k : Nat) →
        Derives K (symNonceAdd n k).data
end

theorem Derives.lits (K : Knowledge) (xs : List UInt8) : Derives K (xs.map .lit) := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih => exact .append (.lit x) ih

theorem Derives.ofBytes (K : Knowledge) (b : ByteArray) :
    Derives K (WireBytes.ofBytes b) :=
  Derives.lits K b.data.toList

theorem not_derivesKey_fresh {K : Knowledge} {i : Nat} (h : ¬ K.keys (.fresh i)) :
    ¬ DerivesKey K (.fresh i) := by
  intro hd
  generalize heq : SymKey.fresh i = target at hd
  cases hd with
  | init hk => exact h (heq ▸ hk)
  | adv _ => cases heq
  | derive _ _ => cases heq
  | signBox _ => cases heq
  | dh _ _ => exact SymKey.mkDh_ne_fresh _ _ i heq.symm
  | x25519 _ _ => exact SymKey.mkX25519_ne_fresh _ _ i heq.symm
  | noiseInit _ _ => cases heq
  | noiseMix _ _ _ _ => cases heq
  | noiseSplit _ _ _ => cases heq

/-- A DH shared key `mkDh a b` is underivable unless present in `K.keys` or one
of `a`, `b` is derivable. -/
theorem not_derivesKey_mkDh {K : Knowledge} {a b : SymKey}
    (hinit : ¬ K.keys (SymKey.mkDh a b))
    (ha : ¬ DerivesKey K a) (hb : ¬ DerivesKey K b) :
    ¬ DerivesKey K (SymKey.mkDh a b) := by
  intro hd
  generalize heq : SymKey.mkDh a b = target at hd
  cases hd with
  | init hk => exact hinit (heq ▸ hk)
  | adv i => exact SymKey.mkDh_ne_adv a b i heq
  | derive _ i => exact SymKey.mkDh_ne_derived a b _ i heq
  | signBox _ => exact SymKey.mkDh_ne_signBox a b _ heq
  | dh hk _ =>
    rcases SymKey.mkDh_eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ha hk
    · exact hb hk
  | x25519 _ _ => exact SymKey.mkDh_ne_mkX25519 a b _ _ heq
  | noiseInit bs half => exact SymKey.mkDh_ne_noiseInit a b bs half heq
  | noiseMix _ _ _ w => exact SymKey.mkDh_ne_noiseMix a b _ _ _ w heq
  | noiseSplit _ _ w => exact SymKey.mkDh_ne_noiseSplit a b _ _ w heq

mutual
  /-- Recursive validity invariant on destructible atoms. Every `.seal k n p`
  reachable through `open`, `aeadOpen`, `xchachaOpen`, or `nonceAdd` unwrapping
  satisfies `P k n p`. -/
  def AtomOk (P : SymKey → SymBytes → SymBytes → Prop) : Atom → Prop
    | .seal k n p => P k n p ∧ ListOk P p
    | .aead _ _ p => ListOk P p
    | .xchacha _ _ p => ListOk P p
    | .nonceShift b _ => ListOk P b
    | _ => True
  termination_by a => sizeOf a

  def ByteOk (P : SymKey → SymBytes → SymBytes → Prop) : SymByte → Prop
    | .lit _ => True
    | .atom a _ => AtomOk P a
  termination_by b => sizeOf b

  def ListOk (P : SymKey → SymBytes → SymBytes → Prop) : List SymByte → Prop
    | [] => True
    | x :: xs => ByteOk P x ∧ ListOk P xs
  termination_by xs => sizeOf xs
end

private theorem listOk_iff {P} {xs : SymBytes} :
    ListOk P xs ↔ ∀ x ∈ xs, ByteOk P x := by
  induction xs with
  | nil => simp [ListOk]
  | cons x xs ih => simp [ListOk, ih]

private theorem listOk_ofAtom {P} {a : Atom} :
    ListOk P (ofAtom a) ↔ AtomOk P a := by
  rw [listOk_iff]
  constructor
  · intro h
    have h0 := h _ (mem_ofAtom_zero a)
    simpa [ByteOk] using h0
  · intro ha x hx
    rcases mem_ofAtom hx with ⟨_, _, rfl⟩
    simpa [ByteOk] using ha

private theorem listOk_map_lit {P} (xs : List UInt8) : ListOk P (xs.map .lit) := by
  rw [listOk_iff]
  intro x hx
  rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
  simp [ByteOk]

private theorem listOk_unpackShift {P} {bs : SymBytes} (h : ListOk P bs) :
    ListOk P (unpackShift bs).1 := by
  cases bs with
  | nil => simpa [unpackShift] using h
  | cons x rest =>
    cases x with
    | lit _ => simpa [unpackShift] using h
    | atom a i =>
      cases a <;> cases i
      case nonceShift.zero b off =>
        rw [unpackShift.eq_def]
        simp only [decide_eq_true_eq]
        split
        · split
          · simp only [ListOk, ByteOk, AtomOk] at h
            exact h.1
          · exact h
        · exact h
      all_goals simpa [unpackShift] using h

private theorem listOk_symNonceAdd {P} {n : Fixed SymBytes 24} (k : Nat)
    (h : ListOk P n.data) : ListOk P (symNonceAdd n k).data := by
  unfold symNonceAdd
  cases ha : asAtom? n.data with
  | none =>
    dsimp only
    cases toLitList? n.data with
    | some _ => exact listOk_map_lit _
    | none =>
      dsimp only
      split
      · unfold packShift; split
        · exact listOk_unpackShift h
        · exact listOk_ofAtom.mpr (by simpa [AtomOk] using listOk_unpackShift h)
      · exact h
  | some a =>
    cases a
    case nonce =>
      exact listOk_ofAtom.mpr (by simp [AtomOk])
    all_goals
      dsimp only
      cases toLitList? n.data with
      | some _ => exact listOk_map_lit _
      | none =>
        dsimp only
        split
        · unfold packShift; split
          · exact listOk_unpackShift h
          · exact listOk_ofAtom.mpr (by simpa [AtomOk] using listOk_unpackShift h)
        · exact h

/-- Origin lemma: if all initial messages satisfy `ListOk P` and every
adversary-derivable key satisfies `P`, then every derivable `SymBytes`
satisfies `ListOk P`. -/
theorem derives_listOk {K : Knowledge} {P : SymKey → SymBytes → SymBytes → Prop}
    (hinit : ∀ m, K.msgs m → ListOk P m)
    (hadv : ∀ k n p, DerivesKey K k → P k n p)
    {bs : SymBytes} (hd : Derives K bs) : ListOk P bs :=
  match hd with
  | .init hm => hinit _ hm
  | .empty => by simp [ListOk]
  | .lit _ => by simp [ListOk, ByteOk]
  | .append ha hb => by
    have iha := listOk_iff.mp (derives_listOk hinit hadv ha)
    have ihb := listOk_iff.mp (derives_listOk hinit hadv hb)
    rw [listOk_iff]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact iha x hx
    · exact ihb x hx
  | .slice ha _ _ => by
    have ih := listOk_iff.mp (derives_listOk hinit hadv ha)
    rw [listOk_iff]
    intro x hx
    exact ih x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  | .pub _ => listOk_ofAtom.mpr (by simp [AtomOk])
  | .signPub _ => listOk_ofAtom.mpr (by simp [AtomOk])
  | .signBoxPub _ => listOk_ofAtom.mpr (by simp [AtomOk])
  | .seal hk _ hp =>
    listOk_ofAtom.mpr (by rw [AtomOk]; exact ⟨hadv _ _ _ hk, derives_listOk hinit hadv hp⟩)
  | .open _ hc => by
    have ha := listOk_ofAtom.mp (derives_listOk hinit hadv hc)
    rw [AtomOk] at ha
    exact ha.2
  | .aeadSeal _ _ hp =>
    listOk_ofAtom.mpr (by rw [AtomOk]; exact derives_listOk hinit hadv hp)
  | .aeadOpen _ hc => by
    have ha := listOk_ofAtom.mp (derives_listOk hinit hadv hc)
    rw [AtomOk] at ha
    exact ha
  | .xchachaSeal _ _ hp =>
    listOk_ofAtom.mpr (by rw [AtomOk]; exact derives_listOk hinit hadv hp)
  | .xchachaOpen _ hc => by
    have ha := listOk_ofAtom.mp (derives_listOk hinit hadv hc)
    rw [AtomOk] at ha
    exact ha
  | .sha256 _ => listOk_ofAtom.mpr (by simp [AtomOk])
  | .sha512 _ => listOk_ofAtom.mpr (by simp [AtomOk])
  | .blake2b _ => listOk_ofAtom.mpr (by simp [AtomOk])
  | .sign _ _ => listOk_ofAtom.mpr (by simp [AtomOk])
  | .mac _ _ => listOk_ofAtom.mpr (by simp [AtomOk])
  | .nonce _ _ => listOk_ofAtom.mpr (by simp [AtomOk])
  | .nonceAdd hn k => listOk_symNonceAdd k (derives_listOk hinit hadv hn)

/-- Any derivable `seal k n p` atom satisfies `P k n p`. -/
theorem derives_seal_origin {K : Knowledge} {P : SymKey → SymBytes → SymBytes → Prop}
    (hinit : ∀ m, K.msgs m → ListOk P m)
    (hadv : ∀ k n p, DerivesKey K k → P k n p)
    {k : SymKey} {n p : SymBytes} (hd : Derives K (ofAtom (.seal k n p))) :
    P k n p := by
  have ha := listOk_ofAtom.mp (derives_listOk hinit hadv hd)
  rw [AtomOk] at ha
  exact ha.1

/-- `cookie` is sealed under `cookieKey` (ignoring expiry). -/
def IsCookieOf (cookieKey : SymKey) (cookie : Cookie SymBytes) : Prop :=
  ∃ p, WireBytes.slice cookie.bytes.data 24 112 =
    ofAtom (.seal cookieKey (WireBytes.slice cookie.bytes.data 0 24) p)

/-- `cookie` is sealed under `cookieKey` and decodes with `identity = peer`. -/
def IsCookieOfFor (cookieKey : SymKey) (peer : PublicKey SymBytes .identity)
    (cookie : Cookie SymBytes) : Prop :=
  ∃ (p : SymBytes) (cc : CookieContents SymBytes),
    WireBytes.slice cookie.bytes.data 24 112 =
      ofAtom (.seal cookieKey (WireBytes.slice cookie.bytes.data 0 24) p)
    ∧ Wire.decode (β := SymBytes) p = some cc
    ∧ cc.identity = peer

theorem IsCookieOfFor.isCookieOf {k : SymKey} {peer : PublicKey SymBytes .identity}
    {c : Cookie SymBytes} (h : IsCookieOfFor k peer c) : IsCookieOf k c := by
  rcases h with ⟨p, _, hp, _, _⟩
  exact ⟨p, hp⟩

/-- Honest-sealing policy for `cookieKeyB` and `mkDh idA idB`. Proved below for
the `Session` cookie, classic handshake, Noise IK, and `Channel.seal` senders. The
whole-node policy fails for the classic protocol if `Rendezvous` seals an
attacker-chosen 227-byte contact request under `mkDh idA idB`, as shown by
`contactRequest_opens_as_handshake`. -/
def HandshakePolicy (idA idB cookieKeyB : SymKey)
    (IssuedCookieB : SymBytes → SymBytes → Prop)
    (SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop)
    (k : SymKey) (n p : SymBytes) : Prop :=
  (k = cookieKeyB → IssuedCookieB n p)
  ∧ (k = SymKey.mkDh idA idB →
      p.length = 232 →
      ∀ c : Cookie SymBytes, IsCookieOf cookieKeyB c →
        WireBytes.slice p 56 120 = ofAtom (.sha512 c.bytes.data) →
        ∃ bn sp rc,
          p = Wire.encode (β := SymBytes)
                (⟨bn, sp, sha512 c.bytes.data, rc⟩ : HandshakeContents SymBytes)
          ∧ (SentA c bn sp rc ∨ SentB c bn sp rc))

/-- Any adversary-derivable cookie accepted by `CookieJar.open` was sealed
under `jar.key` (satisfying `IssuedCookieB`) and is within `cookieLifetime`. -/
theorem cookie_authenticity {K : Knowledge} {jarB : CookieJar SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {P : SymKey → SymBytes → SymBytes → Prop}
    (hinit : ∀ m, K.msgs m → ListOk P m)
    (hadv : ∀ k n p, DerivesKey K k → P k n p)
    (hP : ∀ n p, P jarB.key.secret n p → IssuedCookieB n p)
    {now : Time} {cookie : Cookie SymBytes}
    {peer : PublicKey SymBytes .identity} {nodeId : PublicKey SymBytes .node}
    (hder : Derives K cookie.bytes.data)
    (hopen : jarB.open now cookie = some (peer, nodeId)) :
    ∃ (p : SymBytes) (cc : CookieContents SymBytes),
      WireBytes.slice cookie.bytes.data 24 112 =
        ofAtom (.seal jarB.key.secret (WireBytes.slice cookie.bytes.data 0 24) p)
      ∧ IssuedCookieB (WireBytes.slice cookie.bytes.data 0 24) p
      ∧ Wire.decode (β := SymBytes) p = some cc
      ∧ cc.identity = peer
      ∧ cc.nodeId = nodeId
      ∧ cc.time.toNat ≤ now.toSeconds
      ∧ now.toSeconds ≤ cc.time.toNat + cookieLifetime.toSeconds := by
  simp only [CookieJar.open, sym_cookie_split, SharedKey.openWire, SharedKey.openRaw,
    bind, Option.bind, guard] at hopen
  have hnsz : WireBytes.size (WireBytes.slice cookie.bytes.data 0 24) = 24 := by
    rw [LawfulWireBytes.size_slice, cookie.bytes.size_eq]; decide
  cases hc : Primitives.open jarB.key.secret
      ⟨WireBytes.slice cookie.bytes.data 0 24, hnsz⟩
      (WireBytes.slice cookie.bytes.data 24 112) with
  | none => simp [hc] at hopen
  | some p =>
    simp only [hc] at hopen
    cases hd : Wire.decode (β := SymBytes) (α := CookieContents SymBytes) p with
    | none => simp [hd] at hopen
    | some cc =>
      simp only [hd] at hopen
      by_cases hfresh : cc.time.toNat ≤ now.toSeconds ∧
          now.toSeconds ≤ cc.time.toNat + cookieLifetime.toSeconds
      · simp only [hfresh.1, hfresh.2, decide_true, Bool.and_self, ↓reduceIte, pure] at hopen
        cases hopen
        have hseal := sym_open_eq_some hc
        dsimp only at hseal
        have hderSlice : Derives K (ofAtom (.seal jarB.key.secret
            (WireBytes.slice cookie.bytes.data 0 24) p)) := by
          rw [← hseal]; exact .slice hder 24 112
        exact ⟨p, cc, hseal, hP _ _ (derives_seal_origin hinit hadv hderSlice),
          hd, rfl, rfl, hfresh.1, hfresh.2⟩
      · have hfb : (decide (cc.time.toNat ≤ now.toSeconds) &&
            decide (now.toSeconds ≤ cc.time.toNat + cookieLifetime.toSeconds)) = false := by
          cases h1 : decide (cc.time.toNat ≤ now.toSeconds) <;>
            cases h2 : decide (now.toSeconds ≤ cc.time.toNat + cookieLifetime.toSeconds)
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hfresh
        simp [hfb, failure] at hopen

/-- Single-call stage 1 handshake authenticity without ruling out reflection by
B: any accepted adversary-derivable handshake claiming `pub idA` has `idA ≠ idB`,
a cookie minted by B for `pub idA`, and a body sent by A or B. Assumes `HandshakePolicy` on `K.msgs`; multi-step runs, dynamic key
compromise, secrecy, freshness, and replay belong to stage 4 in `doc/design.md`. -/
theorem handshake_authenticity_or_reflection {K : Knowledge}
    {idA idB : SymKey} {jarB : CookieJar SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    (hnoA : ¬ DerivesKey K idA)
    (hnoB : ¬ DerivesKey K idB)
    (hnoDhInit : ¬ K.keys (SymKey.mkDh idA idB))
    (hnoCk : ¬ DerivesKey K jarB.key.secret)
    (hinit : ∀ m, K.msgs m →
      ListOk (HandshakePolicy idA idB jarB.key.secret IssuedCookieB SentA SentB) m)
    {now : Time} {hs : Handshake SymBytes} {opened : Opened SymBytes}
    (hderCk : Derives K hs.cookie.bytes.data)
    (hderCt : Derives K hs.payload.cipher)
    (hopen : openHandshakeWith jarB ⟨idB⟩ now hs = some opened)
    (hpeer : opened.identity = SecretKey.publicKey ⟨idA⟩) :
    idA ≠ idB
    ∧ IsCookieOfFor jarB.key.secret (SecretKey.publicKey ⟨idA⟩) hs.cookie
    ∧ (∃ p, IssuedCookieB (WireBytes.slice hs.cookie.bytes.data 0 24) p)
    ∧ (SentA hs.cookie opened.baseNonce opened.sessionKey opened.cookie
        ∨ SentB hs.cookie opened.baseNonce opened.sessionKey opened.cookie) := by
  have hnoDh : ¬ DerivesKey K (SymKey.mkDh idA idB) :=
    not_derivesKey_mkDh hnoDhInit hnoA hnoB
  have hadv : ∀ k n p, DerivesKey K k →
      HandshakePolicy idA idB jarB.key.secret IssuedCookieB SentA SentB k n p := by
    intro k _ _ hk
    exact ⟨fun he => absurd (he ▸ hk) hnoCk, fun he => absurd (he ▸ hk) hnoDh⟩
  rw [openHandshakeWith_eq] at hopen
  by_cases hsz : WireBytes.size hs.payload.cipher = handshakeCipherSize
  · simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hopen
    cases hck : jarB.open now hs.cookie with
    | none => simp [hck] at hopen
    | some pd =>
      rcases pd with ⟨peer, nodeId⟩
      simp only [hck] at hopen
      by_cases hnePk : peer = SecretKey.publicKey (β := SymBytes) (role := .identity) ⟨idB⟩
      · simp [hnePk] at hopen
      · simp only [beq_iff_eq, hnePk, ↓reduceIte] at hopen
        cases hsh : (SecretKey.mk (role := .identity) idB).shared peer with
        | none => simp [hsh] at hopen
        | some sh =>
          simp only [hsh, Option.bind] at hopen
          cases hin : hs.payload.open sh hs.nonce with
          | none => simp [hin] at hopen
          | some inner =>
            simp only [hin, finishOpenHandshake] at hopen
            by_cases hhash : inner.cookieHash = sha512 hs.cookie.bytes.data
            · simp only [hhash, beq_self_eq_true, ↓reduceIte] at hopen
              cases hopen
              dsimp only at hpeer ⊢
              subst hpeer
              have hne : idA ≠ idB := fun h => hnePk (by subst h; rfl)
              obtain ⟨cp, cc, hcseal, hcissued, hcdec, hcid, _, _, _⟩ :=
                cookie_authenticity hinit hadv (fun _ _ h => h.1 rfl) hderCk hck
              have hshEq : sh.secret = SymKey.mkDh idA idB := by
                rw [sym_shared_pub] at hsh
                cases hsh
                exact SymKey.mkDh_comm idB idA
              simp only [Sealed.open, SharedKey.openWire, SharedKey.openRaw,
                bind, Option.bind] at hin
              cases hco : Primitives.open sh.secret hs.nonce.bytes hs.payload.cipher with
              | none => simp [hco] at hin
              | some p =>
                simp only [hco] at hin
                have hpseal := sym_open_eq_some hco
                rw [hshEq] at hpseal
                have hderP : Derives K
                    (ofAtom (.seal (SymKey.mkDh idA idB) hs.nonce.bytes.data p)) :=
                  hpseal ▸ hderCt
                have hpol := (derives_seal_origin hinit hadv hderP).2 rfl
                obtain ⟨hplen, _, _, hpslice, _⟩ := sym_handshakeContents_decode_eq_some hin
                have hsliceEq :
                    WireBytes.slice p 56 120 = ofAtom (.sha512 hs.cookie.bytes.data) := by
                  rw [← hpslice, hhash]; rfl
                obtain ⟨bn, sp, rc, hpenc, hsent⟩ := hpol hplen hs.cookie ⟨cp, hcseal⟩ hsliceEq
                rw [hpenc, sym_handshakeContents_roundtrip] at hin
                cases hin
                exact ⟨hne, ⟨cp, cc, hcseal, hcdec, hcid⟩, ⟨cp, hcissued⟩, hsent⟩
            · simp [hhash] at hopen
  · simp [hsz] at hopen

/-- Single-call stage 1 handshake authenticity: when B never seals a handshake
with an outer cookie from `jarB` for `pub idA`, the accepted handshake was sent
by A. Multi-step runs, dynamic key compromise, secrecy, freshness, and replay
belong to stage 4 in `doc/design.md`. -/
theorem handshake_authenticity {K : Knowledge}
    {idA idB : SymKey} {jarB : CookieJar SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    (hnoA : ¬ DerivesKey K idA)
    (hnoB : ¬ DerivesKey K idB)
    (hnoDhInit : ¬ K.keys (SymKey.mkDh idA idB))
    (hnoCk : ¬ DerivesKey K jarB.key.secret)
    (hinit : ∀ m, K.msgs m →
      ListOk (HandshakePolicy idA idB jarB.key.secret IssuedCookieB SentA SentB) m)
    (hB_no_self : ∀ c bn sp rc, SentB c bn sp rc →
      ¬ IsCookieOfFor jarB.key.secret (SecretKey.publicKey ⟨idA⟩) c)
    {now : Time} {hs : Handshake SymBytes} {opened : Opened SymBytes}
    (hderCk : Derives K hs.cookie.bytes.data)
    (hderCt : Derives K hs.payload.cipher)
    (hopen : openHandshakeWith jarB ⟨idB⟩ now hs = some opened)
    (hpeer : opened.identity = SecretKey.publicKey ⟨idA⟩) :
    idA ≠ idB
    ∧ IsCookieOfFor jarB.key.secret (SecretKey.publicKey ⟨idA⟩) hs.cookie
    ∧ (∃ p, IssuedCookieB (WireBytes.slice hs.cookie.bytes.data 0 24) p)
    ∧ SentA hs.cookie opened.baseNonce opened.sessionKey opened.cookie := by
  obtain ⟨hne, hckFor, hiss, hA | hB⟩ :=
    handshake_authenticity_or_reflection hnoA hnoB hnoDhInit hnoCk hinit hderCk hderCt hopen hpeer
  · exact ⟨hne, hckFor, hiss, hA⟩
  · exact absurd hckFor (hB_no_self _ _ _ _ hB)

private theorem option_map_wrap_ne {α γ : Type} {o : Option α} {f : α → γ × Nat}
    {target : γ} {len : Nat}
    (heq : (match o.map f with
      | some (a, pos) => if pos = len then some a else none
      | none => none) = some target)
    (hne : ∀ x, (f x).1 ≠ target) : False := by
  cases o with
  | none => simp at heq
  | some x =>
    simp only [Option.map] at heq
    cases hfx : f x with
    | mk a pos =>
      simp only [hfx] at heq
      split at heq
      · cases heq; exact hne x (by rw [hfx])
      · simp at heq

/-- Single-call stage 1 wire-level handshake authenticity starting from a raw
`SessionPacket` byte string decoded by `Wire.decode`. Multi-step runs, dynamic
key compromise, secrecy, freshness, and replay belong to stage 4 in
`doc/design.md`. -/
theorem handshake_authenticity_from_wire {K : Knowledge}
    {idA idB : SymKey} {jarB : CookieJar SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    (hnoA : ¬ DerivesKey K idA)
    (hnoB : ¬ DerivesKey K idB)
    (hnoDhInit : ¬ K.keys (SymKey.mkDh idA idB))
    (hnoCk : ¬ DerivesKey K jarB.key.secret)
    (hinit : ∀ m, K.msgs m →
      ListOk (HandshakePolicy idA idB jarB.key.secret IssuedCookieB SentA SentB) m)
    (hB_no_self : ∀ c bn sp rc, SentB c bn sp rc →
      ¬ IsCookieOfFor jarB.key.secret (SecretKey.publicKey ⟨idA⟩) c)
    {now : Time} {wire : SymBytes} {hs : Handshake SymBytes} {opened : Opened SymBytes}
    (hder : Derives K wire)
    (hdec : Wire.decode (β := SymBytes) wire = some (SessionPacket.handshake hs))
    (hopen : openHandshakeWith jarB ⟨idB⟩ now hs = some opened)
    (hpeer : opened.identity = SecretKey.publicKey ⟨idA⟩) :
    SentA hs.cookie opened.baseNonce opened.sessionKey opened.cookie := by
  simp only [Wire.decode, Codec.decode, Wire.codec, Codec.tagged] at hdec
  cases h0 : (Codec.u8 (β := SymBytes)).get wire 0 (WireBytes.size wire) with
  | none => simp [h0] at hdec
  | some r0 =>
    rcases r0 with ⟨tag, p0⟩
    have hp0 : p0 = 1 := by
      simp only [Codec.u8] at h0
      split at h0
      · cases hb : WireBytes.byteAt? wire 0 with
        | none => simp [hb] at h0
        | some _ => simp [hb] at h0; exact h0.2.symm
      · simp at h0
    subst hp0
    simp only [h0] at hdec
    by_cases ht18 : tag = 0x18
    · subst ht18
      simp only [Codec.case] at hdec
      exact False.elim (option_map_wrap_ne hdec (by intro _ h; cases h))
    by_cases ht19 : tag = 0x19
    · subst ht19
      simp only [Codec.case] at hdec
      exact False.elim (option_map_wrap_ne hdec (by intro _ h; cases h))
    by_cases ht1b : tag = 0x1b
    · subst ht1b
      simp only [Codec.case] at hdec
      exact False.elim (option_map_wrap_ne hdec (by intro _ h; cases h))
    by_cases ht1c : tag = 0x1c
    · subst ht1c
      dsimp only [noisePacketCodec] at hdec
      cases hi : (decide (1 ≤ WireBytes.size wire) &&
          (WireBytes.size wire - 1 == noiseInitBodySize)) with
      | true =>
        simp only [hi, ↓reduceIte] at hdec
        exact False.elim (option_map_wrap_ne hdec (by intro _ h; cases h))
      | false =>
        simp only [hi, Bool.false_eq_true, ↓reduceIte] at hdec
        cases hr : (decide (1 ≤ WireBytes.size wire) &&
            (WireBytes.size wire - 1 == noiseResponseBodySize)) with
        | true =>
          simp only [hr, ↓reduceIte] at hdec
          exact False.elim (option_map_wrap_ne hdec (by intro _ h; cases h))
        | false =>
          simp [hr] at hdec
    by_cases ht1a : tag = 0x1a
    · subst ht1a
      simp only [Codec.case, Codec.toEnd, Codec.pair, Codec.map, Sealed.fixedCodec,
        Codec.filterMap] at hdec
      cases h1 : (Codec.fixed (β := SymBytes) cookieSize).get wire 1 (WireBytes.size wire) with
      | none => simp [h1] at hdec
      | some r1 =>
        rcases r1 with ⟨ck, p1⟩
        obtain ⟨_, rfl, hck⟩ := sym_fixed_get_eq_some h1
        simp only [h1, Option.map] at hdec
        cases h2 : (Codec.fixed (β := SymBytes) 24).get wire 113 (WireBytes.size wire) with
        | none => simp [cookieSize, h2] at hdec
        | some r2 =>
          rcases r2 with ⟨nn, p2⟩
          obtain ⟨_, rfl, _⟩ := sym_fixed_get_eq_some h2
          simp only [show (1 : Nat) + cookieSize = 113 by rfl, h2] at hdec
          cases h3 : (Codec.fixed (β := SymBytes) handshakeCipherSize).get
              wire 137 (WireBytes.size wire) with
          | none => simp [h3] at hdec
          | some r3 =>
            rcases r3 with ⟨ct, p3⟩
            obtain ⟨_, rfl, hct⟩ := sym_fixed_get_eq_some h3
            simp only [show (113 : Nat) + 24 = 137 by rfl, h3] at hdec
            by_cases hend : 137 + handshakeCipherSize = WireBytes.size wire
            · simp only [hend, ↓reduceIte] at hdec
              cases hdec
              have hderCk : Derives K ck.data := by rw [hck]; exact .slice hder 1 (1 + cookieSize)
              have hderCt : Derives K ct.data := by
                rw [hct]; exact .slice hder 137 (137 + handshakeCipherSize)
              exact (handshake_authenticity (hs := ⟨⟨ck⟩, ⟨nn⟩, ⟨ct.data⟩⟩)
                hnoA hnoB hnoDhInit hnoCk hinit hB_no_self hderCk hderCt hopen hpeer).2.2.2
            · simp [hend] at hdec
    · simp [Codec.fail] at hdec

/-- `makeHandshakeWith` rejects every cookie sealed under `jar.key`, discharging
`hB_no_self` even when both node secret keys are compromised. -/
theorem makeHandshakeWith_not_own_cookie
    {jar : CookieJar SymKey} {now : Time} {idB : SecretKey SymKey .identity}
    {cookie : Cookie SymBytes} {baseNonce : Nonce SymBytes}
    {sessPk : PublicKey SymBytes .session} {peer : PublicKey SymBytes .identity}
    {peerDht : PublicKey SymBytes .node} {e : Entropy SymBytes SymKey}
    {hs : Handshake SymBytes}
    (h : (makeHandshakeWith jar now idB cookie baseNonce sessPk peer peerDht e).1 = some hs) :
    ¬ IsCookieOf jar.key.secret cookie := by
  rintro ⟨p, hp⟩
  have hown : jar.isOurs cookie = true := by
    simp [CookieJar.isOurs, sym_cookie_split, SharedKey.openRaw, Primitives.open, hp]
  rw [makeHandshakeWith_eq] at h
  simp [hown] at h

/-- `makeHandshakeWith` rejects handshakes addressed to the local identity key. -/
theorem makeHandshakeWith_rejects_self {β σ : Type} [WireBytes β] [Primitives β σ]
    (jar : CookieJar σ) (now : Time) (idB : SecretKey σ .identity)
    (cookie : Cookie β) (baseNonce : Nonce β) (sessPk : PublicKey β .session)
    (peerDht : PublicKey β .node) (e : Entropy β σ) :
    (makeHandshakeWith jar now idB cookie baseNonce sessPk idB.publicKey peerDht e).1 = none := by
  rw [makeHandshakeWith_eq]
  simp

/-- `CookieJar.answerWith` rejects any cookie request claiming `selfIdentity`. -/
theorem answerWith_rejects_self {β σ : Type} [WireBytes β] [Primitives β σ]
    (jar : CookieJar σ) (now : Time) (dhtSecret : SecretKey σ .node)
    (selfIdentity : PublicKey β .identity) (request : CookieRequest β)
    (e : Entropy β σ) {shared : SharedKey σ} {query : CookieRequestContents β}
    (hsh : dhtSecret.shared request.sender = some shared)
    (hopen : request.payload.open shared request.nonce = some query)
    (hself : query.identity = selfIdentity) :
    (jar.answerWith now dhtSecret selfIdentity request e).1 = none := by
  rw [answerWith_eq]
  split
  · rfl
  · simp [openPeerWith, hsh, hopen, hself]

/-- Swapping the plaintext `sender` of B's own `CookieRequest` to `pub dhtA` is
rejected by `CookieJar.answerWith`. -/
theorem answerWith_rejects_reflected_request
    (jarB : CookieJar SymKey) (now : Time) (idB dhtA dhtB : SymKey)
    (echoB : UInt64) (eReq eAns : Entropy SymBytes SymKey) :
    let pubIdB : PublicKey SymBytes .identity := SecretKey.publicKey ⟨idB⟩
    let pubDhtA : PublicKey SymBytes .node := SecretKey.publicKey ⟨dhtA⟩
    let (nReq, sealed, _) :=
      (SharedKey.mk (SymKey.mkDh dhtB dhtA)).sealFresh (CookieRequestContents.mk pubIdB echoB) eReq
    let reflected : CookieRequest SymBytes := ⟨pubDhtA, nReq, sealed⟩
    (jarB.answerWith now ⟨dhtB⟩ pubIdB reflected eAns).1 = none := by
  intro pubIdB pubDhtA
  apply answerWith_rejects_self (shared := ⟨SymKey.mkDh dhtB dhtA⟩)
    (query := ⟨pubIdB, echoB⟩)
  · exact sym_shared_pub dhtB dhtA
  · exact (sym_sealed_open_seal (SymKey.mkDh dhtB dhtA) eReq.nonce.1
      (Wire.encode (CookieRequestContents.mk pubIdB echoB))).trans (sym_cookieQuery_roundtrip _)
  · rfl

/-! ### Honest-send preservation of `HandshakePolicy` for `Session` -/

mutual
  private theorem atomOk_mono {P Q : SymKey → SymBytes → SymBytes → Prop}
      (hPQ : ∀ k n p, P k n p → Q k n p) (a : Atom) (h : AtomOk P a) : AtomOk Q a := by
    cases a with
    | «seal» k n p =>
      rw [AtomOk] at h ⊢
      exact ⟨hPQ k n p h.1, listOk_mono hPQ p h.2⟩
    | aead _ _ p =>
      rw [AtomOk] at h ⊢
      exact listOk_mono hPQ p h
    | xchacha _ _ p =>
      rw [AtomOk] at h ⊢
      exact listOk_mono hPQ p h
    | nonceShift b _ =>
      rw [AtomOk] at h ⊢
      exact listOk_mono hPQ b h
    | _ => simp [AtomOk]
  termination_by sizeOf a

  private theorem byteOk_mono {P Q : SymKey → SymBytes → SymBytes → Prop}
      (hPQ : ∀ k n p, P k n p → Q k n p) (b : SymByte) (h : ByteOk P b) : ByteOk Q b := by
    cases b with
    | lit _ => simp [ByteOk]
    | atom a _ =>
      rw [ByteOk] at h ⊢
      exact atomOk_mono hPQ a h
  termination_by sizeOf b

  /-- `ListOk` is monotone in the sealing predicate. -/
  theorem listOk_mono {P Q : SymKey → SymBytes → SymBytes → Prop}
      (hPQ : ∀ k n p, P k n p → Q k n p) (xs : List SymByte) (h : ListOk P xs) : ListOk Q xs := by
    cases xs with
    | nil => simp [ListOk]
    | cons x rest =>
      rw [ListOk] at h ⊢
      exact ⟨byteOk_mono hPQ x h.1, listOk_mono hPQ rest h.2⟩
  termination_by sizeOf xs
end

/-- Extending the recorded cookie or handshake sets weakens `HandshakePolicy`. -/
theorem handshakePolicy_mono {idA idB cookieKeyB : SymKey}
    {I1 I2 : SymBytes → SymBytes → Prop}
    {A1 A2 B1 B2 : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    (hI : ∀ n p, I1 n p → I2 n p)
    (hA : ∀ c bn sp rc, A1 c bn sp rc → A2 c bn sp rc)
    (hB : ∀ c bn sp rc, B1 c bn sp rc → B2 c bn sp rc)
    (k : SymKey) (n p : SymBytes)
    (h : HandshakePolicy idA idB cookieKeyB I1 A1 B1 k n p) :
    HandshakePolicy idA idB cookieKeyB I2 A2 B2 k n p := by
  refine ⟨fun hk => hI n p (h.1 hk), fun hk hlen c hc hsl => ?_⟩
  obtain ⟨bn, sp, rc, hp, hs⟩ := h.2 hk hlen c hc hsl
  exact ⟨bn, sp, rc, hp, hs.elim (fun ha => .inl (hA _ _ _ _ ha)) (fun hb => .inr (hB _ _ _ _ hb))⟩

private theorem listOk_append {P} {a b : SymBytes}
    (ha : ListOk P a) (hb : ListOk P b) : ListOk P (a ++ b) := by
  rw [listOk_iff] at ha hb ⊢
  intro x hx
  exact (List.mem_append.mp hx).elim (ha x) (hb x)

private theorem listOk_slice {P} {a : SymBytes} (ha : ListOk P a) (lo hi : Nat) :
    ListOk P (WireBytes.slice a lo hi) := by
  rw [listOk_iff] at ha ⊢
  intro x hx
  exact ha x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

private theorem listOk_fresh_nonce {P} (e : Entropy SymBytes SymKey) :
    ListOk P e.nonce.1.bytes.data := by
  change ListOk P (ofAtom (.nonce e.seed e.index zeroOff))
  exact listOk_ofAtom.mpr (by simp [AtomOk])

private theorem sym_cookieQuery_decode_id {p : SymBytes} {q : CookieRequestContents SymBytes}
    (h : Wire.decode (β := SymBytes) p = some q) :
    q.identity.bytes.data = WireBytes.slice p 0 32 := by
  simp only [Wire.decode, Codec.decode, Wire.codec, Codec.map, Codec.pair] at h
  cases h0 : (Codec.fixed (β := SymBytes) 32).get p 0 (WireBytes.size p) with
  | none => simp [h0] at h
  | some r0 =>
    rcases r0 with ⟨b0, p0⟩
    obtain ⟨_, rfl, hb0⟩ := sym_fixed_get_eq_some h0
    simp only [h0, Option.map] at h
    cases h1 : (Codec.fixed (β := SymBytes) 32).get p (0 + 32) (WireBytes.size p) with
    | none => simp [h1] at h
    | some r1 =>
      rcases r1 with ⟨_, p1⟩
      simp only [h1] at h
      cases h2 : (Codec.u64 (β := SymBytes)).get p p1 (WireBytes.size p) with
      | none => simp [h2] at h
      | some r2 =>
        rcases r2 with ⟨_, p2⟩
        simp only [h2] at h
        split at h
        · cases h; exact hb0
        · cases h

/-- `CookieJar.makeWith` preserves `HandshakePolicy` when the caller records the
minted cookie in `IssuedCookieB` whenever `jar.key.secret = cookieKeyB`. The
72-byte cookie plaintext cannot match the 232-byte handshake clause. -/
theorem makeWith_preserves_policy
    {idA idB cookieKeyB : SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    {jar : CookieJar SymKey} {now : Time}
    {idPk : PublicKey SymBytes .identity} {dhtPk : PublicKey SymBytes .node}
    {e : Entropy SymBytes SymKey} {cookie : Cookie SymBytes}
    (hmk : (jar.makeWith now idPk dhtPk e).1 = some cookie)
    (hid : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      idPk.bytes.data)
    (hdht : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      dhtPk.bytes.data)
    (hissue : jar.key.secret = cookieKeyB →
      IssuedCookieB e.nonce.1.bytes.data
        (Wire.encode (β := SymBytes)
          (⟨now.toSeconds.toUInt64, idPk, dhtPk⟩ : CookieContents SymBytes))) :
    ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB) cookie.bytes.data := by
  obtain ⟨c', hc', hdata⟩ := sym_cookie_makeWith jar now idPk dhtPk e
  rw [hc'] at hmk; cases hmk
  let cc : CookieContents SymBytes := ⟨now.toSeconds.toUInt64, idPk, dhtPk⟩
  have hccOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      (Wire.encode (β := SymBytes) cc) := by
    rw [sym_cookieContents_encode]
    exact listOk_append (listOk_append (listOk_map_lit _) hid) hdht
  have hpol : HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB
      jar.key.secret e.nonce.1.bytes.data (Wire.encode (β := SymBytes) cc) := by
    refine ⟨hissue, fun _ hlen => ?_⟩
    rw [sym_cookieContents_encode_len] at hlen
    omega
  rw [hdata]
  exact listOk_append (listOk_fresh_nonce e)
    (listOk_ofAtom.mpr (by rw [AtomOk]; exact ⟨hpol, hccOk⟩))

/-- `CookieJar.answerWith` preserves `HandshakePolicy` when the caller records the minted cookie in `IssuedCookieB` and no
DH key derived from `dhtSecret` equals `cookieKeyB`. The 120-byte
`CookieResponseContents` plaintext cannot match the 232-byte handshake clause. -/
theorem answerWith_preserves_policy
    {idA idB cookieKeyB : SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    {jar : CookieJar SymKey} {now : Time} {dhtSecret : SecretKey SymKey .node}
    {selfIdentity : PublicKey SymBytes .identity} {request : CookieRequest SymBytes}
    {e e' : Entropy SymBytes SymKey} {resp : CookieResponse SymBytes}
    (hans : jar.answerWith now dhtSecret selfIdentity request e = (some resp, e'))
    (hreqSender : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      request.sender.bytes.data)
    (hreqCt : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      request.payload.cipher)
    (hdhtNeCk : ∀ peerSk, SymKey.mkDh dhtSecret.secret peerSk ≠ cookieKeyB)
    (hissue : ∀ query : CookieRequestContents SymBytes,
      openPeerWith dhtSecret request.sender request.nonce request.payload = some query →
      jar.key.secret = cookieKeyB →
      IssuedCookieB e.nonce.1.bytes.data
        (Wire.encode (β := SymBytes)
          (⟨now.toSeconds.toUInt64, query.identity, request.sender⟩ : CookieContents SymBytes))) :
    let P := HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB
    ListOk P resp.nonce.bytes.data
    ∧ ListOk P resp.payload.cipher
    ∧ ListOk P (Wire.encode (β := SymBytes) (SessionPacket.cookieResponse resp)) := by
  intro P
  rw [answerWith_eq] at hans
  split at hans
  · cases hans
  cases hq : openPeerWith dhtSecret request.sender request.nonce request.payload with
  | none => simp [hq] at hans
  | some query =>
    simp only [hq] at hans
    split at hans
    · cases hans
    cases hmk : jar.makeWith now query.identity request.sender e with
    | mk c? e1 =>
      cases c? with
      | none => simp [hmk] at hans
      | some cookie =>
        simp only [hmk] at hans
        cases hseal : sealPeerWith dhtSecret request.sender
            (CookieResponseContents.mk cookie query.echo) e1 with
        | mk s? e2 =>
          cases s? with
          | none => simp [hseal] at hans
          | some ns =>
            rcases ns with ⟨nonce, sealed⟩
            simp only [hseal] at hans
            cases hans
            have hqIdOk : ListOk P query.identity.bytes.data := by
              simp only [openPeerWith, Sealed.open, SharedKey.openWire, SharedKey.openRaw,
                bind, Option.bind] at hq
              cases hsh : dhtSecret.shared request.sender with
              | none => simp [hsh] at hq
              | some sh =>
                simp only [hsh] at hq
                cases hop : Primitives.open sh.secret request.nonce.bytes
                    request.payload.cipher with
                | none => simp [hop] at hq
                | some qp =>
                  simp only [hop] at hq
                  have hctEq := sym_open_eq_some hop
                  rw [hctEq] at hreqCt
                  have hqpOk := (by
                    have ha := listOk_ofAtom.mp hreqCt
                    rw [AtomOk] at ha; exact ha.2 : ListOk P qp)
                  rw [sym_cookieQuery_decode_id hq]
                  exact listOk_slice hqpOk 0 32
            have hckOk : ListOk P cookie.bytes.data :=
              makeWith_preserves_policy (by rw [hmk]) hqIdOk hreqSender
                (hissue query hq)
            unfold sealPeerWith at hseal
            cases hsh : dhtSecret.shared request.sender with
            | none => simp only [hsh] at hseal; cases hseal
            | some sh =>
              simp only [hsh, SharedKey.sealFresh, SharedKey.sealFreshRaw] at hseal
              cases hseal
              obtain ⟨peerSk, _, hshEq⟩ :
                  ∃ peerSk, request.sender.bytes.data = ofAtom (.pub peerSk)
                    ∧ sh.secret = SymKey.mkDh dhtSecret.secret peerSk := by
                simp only [SecretKey.shared] at hsh
                cases hp : Primitives.shared dhtSecret.secret request.sender.bytes with
                | none => simp [hp] at hsh
                | some raw =>
                  simp only [hp] at hsh
                  cases hsh
                  exact sym_shared_eq_some hp
              let ans : CookieResponseContents SymBytes := ⟨cookie, query.echo⟩
              have hansLen : (Wire.encode (β := SymBytes) ans).length = 120 := by
                have hc1 : cookie.bytes.data.length = 112 := cookie.bytes.size_eq
                rw [sym_cookieAnswer_encode]; simp [ans, hc1, u64Lits, u32Lits]
              have hansOk : ListOk P (Wire.encode (β := SymBytes) ans) := by
                rw [sym_cookieAnswer_encode]
                exact listOk_append hckOk (listOk_map_lit _)
              have hpol : P sh.secret e1.nonce.1.bytes.data (Wire.encode (β := SymBytes) ans) := by
                refine ⟨fun hk => absurd (hshEq ▸ hk) (hdhtNeCk peerSk), fun _ hlen => ?_⟩
                rw [hansLen] at hlen; omega
              let ct := Primitives.seal sh.secret e1.nonce.1.bytes (Wire.encode (β := SymBytes) ans)
              have hctOk : ListOk P ct :=
                listOk_ofAtom.mpr (by rw [AtomOk]; exact ⟨hpol, hansOk⟩)
              have hctSz : WireBytes.size ct = cookieResponseCipherSize := by
                change (ofAtom (.seal _ _ (Wire.encode (β := SymBytes) ans))).length = 136
                simp [Atom.wireLen, macSize, hansLen]
              have hwire : Wire.encode (β := SymBytes)
                  (SessionPacket.cookieResponse ⟨e1.nonce.1, ⟨ct⟩⟩) =
                  [.lit 0x19] ++ (e1.nonce.1.bytes.data ++ ct) := by
                simp [Wire.encode, Codec.encode, Wire.codec, Codec.tagged, Codec.u8, Codec.case,
                  Codec.toEnd, Codec.pair, Codec.map, Codec.fixed, Sealed.fixedCodec,
                  Codec.filterMap, SessionPacket.kind, Wire.PacketType.cookieResponse,
                  Fixed.of?, hctSz, WireBytes.empty, WireBytes.push, WireBytes.append,
                  List.append_assoc]
              refine ⟨listOk_fresh_nonce e1, hctOk, ?_⟩
              change ListOk P (Wire.encode (β := SymBytes)
                (SessionPacket.cookieResponse ⟨e1.nonce.1, ⟨ct⟩⟩))
              rw [hwire]
              exact listOk_append (by simp [ListOk, ByteOk])
                (listOk_append (listOk_fresh_nonce e1) hctOk)

/-- `makeHandshakeWith` preserves `HandshakePolicy` when the caller records the
minted reply cookie (if `jar.key.secret = cookieKeyB`) and records the sent
handshake in `SentA` or `SentB` whenever the derived DH key is `mkDh idA idB`. -/
theorem makeHandshakeWith_preserves_policy
    {idA idB cookieKeyB : SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    {jar : CookieJar SymKey} {now : Time} {sender : SecretKey SymKey .identity}
    {cookie : Cookie SymBytes} {baseNonce : Nonce SymBytes}
    {sessPk : PublicKey SymBytes .session} {peer : PublicKey SymBytes .identity}
    {peerDht : PublicKey SymBytes .node} {e : Entropy SymBytes SymKey}
    {hs : Handshake SymBytes}
    (hmk : (makeHandshakeWith jar now sender cookie baseNonce sessPk peer peerDht e).1 = some hs)
    (hckOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      cookie.bytes.data)
    (hbnOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      baseNonce.bytes.data)
    (hspOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      sessPk.bytes.data)
    (hpeerOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      peer.bytes.data)
    (hpeerDhtOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      peerDht.bytes.data)
    (hdhNeCk : ∀ peerSk, SymKey.mkDh sender.secret peerSk ≠ cookieKeyB)
    (hissue : jar.key.secret = cookieKeyB →
      IssuedCookieB e.nonce.1.bytes.data
        (Wire.encode (β := SymBytes)
          (⟨now.toSeconds.toUInt64, peer, peerDht⟩ : CookieContents SymBytes)))
    (hsent : ∀ reply : Cookie SymBytes,
      (jar.makeWith now peer peerDht e).1 = some reply →
      (∃ peerSk, peer.bytes.data = ofAtom (.pub peerSk)
        ∧ SymKey.mkDh sender.secret peerSk = SymKey.mkDh idA idB) →
      SentA cookie baseNonce sessPk reply ∨ SentB cookie baseNonce sessPk reply) :
    let P := HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB
    ListOk P hs.cookie.bytes.data
    ∧ ListOk P hs.nonce.bytes.data
    ∧ ListOk P hs.payload.cipher
    ∧ ListOk P (Wire.encode (β := SymBytes) (SessionPacket.handshake hs)) := by
  intro P
  rw [makeHandshakeWith_eq] at hmk
  split at hmk
  · cases hmk
  cases hrep : jar.makeWith now peer peerDht e with
  | mk r? e1 =>
    cases r? with
    | none => simp [hrep] at hmk
    | some reply =>
      simp only [hrep] at hmk
      let body : HandshakeContents SymBytes :=
        ⟨baseNonce, sessPk, sha512 cookie.bytes.data, reply⟩
      cases hseal : sealPeerWith sender peer body e1 with
      | mk s? e2 =>
        cases s? with
        | none => simp [body, hseal] at hmk
        | some ns =>
          rcases ns with ⟨nonce, sealed⟩
          simp only [body] at hseal
          simp only [hseal] at hmk
          cases hmk
          have hrepOk : ListOk P reply.bytes.data :=
            makeWith_preserves_policy (by rw [hrep]) hpeerOk hpeerDhtOk hissue
          unfold sealPeerWith at hseal
          cases hsh : sender.shared peer with
          | none => simp only [hsh] at hseal; cases hseal
          | some sh =>
            simp only [hsh, SharedKey.sealFresh, SharedKey.sealFreshRaw] at hseal
            cases hseal
            obtain ⟨peerSk, hpeerPub, hshEq⟩ :
                ∃ peerSk, peer.bytes.data = ofAtom (.pub peerSk)
                  ∧ sh.secret = SymKey.mkDh sender.secret peerSk := by
              simp only [SecretKey.shared] at hsh
              cases hp : Primitives.shared sender.secret peer.bytes with
              | none => simp [hp] at hsh
              | some raw =>
                simp only [hp] at hsh
                cases hsh
                exact sym_shared_eq_some hp
            have hhashOk : ListOk P (sha512 cookie.bytes.data).bytes.data :=
              listOk_ofAtom.mpr (by simp [AtomOk])
            have hbodyOk : ListOk P (Wire.encode (β := SymBytes) body) := by
              rw [sym_handshakeContents_encode]
              exact listOk_append (listOk_append (listOk_append hbnOk hspOk) hhashOk) hrepOk
            have hpol : P sh.secret e1.nonce.1.bytes.data (Wire.encode (β := SymBytes) body) := by
              refine ⟨fun hk => absurd (hshEq ▸ hk) (hdhNeCk peerSk), fun hk _ c _ hsl => ?_⟩
              have hbodySl :=
                (sym_handshakeContents_decode_eq_some
                  (sym_handshakeContents_roundtrip body)).2.2.2.1
              have hshaEq : ofAtom (.sha512 cookie.bytes.data) = ofAtom (.sha512 c.bytes.data) :=
                hbodySl.trans hsl
              have hckData : cookie.bytes.data = c.bytes.data := by
                injection ofAtom_inj hshaEq
              have hckEq : cookie = c := by
                cases cookie; cases c; exact congrArg Cookie.mk (Fixed.ext hckData)
              subst hckEq
              exact ⟨baseNonce, sessPk, reply, rfl,
                hsent reply (by rw [hrep]) ⟨peerSk, hpeerPub, hshEq ▸ hk⟩⟩
            let ct := Primitives.seal sh.secret e1.nonce.1.bytes (Wire.encode (β := SymBytes) body)
            have hctOk : ListOk P ct :=
              listOk_ofAtom.mpr (by rw [AtomOk]; exact ⟨hpol, hbodyOk⟩)
            have hctSz : WireBytes.size ct = handshakeCipherSize := by
              change (ofAtom (.seal _ _ (Wire.encode (β := SymBytes) body))).length = 248
              simp [Atom.wireLen, macSize, sym_handshakeContents_encode_len]
            have hwire : Wire.encode (β := SymBytes)
                (SessionPacket.handshake ⟨cookie, e1.nonce.1, ⟨ct⟩⟩) =
                [.lit 0x1a] ++ (cookie.bytes.data ++ (e1.nonce.1.bytes.data ++ ct)) := by
              simp [Wire.encode, Codec.encode, Wire.codec, Codec.tagged, Codec.u8, Codec.case,
                Codec.toEnd, Codec.pair, Codec.map, Codec.fixed, Sealed.fixedCodec,
                Codec.filterMap, SessionPacket.kind, Wire.PacketType.cryptoHandshake,
                Fixed.of?, hctSz, WireBytes.empty, WireBytes.push, WireBytes.append,
                List.append_assoc]
            refine ⟨hckOk, listOk_fresh_nonce e1, hctOk, ?_⟩
            change ListOk P (Wire.encode (β := SymBytes)
              (SessionPacket.handshake ⟨cookie, e1.nonce.1, ⟨ct⟩⟩))
            rw [hwire]
            exact listOk_append (by simp [ListOk, ByteOk])
              (listOk_append hckOk (listOk_append (listOk_fresh_nonce e1) hctOk))

/-- Discharges the `hB_no_self` premise of `handshake_authenticity` whenever
every entry in `SentB` came from a successful `makeHandshakeWith` call on
`jarB`. -/
theorem makeHandshakeWith_no_self
    {jarB : CookieJar SymKey} {idB : SecretKey SymKey .identity}
    {peerId : PublicKey SymBytes .identity}
    {SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    (hSentB : ∀ c bn sp rc, SentB c bn sp rc →
      ∃ now peer peerDht e hs,
        (makeHandshakeWith jarB now idB c bn sp peer peerDht e).1 = some hs) :
    ∀ c bn sp rc, SentB c bn sp rc → ¬ IsCookieOfFor jarB.key.secret peerId c := by
  intro c bn sp rc h hfor
  obtain ⟨_, _, _, _, _, hmk⟩ := hSentB c bn sp rc h
  exact makeHandshakeWith_not_own_cookie hmk hfor.isCookieOf

private theorem listOk_zeros {P} (n : Nat) :
    ListOk P (WireBytes.zeros (β := SymBytes) n).1 :=
  listOk_map_lit _

private theorem listOk_pub {P} {r : KeyRole} (sk : SecretKey SymKey r) :
    ListOk P (sk.publicKey (β := SymBytes)).bytes.data :=
  listOk_ofAtom.mpr (by simp [AtomOk])

private theorem listOk_aead {P} (k : SymKey) (ad p : SymBytes) (hp : ListOk P p) :
    ListOk P (Primitives.aeadSeal k ad p) :=
  listOk_ofAtom.mpr (by rw [AtomOk]; exact hp)

private theorem listOk_xchacha {P} (k : SymKey) (n : Fixed SymBytes 24) (p : SymBytes)
    (hp : ListOk P p) : ListOk P (Primitives.xchachaSeal k n p) :=
  listOk_ofAtom.mpr (by rw [AtomOk]; exact hp)

private theorem fixed_of?_eq_some {n : Nat} {bs : SymBytes} {f : Fixed SymBytes n}
    (h : Fixed.of? bs = some f) : f.data = bs := by
  unfold Fixed.of? at h
  split at h
  · cases h; rfl
  · cases h

private theorem sym_secretKey_shared_eq_some {r1 r2 : KeyRole}
    {sk : SecretKey SymKey r1} {pk : PublicKey SymBytes r2} {sh : SharedKey SymKey}
    (h : sk.shared pk = some sh) :
    ∃ peerSk, pk.bytes.data = ofAtom (.pub peerSk)
      ∧ sh.secret = SymKey.mkDh sk.secret peerSk := by
  simp only [SecretKey.shared] at h
  cases hp : Primitives.shared sk.secret pk.bytes with
  | none => simp [hp] at h
  | some raw =>
    simp only [hp] at h
    cases h
    exact sym_shared_eq_some hp

/-- Sealing a `CookieRequest` preserves `HandshakePolicy` when no DH key derived
from `dhtSecret` equals `cookieKeyB`. The 72-byte `CookieRequestContents` plaintext cannot
match the 232-byte handshake clause. -/
theorem cookieRequest_preserves_policy
    {idA idB cookieKeyB : SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    {dhtSecret : SecretKey SymKey .node}
    {selfNode peerNode : PublicKey SymBytes .node} {selfId : PublicKey SymBytes .identity}
    {echo : UInt64} {e : Entropy SymBytes SymKey}
    {nonce : Nonce SymBytes} {sealed : Sealed SymBytes (CookieRequestContents SymBytes)}
    (hseal : (sealPeerWith dhtSecret peerNode (CookieRequestContents.mk selfId echo) e).1 =
      some (nonce, sealed))
    (hselfNode : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      selfNode.bytes.data)
    (hselfId : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      selfId.bytes.data)
    (hdhtNeCk : ∀ peerSk, SymKey.mkDh dhtSecret.secret peerSk ≠ cookieKeyB) :
    let P := HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB
    ListOk P nonce.bytes.data
    ∧ ListOk P sealed.cipher
    ∧ ListOk P (Wire.encode (β := SymBytes)
        (SessionPacket.cookieRequest ⟨selfNode, nonce, sealed⟩)) := by
  intro P
  unfold sealPeerWith at hseal
  cases hsh : dhtSecret.shared peerNode with
  | none => simp [hsh] at hseal
  | some sh =>
    simp only [hsh, SharedKey.sealFresh, SharedKey.sealFreshRaw] at hseal
    cases hseal
    obtain ⟨peerSk, _, hshEq⟩ := sym_secretKey_shared_eq_some hsh
    let q : CookieRequestContents SymBytes := ⟨selfId, echo⟩
    have hqOk : ListOk P (Wire.encode (β := SymBytes) q) := by
      rw [sym_cookieQuery_encode]
      exact listOk_append (listOk_append hselfId (listOk_zeros 32)) (listOk_map_lit _)
    have hpol : P sh.secret e.nonce.1.bytes.data (Wire.encode (β := SymBytes) q) := by
      refine ⟨fun hk => absurd (hshEq ▸ hk) (hdhtNeCk peerSk), fun _ hlen => ?_⟩
      rw [sym_cookieQuery_encode_len] at hlen; omega
    let ct := Primitives.seal sh.secret e.nonce.1.bytes (Wire.encode (β := SymBytes) q)
    have hctOk : ListOk P ct :=
      listOk_ofAtom.mpr (by rw [AtomOk]; exact ⟨hpol, hqOk⟩)
    have hctSz : WireBytes.size ct = cookieRequestCipherSize := by
      change (ofAtom (.seal _ _ (Wire.encode (β := SymBytes) q))).length = 88
      simp [Atom.wireLen, macSize, sym_cookieQuery_encode_len]
    have hwire : Wire.encode (β := SymBytes)
        (SessionPacket.cookieRequest ⟨selfNode, e.nonce.1, ⟨ct⟩⟩) =
        [.lit 0x18] ++ (selfNode.bytes.data ++ (e.nonce.1.bytes.data ++ ct)) := by
      simp [Wire.encode, Codec.encode, Wire.codec, Codec.tagged, Codec.u8, Codec.case,
        Codec.toEnd, Codec.pair, Codec.map, Codec.fixed, Sealed.fixedCodec,
        Codec.filterMap, SessionPacket.kind, Wire.PacketType.cookieRequest,
        Fixed.of?, hctSz, WireBytes.empty, WireBytes.push, WireBytes.append,
        List.append_assoc]
    refine ⟨listOk_fresh_nonce e, hctOk, ?_⟩
    change ListOk P (Wire.encode (β := SymBytes)
      (SessionPacket.cookieRequest ⟨selfNode, e.nonce.1, ⟨ct⟩⟩))
    rw [hwire]
    exact listOk_append (by simp [ListOk, ByteOk])
      (listOk_append hselfNode (listOk_append (listOk_fresh_nonce e) hctOk))

/-- `c` holds `key`. We state this with `rekey` because `CounterSender.key` is
private. -/
def CounterSenderHoldsKey {β σ : Type} [WireBytes β]
    (c : CounterSender β σ) (key : SharedKey σ) : Prop :=
  c = c.rekey key

theorem counterSenderHoldsKey_start {β σ : Type} [WireBytes β]
    (key : SharedKey σ) (seed : NonceSeed β) :
    CounterSenderHoldsKey (CounterSender.start key seed) key := rfl

theorem counterSenderHoldsKey_rekey {β σ : Type} [WireBytes β]
    (c : CounterSender β σ) (key : SharedKey σ) :
    CounterSenderHoldsKey (c.rekey key) key := rfl

theorem counterSenderHoldsKey_sealRaw {β σ : Type} [WireBytes β] [Primitives β σ]
    {c : CounterSender β σ} {key : SharedKey σ}
    (h : CounterSenderHoldsKey c key) (plain : β) :
    (c.sealRaw plain).2.1 = Primitives.seal key.secret c.next.bytes plain
    ∧ CounterSenderHoldsKey (c.sealRaw plain).2.2 key := by
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Key invariant allowing `Channel.seal` to preserve `HandshakePolicy`. Noise
channels always satisfy this because they only emit `Atom.xchacha`. -/
def ChannelKeyOk (idA idB cookieKeyB : SymKey) : Channel SymBytes SymKey → Prop
  | .classic s _ =>
    ∃ key : SharedKey SymKey,
      CounterSenderHoldsKey s key
      ∧ key.secret ≠ cookieKeyB
      ∧ key.secret ≠ SymKey.mkDh idA idB
  | .noise _ _ => True

theorem channelKeyOk_startClassic {idA idB cookieKeyB : SymKey}
    {shared : SharedKey SymKey} (seed : NonceSeed SymBytes) (peerBase : Nonce SymBytes)
    (hneCk : shared.secret ≠ cookieKeyB) (hneDh : shared.secret ≠ SymKey.mkDh idA idB) :
    ChannelKeyOk idA idB cookieKeyB (Channel.startClassic shared seed peerBase) :=
  ⟨shared, counterSenderHoldsKey_start shared seed, hneCk, hneDh⟩

theorem channelKeyOk_startNoise {idA idB cookieKeyB : SymKey}
    (sendKey recvKey : Crypto.Noise.CipherKey SymKey) :
    ChannelKeyOk idA idB cookieKeyB (Channel.startNoise sendKey recvKey) :=
  trivial

theorem channelKeyOk_rekey {idA idB cookieKeyB : SymKey}
    (ch : Channel SymBytes SymKey) {shared : SharedKey SymKey} (peerBase : Nonce SymBytes)
    (hneCk : shared.secret ≠ cookieKeyB) (hneDh : shared.secret ≠ SymKey.mkDh idA idB) :
    ChannelKeyOk idA idB cookieKeyB (ch.rekey shared peerBase) := by
  cases ch with
  | classic s _ => exact ⟨shared, counterSenderHoldsKey_rekey s shared, hneCk, hneDh⟩
  | noise _ _ => trivial

private theorem listOk_padded_dataContents {P}
    (received number : UInt32) (padLen : Nat) (type : UInt8) {payload : SymBytes}
    (hpayload : ListOk P payload) :
    ListOk P (Wire.encode (β := SymBytes)
      (DataContents.mk received number
        (WireBytes.push (WireBytes.zeros (β := SymBytes) padLen).1 type ++ payload))) := by
  have henc : Wire.encode (β := SymBytes)
      (DataContents.mk received number
        (WireBytes.push (WireBytes.zeros (β := SymBytes) padLen).1 type ++ payload)) =
      (u32Lits received).map .lit ++ (u32Lits number).map .lit ++
        ((WireBytes.zeros (β := SymBytes) padLen).1 ++ [.lit type] ++ payload) := by
    simp [Wire.encode, Codec.encode, Wire.codec, Codec.map, Codec.pair, Codec.rest,
      sym_u32_put, WireBytes.empty, WireBytes.push, WireBytes.append, List.append_assoc]
  rw [henc]
  exact listOk_append (listOk_append (listOk_map_lit _) (listOk_map_lit _))
    (listOk_append (listOk_append (listOk_zeros padLen) (by simp [ListOk, ByteOk])) hpayload)

private theorem listOk_sessionPacket_data {P} (pkt : CryptoData SymBytes)
    (hct : ListOk P pkt.cipher) :
    ListOk P (Wire.encode (β := SymBytes) (SessionPacket.data pkt)) := by
  have hwire : Wire.encode (β := SymBytes) (SessionPacket.data pkt) =
      ([0x1b, (pkt.nonceTail >>> 8).toUInt8, pkt.nonceTail.toUInt8] : List UInt8).map .lit ++
        pkt.cipher := by
    simp [Wire.encode, Codec.encode, Wire.codec, Codec.tagged, Codec.u8, Codec.u16,
      Codec.rest, Codec.pair, Codec.filterMap, Codec.case, SessionPacket.kind,
      Wire.PacketType.cryptoData, WireBytes.empty, WireBytes.push, WireBytes.append]
  rw [hwire]
  exact listOk_append (listOk_map_lit _) hct

/-- Sealing on a Noise `Channel` preserves `ListOk P` for every `P` and never
produces an `Atom.seal` ciphertext. -/
theorem channel_seal_noise_preserves_listOk
    {P : SymKey → SymBytes → SymBytes → Prop}
    {sender : NoiseSender SymBytes SymKey} {receiver : NoiseReceiver SymBytes SymKey}
    {received number : UInt32} {kind : UInt8} {payload : SymBytes}
    {pkt : CryptoData SymBytes} {ch' : Channel SymBytes SymKey}
    (hseal : (Channel.noise sender receiver).seal received number kind payload = some (pkt, ch'))
    (hpayload : ListOk P payload) :
    (∀ k n p, pkt.cipher ≠ ofAtom (.seal k n p))
    ∧ ListOk P pkt.cipher
    ∧ ListOk P (Wire.encode (β := SymBytes) (SessionPacket.data pkt))
    ∧ ∃ sender', ch' = .noise sender' receiver := by
  unfold Channel.seal at hseal
  split at hseal
  · cases hseal
  dsimp only at hseal
  split at hseal
  · cases hseal
  dsimp only [NoiseSender.sealWire, NoiseSender.sealRaw] at hseal
  cases hseal
  have hplain := listOk_padded_dataContents received number
    ((maxCryptoData - (1 + WireBytes.size payload)) % cryptoPadding) kind hpayload
  refine ⟨?_, listOk_xchacha _ _ _ hplain,
    listOk_sessionPacket_data _ (listOk_xchacha _ _ _ hplain), _, rfl⟩
  intro k n p heq
  cases ofAtom_inj heq

/-- Sealing on a classic `Channel` preserves `HandshakePolicy` when the session
key differs from `cookieKeyB` and `mkDh idA idB`. -/
theorem channel_seal_classic_preserves_policy
    {idA idB cookieKeyB : SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    {sender : CounterSender SymBytes SymKey} {receiver : WindowedReceiver SymBytes SymKey}
    {key : SharedKey SymKey} {received number : UInt32} {kind : UInt8} {payload : SymBytes}
    {pkt : CryptoData SymBytes} {ch' : Channel SymBytes SymKey}
    (hseal : (Channel.classic sender receiver).seal received number kind payload = some (pkt, ch'))
    (hkey : CounterSenderHoldsKey sender key)
    (hneCk : key.secret ≠ cookieKeyB)
    (hneDh : key.secret ≠ SymKey.mkDh idA idB)
    (hpayload : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB) payload) :
    let P := HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB
    ListOk P pkt.cipher
    ∧ ListOk P (Wire.encode (β := SymBytes) (SessionPacket.data pkt))
    ∧ ∃ sender', ch' = .classic sender' receiver ∧ CounterSenderHoldsKey sender' key := by
  intro P
  unfold Channel.seal at hseal
  split at hseal
  · cases hseal
  dsimp only at hseal
  split at hseal
  · cases hseal
  dsimp only [CounterSender.sealWire] at hseal
  cases hseal
  let padLen := (maxCryptoData - (1 + WireBytes.size payload)) % cryptoPadding
  let plain := Wire.encode (β := SymBytes)
    (DataContents.mk received number
      (WireBytes.push (WireBytes.zeros (β := SymBytes) padLen).1 kind ++ payload))
  obtain ⟨hctEq, hkey'⟩ := counterSenderHoldsKey_sealRaw hkey plain
  have hplain : ListOk P plain :=
    listOk_padded_dataContents received number padLen kind hpayload
  have hpol : P key.secret sender.next.bytes.data plain :=
    ⟨fun hk => absurd hk hneCk, fun hk => absurd hk hneDh⟩
  have hct : ListOk P (sender.sealRaw plain).2.1 := by
    rw [hctEq]
    exact listOk_ofAtom.mpr (by rw [AtomOk]; exact ⟨hpol, hplain⟩)
  exact ⟨hct, listOk_sessionPacket_data _ hct, _, rfl, hkey'⟩

/-- `Channel.seal` preserves `ChannelKeyOk` and `HandshakePolicy` for both
classic and Noise channels. -/
theorem channel_seal_preserves_policy
    {idA idB cookieKeyB : SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    {ch ch' : Channel SymBytes SymKey} {received number : UInt32} {kind : UInt8}
    {payload : SymBytes} {pkt : CryptoData SymBytes}
    (hseal : ch.seal received number kind payload = some (pkt, ch'))
    (hch : ChannelKeyOk idA idB cookieKeyB ch)
    (hpayload : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB) payload) :
    let P := HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB
    ChannelKeyOk idA idB cookieKeyB ch'
    ∧ ListOk P pkt.cipher
    ∧ ListOk P (Wire.encode (β := SymBytes) (SessionPacket.data pkt)) := by
  cases ch with
  | classic s r =>
    rcases hch with ⟨key, hkey, hneCk, hneDh⟩
    obtain ⟨hct, hwire, s', rfl, hkey'⟩ :=
      channel_seal_classic_preserves_policy hseal hkey hneCk hneDh hpayload
    exact ⟨⟨key, hkey', hneCk, hneDh⟩, hct, hwire⟩
  | noise s r =>
    obtain ⟨_, hct, hwire, s', rfl⟩ := channel_seal_noise_preserves_listOk hseal hpayload
    exact ⟨trivial, hct, hwire⟩

/-- `NoiseIk.createInitiationWith` preserves `HandshakePolicy` when the caller
records the minted cookie if `jar.key.secret = cookieKeyB`. It only seals the
static key and payload with `aeadSeal`, so it never emits `Atom.seal` under
`mkDh idA idB`. -/
theorem createInitiationWith_preserves_policy
    {idA idB cookieKeyB : SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    {jar : CookieJar SymKey} {now : Time} {identity : SecretKey SymKey .identity}
    {peerCookie : Cookie SymBytes} {peerId : PublicKey SymBytes .identity}
    {peerDht : PublicKey SymBytes .node} {e : Entropy SymBytes SymKey}
    {init : NoiseInitiator SymBytes SymKey} {msg : NoiseInitiation SymBytes}
    (hmk : (NoiseIk.createInitiationWith jar now identity peerCookie peerId peerDht e).1 =
      some (init, msg))
    (hckOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      peerCookie.bytes.data)
    (hpeerOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      peerId.bytes.data)
    (hpeerDhtOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      peerDht.bytes.data)
    (hissue : jar.key.secret = cookieKeyB →
      IssuedCookieB e.nonce.1.bytes.data
        (Wire.encode (β := SymBytes)
          (⟨now.toSeconds.toUInt64, peerId, peerDht⟩ : CookieContents SymBytes))) :
    let P := HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB
    ListOk P msg.cookie.bytes.data
    ∧ ListOk P msg.ephemeral.bytes.data
    ∧ ListOk P msg.encryptedStatic.data
    ∧ ListOk P msg.encryptedPayload.data
    ∧ ListOk P (Wire.encode (β := SymBytes) (SessionPacket.noiseInit msg)) := by
  intro P
  unfold NoiseIk.createInitiationWith NoiseIk.createInitiationM at hmk
  dsimp only [StateT.run] at hmk
  split at hmk
  · cases hmk
  dsimp only [bind, StateT.bind, pure] at hmk
  cases hrep : jar.makeWith now peerId peerDht e with
  | mk r? e1 =>
    rw [hrep] at hmk
    cases r? with
    | none => cases hmk
    | some ourCookie =>
      dsimp only [StateT.bind, bind] at hmk
      let eph : SecretKey SymKey .session := (e1.secretKey (role := .session)).1
      let s0 := Crypto.Noise.mixHash (eph.publicKey (β := SymBytes)).bytes.data
        (Crypto.Noise.initialize (NoiseIk.prologue noiseVersion peerCookie) peerId)
      cases hm1 : Crypto.Noise.mixKey eph peerId s0 with
      | none =>
        dsimp only [eph, s0] at hm1
        rw [hm1] at hmk; cases hmk
      | some sk1 =>
        rcases sk1 with ⟨s1, k1⟩
        dsimp only [eph, s0] at hm1
        rw [hm1] at hmk
        dsimp only [Crypto.Noise.encryptAndHash] at hmk
        cases hes : Fixed.of? (n := noiseStaticCipherSize)
            (Primitives.aeadSeal k1.secret s1.hash.data
              (identity.publicKey (β := SymBytes)).bytes.data) with
        | none => rw [hes] at hmk; cases hmk
        | some encryptedStatic =>
          rw [hes] at hmk
          dsimp only [StateT.bind, StateT.pure, bind, pure] at hmk
          let s2 := Crypto.Noise.mixHash
            (Primitives.aeadSeal k1.secret s1.hash.data
              (identity.publicKey (β := SymBytes)).bytes.data) s1
          cases hm2 : Crypto.Noise.mixKey identity peerId s2 with
          | none =>
            dsimp only [s2] at hm2
            rw [hm2] at hmk; cases hmk
          | some sk2 =>
            rcases sk2 with ⟨s3, k2⟩
            dsimp only [s2] at hm2
            rw [hm2] at hmk
            dsimp only at hmk
            cases hep : Fixed.of? (n := noisePayloadCipherSize)
                (Primitives.aeadSeal k2.secret s3.hash.data ourCookie.bytes.data) with
            | none => rw [hep] at hmk; cases hmk
            | some encryptedPayload =>
              rw [hep] at hmk
              change some _ = some (init, msg) at hmk
              cases hmk
              have hourOk : ListOk P ourCookie.bytes.data :=
                makeWith_preserves_policy (by rw [hrep]) hpeerOk hpeerDhtOk hissue
              have hephOk : ListOk P (eph.publicKey (β := SymBytes)).bytes.data := listOk_pub eph
              have hesOk : ListOk P encryptedStatic.data := by
                rw [fixed_of?_eq_some hes]
                exact listOk_aead _ _ _ (listOk_pub identity)
              have hepOk : ListOk P encryptedPayload.data := by
                rw [fixed_of?_eq_some hep]
                exact listOk_aead _ _ _ hourOk
              have hwire : Wire.encode (β := SymBytes)
                  (SessionPacket.noiseInit
                    ⟨noiseVersion, peerCookie, eph.publicKey, encryptedStatic, encryptedPayload⟩) =
                  ([0x1c, noiseVersion] : List UInt8).map .lit ++
                    (peerCookie.bytes.data ++ ((eph.publicKey (β := SymBytes)).bytes.data ++
                      (encryptedStatic.data ++ encryptedPayload.data))) := by
                simp [Wire.encode, Codec.encode, Wire.codec, Codec.tagged, Codec.u8,
                  noisePacketCodec, Codec.map, Codec.pair, Codec.fixed, SessionPacket.kind,
                  Wire.PacketType.noiseHandshake, WireBytes.empty, WireBytes.push,
                  WireBytes.append, List.append_assoc]
              refine ⟨hckOk, hephOk, hesOk, hepOk, ?_⟩
              change ListOk P (Wire.encode (β := SymBytes)
                (SessionPacket.noiseInit
                  ⟨noiseVersion, peerCookie, eph.publicKey, encryptedStatic, encryptedPayload⟩))
              rw [hwire]
              exact listOk_append (listOk_map_lit _)
                (listOk_append hckOk (listOk_append hephOk (listOk_append hesOk hepOk)))

/-- `NoiseIk.respondWith` preserves `ListOk P` for every `P` and returns a Noise
channel. It only echoes `opened.otherCookie` inside `aeadSeal`. -/
theorem respondWith_preserves_listOk
    {P : SymKey → SymBytes → SymBytes → Prop}
    {jar : CookieJar SymKey} {opened : OpenedNoise SymBytes SymKey}
    {e : Entropy SymBytes SymKey} {resp : NoiseResponse SymBytes}
    {ch : Channel SymBytes SymKey}
    (hresp : (NoiseIk.respondWith jar opened e).1 = some (resp, ch))
    (hckOk : ListOk P opened.otherCookie.bytes.data) :
    ListOk P resp.ephemeral.bytes.data
    ∧ ListOk P resp.encryptedPayload.data
    ∧ ListOk P (Wire.encode (β := SymBytes) (SessionPacket.noiseResponse resp))
    ∧ ∃ s r, ch = .noise s r := by
  unfold NoiseIk.respondWith NoiseIk.respondM at hresp
  by_cases hg : jar.isOurs opened.otherCookie = true
  · simp [hg, StateT.run, pure, StateT.pure] at hresp
  simp only [hg, Bool.false_eq_true, ↓reduceIte, StateT.run, bind, StateT.bind, pure] at hresp
  let eph : SecretKey SymKey .session := (e.secretKey (role := .session)).1
  let s5 := Crypto.Noise.mixHash (eph.publicKey (β := SymBytes)).bytes.data opened.symmetric
  cases hm1 : Crypto.Noise.mixKey eph opened.peerEphemeral s5 with
  | none => dsimp only [eph, s5] at hm1; rw [hm1] at hresp; cases hresp
  | some sk1 =>
    rcases sk1 with ⟨s6, _⟩
    dsimp only [eph, s5] at hm1
    rw [hm1] at hresp
    dsimp only at hresp
    cases hm2 : Crypto.Noise.mixKey eph opened.identity s6 with
    | none => dsimp only [eph] at hm2; rw [hm2] at hresp; cases hresp
    | some sk2 =>
      rcases sk2 with ⟨s7, k⟩
      dsimp only [eph] at hm2
      rw [hm2] at hresp
      dsimp only [Crypto.Noise.encryptAndHash] at hresp
      cases hep : Fixed.of? (n := noisePayloadCipherSize)
          (Primitives.aeadSeal k.secret s7.hash.data opened.otherCookie.bytes.data) with
      | none => rw [hep] at hresp; cases hresp
      | some encryptedPayload =>
        rw [hep] at hresp
        change some _ = some (resp, ch) at hresp
        cases hresp
        have hephOk : ListOk P (eph.publicKey (β := SymBytes)).bytes.data := listOk_pub eph
        have hepOk : ListOk P encryptedPayload.data := by
          rw [fixed_of?_eq_some hep]
          exact listOk_aead _ _ _ hckOk
        have hwire : Wire.encode (β := SymBytes)
            (SessionPacket.noiseResponse ⟨noiseVersion, eph.publicKey, encryptedPayload⟩) =
            ([0x1c, noiseVersion] : List UInt8).map .lit ++
              ((eph.publicKey (β := SymBytes)).bytes.data ++ encryptedPayload.data) := by
          simp [Wire.encode, Codec.encode, Wire.codec, Codec.tagged, Codec.u8,
            noisePacketCodec, Codec.map, Codec.pair, Codec.fixed, SessionPacket.kind,
            Wire.PacketType.noiseHandshake, WireBytes.empty, WireBytes.push,
            WireBytes.append, List.append_assoc]
        refine ⟨hephOk, hepOk, ?_, _, _, rfl⟩
        change ListOk P (Wire.encode (β := SymBytes)
          (SessionPacket.noiseResponse ⟨noiseVersion, eph.publicKey, encryptedPayload⟩))
        rw [hwire]
        exact listOk_append (listOk_map_lit _) (listOk_append hephOk hepOk)

/-- `NoiseIk.respondWith` preserves `HandshakePolicy` and produces a channel
satisfying `ChannelKeyOk`. -/
theorem respondWith_preserves_policy
    {idA idB cookieKeyB : SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    {jar : CookieJar SymKey} {opened : OpenedNoise SymBytes SymKey}
    {e : Entropy SymBytes SymKey} {resp : NoiseResponse SymBytes}
    {ch : Channel SymBytes SymKey}
    (hresp : (NoiseIk.respondWith jar opened e).1 = some (resp, ch))
    (hckOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      opened.otherCookie.bytes.data) :
    let P := HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB
    ListOk P resp.ephemeral.bytes.data
    ∧ ListOk P resp.encryptedPayload.data
    ∧ ListOk P (Wire.encode (β := SymBytes) (SessionPacket.noiseResponse resp))
    ∧ ChannelKeyOk idA idB cookieKeyB ch := by
  obtain ⟨heph, hep, hwire, s, r, rfl⟩ := respondWith_preserves_listOk hresp hckOk
  exact ⟨heph, hep, hwire, trivial⟩

/-- Small Lean reference builder omitting `jar.isOurs` (not the `c-toxcore` C
source), kept solely to document why `isOurs` is needed. -/
def makeHandshakeUnguarded {β σ : Type} [WireBytes β] [Primitives β σ]
    (jar : CookieJar σ) (now : Time) (identity : SecretKey σ .identity)
    (cookie : Cookie β) (baseNonce : Nonce β) (sessionKey : PublicKey β .session)
    (peer : PublicKey β .identity) (peerNodeId : PublicKey β .node) (e : Entropy β σ) :
    Option (Handshake β) × Entropy β σ :=
  match identity.shared peer with
  | none => (none, e)
  | some shared =>
    let (reply?, e) := jar.makeWith now peer peerNodeId e
    match reply? with
    | none => (none, e)
    | some reply =>
      let body : HandshakeContents β :=
        ⟨baseNonce, sessionKey, sha512 cookie.bytes.data, reply⟩
      let (nonce, sealed, e) := shared.sealFresh body e
      (some ⟨cookie, nonce, sealed⟩, e)

/-- Constructive cookie-reflection attack on `makeHandshakeUnguarded` (a small
Lean reference builder omitting `isOurs`, not the `c-toxcore` C source) when
only `dhtA` is compromised. `idA`, `idB`, `cookieKeyB`, `dhtB`, `sessB`, and
`mkDh idA idB` are all underivable, and A sends no packets. B accepts the
reflected handshake as coming from A and opens the reflected `0x1b` packet
via `WindowedReceiver`. The real `makeHandshakeWith` rejects the same cookie. -/
theorem cookie_reflection_attack
    (now : Time) (htime : now.toSeconds < 2 ^ 64)
    (echoB : UInt64) (seedB : NonceSeed SymBytes)
    (eAns eHs : Entropy SymBytes SymKey) (msg : SymBytes) :
    let idA : SymKey := .fresh 1
    let idB : SymKey := .fresh 2
    let cookieKeyB : SymKey := .fresh 3
    let dhtA : SymKey := .fresh 4
    let dhtB : SymKey := .fresh 5
    let sessB : SymKey := .fresh 6
    let jarB : CookieJar SymKey := ⟨⟨cookieKeyB⟩⟩
    let pubIdA : PublicKey SymBytes .identity := SecretKey.publicKey ⟨idA⟩
    let pubIdB : PublicKey SymBytes .identity := SecretKey.publicKey ⟨idB⟩
    let pubDhtA : PublicKey SymBytes .node := SecretKey.publicKey ⟨dhtA⟩
    let pubDhtB : PublicKey SymBytes .node := SecretKey.publicKey ⟨dhtB⟩
    let pubSessB : PublicKey SymBytes .session := SecretKey.publicKey ⟨sessB⟩
    let K : Knowledge :=
      { keys := fun k => k = dhtA
        msgs := fun m => m = pubIdA.bytes.data ∨ m = pubDhtB.bytes.data }
    (¬ DerivesKey K idA ∧ ¬ DerivesKey K idB ∧ ¬ DerivesKey K cookieKeyB
      ∧ ¬ DerivesKey K dhtB ∧ ¬ DerivesKey K sessB
      ∧ ¬ DerivesKey K (SymKey.mkDh idA idB))
    ∧ ∃ (advReq : CookieRequest SymBytes)
        (resp : CookieResponse SymBytes) (cookieB : Cookie SymBytes)
        (hsB : Handshake SymBytes) (opened : Opened SymBytes) (sh : SharedKey SymKey),
        Derives K (Wire.encode (β := SymBytes) (SessionPacket.cookieRequest advReq))
        ∧ (jarB.answerWith now ⟨dhtB⟩ pubIdB advReq eAns).1 = some resp
        ∧ resp.payload.open ⟨SymKey.mkDh dhtB dhtA⟩ resp.nonce = some ⟨cookieB, echoB⟩
        ∧ (makeHandshakeUnguarded jarB now ⟨idB⟩ cookieB seedB.base pubSessB
            pubIdA pubDhtA eHs).1 = some hsB
        ∧ openHandshakeWith jarB ⟨idB⟩ now hsB = some opened
        ∧ opened.identity = pubIdA
        ∧ opened.nodeId = pubDhtA
        ∧ opened.baseNonce = seedB.base
        ∧ opened.sessionKey = pubSessB
        ∧ (SecretKey.mk (role := .session) sessB).shared opened.sessionKey = some sh
        ∧ (let (n, ct, _) := (CounterSender.start sh seedB).sealRaw msg
           (WindowedReceiver.start sh opened.baseNonce).openRaw n.tail ct =
             some (msg, WindowedReceiver.start sh opened.baseNonce))
        ∧ (makeHandshakeWith jarB now ⟨idB⟩ cookieB seedB.base pubSessB
            pubIdA pubDhtA eHs).1 = none := by
  intro idA idB cookieKeyB dhtA dhtB sessB jarB pubIdA pubIdB pubDhtA pubDhtB pubSessB K
  have hnoA : ¬ DerivesKey K idA := not_derivesKey_fresh (by decide)
  have hnoB : ¬ DerivesKey K idB := not_derivesKey_fresh (by decide)
  have hnoCk : ¬ DerivesKey K cookieKeyB := not_derivesKey_fresh (by decide)
  have hnoDhtB : ¬ DerivesKey K dhtB := not_derivesKey_fresh (by decide)
  have hnoSessB : ¬ DerivesKey K sessB := not_derivesKey_fresh (by decide)
  have hnoDh : ¬ DerivesKey K (SymKey.mkDh idA idB) :=
    not_derivesKey_mkDh (SymKey.mkDh_ne_fresh idA idB 4) hnoA hnoB
  refine ⟨⟨hnoA, hnoB, hnoCk, hnoDhtB, hnoSessB, hnoDh⟩, ?_⟩
  let advNonce : Nonce SymBytes := ⟨Fixed.zero 24⟩
  let query : CookieRequestContents SymBytes := ⟨pubIdA, echoB⟩
  let advCipher : SymBytes :=
    Primitives.seal (SymKey.mkDh dhtA dhtB) advNonce.bytes (Wire.encode query)
  let advReq : CookieRequest SymBytes := ⟨pubDhtA, advNonce, ⟨advCipher⟩⟩
  obtain ⟨cookieB, hmkCk, hckData⟩ := sym_cookie_makeWith jarB now pubIdA pubDhtA eAns
  obtain ⟨replyB, hmkReply, _⟩ := sym_cookie_makeWith jarB now pubIdA pubDhtA eHs
  let eAns1 := eAns.nonce.2
  let eHs1 := eHs.nonce.2
  let ans : CookieResponseContents SymBytes := ⟨cookieB, echoB⟩
  let resp : CookieResponse SymBytes :=
    ⟨eAns1.nonce.1, ⟨Primitives.seal (SymKey.mkDh dhtB dhtA) eAns1.nonce.1.bytes
      (Wire.encode ans)⟩⟩
  let body : HandshakeContents SymBytes :=
    ⟨seedB.base, pubSessB, sha512 cookieB.bytes.data, replyB⟩
  let hsB : Handshake SymBytes :=
    ⟨cookieB, eHs1.nonce.1, ⟨Primitives.seal (SymKey.mkDh idB idA) eHs1.nonce.1.bytes
      (Wire.encode body)⟩⟩
  let opened : Opened SymBytes := ⟨pubIdA, pubDhtA, seedB.base, pubSessB, replyB⟩
  let sh : SharedKey SymKey := ⟨SymKey.mkDh sessB sessB⟩
  have hadvSz : WireBytes.size advCipher = cookieRequestCipherSize := by
    change (ofAtom (.seal _ _ (Wire.encode query))).length = 88
    simp [Atom.wireLen, macSize, sym_cookieQuery_encode_len]
  have hderDhtA : DerivesKey K dhtA := .init rfl
  have hderPubIdA : Derives K pubIdA.bytes.data := .init (Or.inl rfl)
  have hderPubDhtB : Derives K (ofAtom (.pub dhtB)) := .init (Or.inr rfl)
  have hderDhtSh : DerivesKey K (SymKey.mkDh dhtA dhtB) := .dh hderDhtA hderPubDhtB
  have hderZero : ∀ n, Derives K (Fixed.zero (β := SymBytes) n).data := fun n =>
    Derives.ofBytes K (Bytes.zero n).data
  have hderQuery : Derives K (Wire.encode (β := SymBytes) query) := by
    rw [sym_cookieQuery_encode]
    exact .append (.append hderPubIdA (hderZero 32)) (Derives.lits K (u64Lits echoB))
  have hderReq :
      Derives K (Wire.encode (β := SymBytes) (SessionPacket.cookieRequest advReq)) := by
    have henc : Wire.encode (β := SymBytes) (SessionPacket.cookieRequest advReq) =
        ([.lit 0x18] ++ ofAtom (.pub dhtA) ++ advNonce.bytes.data) ++ advCipher := by
      simp [Wire.encode, Codec.encode, Wire.codec, Codec.tagged, Codec.u8, Codec.case,
        Codec.toEnd, Codec.pair, Codec.map, Codec.fixed, Sealed.fixedCodec, Codec.filterMap,
        SessionPacket.kind, Wire.PacketType.cookieRequest, advReq, pubDhtA, SecretKey.publicKey,
        Primitives.publicKey, Fixed.of?, hadvSz, WireBytes.empty, WireBytes.push,
        WireBytes.append, List.append_assoc]
    rw [henc]
    exact .append (.append (.append (.lit 0x18) (.pub hderDhtA)) (hderZero 24))
      (.seal hderDhtSh (hderZero 24) hderQuery)
  have hshDhtBA : (SecretKey.mk (role := .node) dhtB).shared pubDhtA =
      some ⟨SymKey.mkDh dhtB dhtA⟩ := sym_shared_pub dhtB dhtA
  have hshIdBA : (SecretKey.mk (role := .identity) idB).shared pubIdA =
      some ⟨SymKey.mkDh idB idA⟩ := sym_shared_pub idB idA
  have hpkNe : pubIdA ≠ pubIdB := fun h => by
    have heq : SymKey.fresh 1 = SymKey.fresh 2 := sym_publicKey_inj h
    cases heq
  have hansFull : jarB.answerWith now ⟨dhtB⟩ pubIdB advReq eAns =
      (some resp, eAns1.nonce.2) := by
    rw [answerWith_eq]
    simp only [advReq, hadvSz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      openPeerWith, hshDhtBA, Option.bind]
    simp only [advCipher, SymKey.mkDh_comm dhtA dhtB, sym_sealed_open_seal,
      sym_cookieQuery_roundtrip, query, beq_iff_eq, hpkNe, ↓reduceIte, hmkCk,
      sealPeerWith, hshDhtBA, SharedKey.sealFresh, SharedKey.sealFreshRaw, resp, ans, eAns1]
  have hopenResp :
      resp.payload.open ⟨SymKey.mkDh dhtB dhtA⟩ resp.nonce = some ⟨cookieB, echoB⟩ := by
    simp [resp, ans, sym_sealed_open_seal, sym_cookieAnswer_roundtrip]
  have hmkHs : (makeHandshakeUnguarded jarB now ⟨idB⟩ cookieB seedB.base pubSessB
      pubIdA pubDhtA eHs).1 = some hsB := by
    simp [makeHandshakeUnguarded, hshIdBA, hmkReply, SharedKey.sealFresh,
      SharedKey.sealFreshRaw, hsB, body, eHs1]
  have hopenCk := sym_cookie_open_makeWith jarB now pubIdA pubDhtA eAns
    (by rw [hmkCk]) htime
  have hhsSz : WireBytes.size hsB.payload.cipher = handshakeCipherSize := by
    change (ofAtom (.seal _ _ (Wire.encode body))).length = 248
    simp [Atom.wireLen, macSize, sym_handshakeContents_encode_len]
  have hopenHs : openHandshakeWith jarB ⟨idB⟩ now hsB = some opened := by
    rw [openHandshakeWith_eq]
    simp only [hhsSz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hsB, hopenCk, beq_iff_eq,
      show pubIdA ≠ SecretKey.publicKey ⟨idB⟩ from hpkNe, hshIdBA, Option.bind,
      sym_sealed_open_seal, sym_handshakeContents_roundtrip, finishOpenHandshake, body, opened,
      beq_self_eq_true]
  have hsh : (SecretKey.mk (role := .session) sessB).shared opened.sessionKey = some sh :=
    sym_shared_pub sessB sessB
  have hdata := counterSender_windowedReceiver_first sh seedB msg
  have hblocked : (makeHandshakeWith jarB now ⟨idB⟩ cookieB seedB.base pubSessB
      pubIdA pubDhtA eHs).1 = none := by
    cases h : (makeHandshakeWith jarB now ⟨idB⟩ cookieB seedB.base pubSessB
        pubIdA pubDhtA eHs).1 with
    | none => rfl
    | some _ =>
      exfalso
      apply makeHandshakeWith_not_own_cookie h
      have hn : eAns.nonce.1.bytes.data.length = 24 := eAns.nonce.1.bytes.size_eq
      let cc : CookieContents SymBytes := ⟨now.toSeconds.toUInt64, pubIdA, pubDhtA⟩
      have hcc := sym_cookieContents_encode_len cc
      refine ⟨Wire.encode (β := SymBytes) cc, ?_⟩
      change (cookieB.bytes.data.drop 24).take 88 =
        ofAtom (.seal jarB.key.secret ((cookieB.bytes.data.drop 0).take 24) _)
      rw [hckData, List.drop_zero, List.drop_left' hn, List.take_left' hn]
      apply List.take_of_length_le
      simp [Atom.wireLen, macSize, hcc, cc]
  exact ⟨advReq, resp, cookieB, hsB, opened, sh, hderReq,
    by rw [hansFull], hopenResp, hmkHs, hopenHs,
    rfl, rfl, rfl, rfl, hsh, hdata, hblocked⟩

/-! ### (d) `Program.run` equivalence and lifted monadic `Cookie` theorems -/

-- These proofs have to see what a program is.
unseal Program

section HandlerEquiv

variable {β σ ω : Type} [WireBytes β] [Primitives β σ] {below : Interface} {ε st : Type}

omit [Primitives β σ] in
private theorem handler_run_bind
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    (p : Handler β σ below ε st α) (k : α → Handler β σ below ε st γ)
    (s : st) (w : ω) (ctx : StepCtx β σ) (events : Array ε) :
    Program.run lower ((p >>= k) s) w ctx events =
      let ((a, s'), w', ctx', events') := Program.run lower (p s) w ctx events
      Program.run lower (k a s') w' ctx' events' :=
  rfl

omit [Primitives β σ] in
private theorem handler_run_now
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    (s : st) (w : ω) (ctx : StepCtx β σ) (events : Array ε) :
    Program.run lower ((Handler.now : Handler β σ below ε st _) s) w ctx events =
      ((ctx.clock.now, s), w, ctx, events) := rfl

private theorem handler_run_randSecret
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    (role : KeyRole) (s : st) (w : ω) (ctx : StepCtx β σ) (events : Array ε) :
    Program.run lower ((Handler.randSecret role : Handler β σ below ε st _) s) w ctx events =
      (((ctx.entropy.secretKey (role := role)).1, s), w,
        { ctx with entropy := (ctx.entropy.secretKey (role := role)).2 }, events) := rfl

private theorem handler_run_randNonceSeed
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    (s : st) (w : ω) (ctx : StepCtx β σ) (events : Array ε) :
    Program.run lower ((Handler.randNonceSeed : Handler β σ below ε st _) s) w ctx events =
      ((ctx.entropy.nonceSeed.1, s), w, { ctx with entropy := ctx.entropy.nonceSeed.2 },
        events) := rfl

private theorem handler_run_randU64
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    (s : st) (w : ω) (ctx : StepCtx β σ) (events : Array ε) :
    Program.run lower ((Handler.randU64 : Handler β σ below ε st _) s) w ctx events =
      ((ctx.entropy.u64.1, s), w, { ctx with entropy := ctx.entropy.u64.2 }, events) := rfl

private theorem handler_run_keyOpen
    [Std.TransOrd (CacheKey β)] [Std.LawfulEqOrd (CacheKey β)]
    {r : BoxRole} {r' : KeyRole} {α : Type} {sp : Span} [Wire β α sp]
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    {h : BoxHandle r} {sk : SecretKey σ r.toKeyRole}
    (peer : PublicKey β r') (nonce : Nonce β) (box : Sealed β α)
    (s : st) (w : ω) (ctx : StepCtx β σ) (events : Array ε)
    (hh : ctx.keys.HoldsBox h sk) :
    ∃ kr',
      Program.run lower ((Handler.keyOpen h peer nonce box : Handler β σ below ε st _) s)
          w ctx events =
        ((openPeerWith sk peer nonce box, s), w, { ctx with keys := kr' }, events)
      ∧ kr'.HoldsBox h sk := by
  refine ⟨(ctx.keys.openRaw h peer nonce box.cipher).2, ?_,
    KeyRing.holdsBox_openRaw hh peer nonce box.cipher⟩
  have hfst := KeyRing.openRaw_of_holds hh peer nonce box.cipher
  change (((ctx.keys.openRaw h peer nonce box.cipher).1 >>= Wire.decode, s), w,
    { ctx with keys := (ctx.keys.openRaw h peer nonce box.cipher).2 }, events) = _
  rw [hfst]
  simp only [openPeerWith, Sealed.open, SharedKey.openWire]
  cases sk.shared peer <;> rfl

private theorem handler_run_keySeal
    [Std.TransOrd (CacheKey β)] [Std.LawfulEqOrd (CacheKey β)]
    {r : BoxRole} {r' : KeyRole} {α : Type} {sp : Span} [Wire β α sp]
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    {h : BoxHandle r} {sk : SecretKey σ r.toKeyRole}
    (peer : PublicKey β r') (value : α)
    (s : st) (w : ω) (ctx : StepCtx β σ) (events : Array ε)
    (hh : ctx.keys.HoldsBox h sk) :
    ∃ kr',
      Program.run lower ((Handler.keySeal h peer value : Handler β σ below ε st _) s)
          w ctx events =
        (((sealPeerWith sk peer value ctx.entropy).1, s), w,
          { ctx with keys := kr', entropy := (sealPeerWith sk peer value ctx.entropy).2 }, events)
      ∧ kr'.HoldsBox h sk := by
  refine ⟨(ctx.keys.sealFresh h peer (Wire.encode value) ctx.entropy).2.1, ?_,
    KeyRing.holdsBox_sealFresh hh peer (Wire.encode value) ctx.entropy⟩
  have hspec := KeyRing.sealFresh_of_holds hh peer (Wire.encode value) ctx.entropy
  have h1 := congrArg Prod.fst hspec
  have h2 := congrArg Prod.snd hspec
  dsimp only at h1 h2
  change ((((ctx.keys.sealFresh h peer (Wire.encode value) ctx.entropy).1.map
      fun (n, c) => (n, Sealed.mk c)), s), w,
    { ctx with
        keys := (ctx.keys.sealFresh h peer (Wire.encode value) ctx.entropy).2.1
        entropy := (ctx.keys.sealFresh h peer (Wire.encode value) ctx.entropy).2.2 }, events) = _
  rw [h1, h2]
  simp only [sealPeerWith, SharedKey.sealFresh]
  cases sk.shared peer <;> rfl

/-- `CookieJar.make` agrees with `CookieJar.makeWith` under `Program.run`, leaving
state, lower state, key ring, and events unchanged. -/
theorem cookieJar_make_run
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    (jar : CookieJar σ) (identity : PublicKey β .identity) (nodeId : PublicKey β .node)
    (s : st) (w : ω) (ctx : StepCtx β σ) (events : Array ε) :
    Program.run lower ((jar.make identity nodeId : Handler β σ below ε st _) s) w ctx events =
      (((jar.makeWith ctx.clock.now identity nodeId ctx.entropy).1, s), w,
        { ctx with entropy := (jar.makeWith ctx.clock.now identity nodeId ctx.entropy).2 },
        events) := rfl

/-- `CookieJar.answer` agrees with `CookieJar.answerWith` under `Program.run`,
preserving `HoldsBox` on `nodeHandle`, matching the returned entropy, and
leaving state, lower state, and events unchanged. -/
theorem cookieJar_answer_run
    [Std.TransOrd (CacheKey β)] [Std.LawfulEqOrd (CacheKey β)]
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    (jar : CookieJar σ) {nodeHandle : BoxHandle .node} {dhtSecret : SecretKey σ .node}
    (selfIdentity : PublicKey β .identity) (request : CookieRequest β)
    (s : st) (w : ω) (ctx : StepCtx β σ) (events : Array ε)
    (hh : ctx.keys.HoldsBox nodeHandle dhtSecret) :
    let out := jar.answerWith ctx.clock.now dhtSecret selfIdentity request ctx.entropy
    ∃ kr',
      Program.run lower ((jar.answer nodeHandle selfIdentity request : Handler β σ below ε st _) s)
          w ctx events =
        ((out.1, s), w, { ctx with keys := kr', entropy := out.2 }, events)
      ∧ kr'.HoldsBox nodeHandle dhtSecret := by
  intro out
  dsimp only [out]
  rw [answerWith_eq]
  unfold CookieJar.answer CookieJar.answerM
  by_cases hsz : (WireBytes.size request.payload.cipher != cookieRequestCipherSize) = true
  · exact ⟨ctx.keys, by simp [hsz]; rfl, hh⟩
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
    rw [handler_run_bind]
    obtain ⟨kr1, hop1, hh1⟩ :=
      handler_run_keyOpen lower request.sender request.nonce request.payload s w ctx events hh
    rw [hop1]
    dsimp only [BoxRole.toKeyRole]
    cases openPeerWith dhtSecret request.sender request.nonce request.payload with
    | none => exact ⟨kr1, rfl, hh1⟩
    | some query =>
      dsimp only
      by_cases hself : (query.identity == selfIdentity) = true
      · exact ⟨kr1, by simp [hself]; rfl, hh1⟩
      · simp only [hself, Bool.false_eq_true, ↓reduceIte]
        rw [handler_run_bind, cookieJar_make_run]
        dsimp only
        cases hmk : jar.makeWith ctx.clock.now query.identity request.sender ctx.entropy with
        | mk c? e1 =>
          cases c? with
          | none => exact ⟨kr1, rfl, hh1⟩
          | some cookie =>
            dsimp only
            rw [handler_run_bind]
            obtain ⟨kr2, hseal2, hh2⟩ :=
              handler_run_keySeal lower request.sender (CookieResponseContents.mk cookie query.echo)
                s w { ctx with keys := kr1, entropy := e1 } events hh1
            rw [hseal2]
            dsimp only [BoxRole.toKeyRole]
            cases sealPeerWith dhtSecret request.sender (CookieResponseContents.mk cookie query.echo) e1 with
            | mk s? e2 =>
              cases s? with
              | none => exact ⟨kr2, rfl, hh2⟩
              | some p => cases p; exact ⟨kr2, rfl, hh2⟩

/-- `makeHandshake` agrees with `makeHandshakeWith` under `Program.run`, preserving
`HoldsBox` on `idHandle`, matching the returned entropy, and leaving state,
lower state, and events unchanged. -/
theorem makeHandshake_run
    [Std.TransOrd (CacheKey β)] [Std.LawfulEqOrd (CacheKey β)]
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    (jar : CookieJar σ) {idHandle : BoxHandle .identity} {identity : SecretKey σ .identity}
    {selfIdentity : PublicKey β .identity}
    (cookie : Cookie β) (baseNonce : Nonce β) (sessionKey : PublicKey β .session)
    (peer : PublicKey β .identity) (peerNodeId : PublicKey β .node)
    (s : st) (w : ω) (ctx : StepCtx β σ) (events : Array ε)
    (hh : ctx.keys.HoldsBox idHandle identity)
    (hself : selfIdentity = identity.publicKey) :
    let out := makeHandshakeWith jar ctx.clock.now identity cookie baseNonce sessionKey
      peer peerNodeId ctx.entropy
    ∃ kr',
      Program.run lower ((makeHandshake jar idHandle selfIdentity cookie baseNonce sessionKey
          peer peerNodeId : Handler β σ below ε st _) s) w ctx events =
        ((out.1, s), w, { ctx with keys := kr', entropy := out.2 }, events)
      ∧ kr'.HoldsBox idHandle identity := by
  subst hself
  intro out
  dsimp only [out]
  rw [makeHandshakeWith_eq]
  unfold makeHandshake makeHandshakeM
  by_cases hg : (jar.isOurs cookie || peer == identity.publicKey) = true
  · exact ⟨ctx.keys, by simp [hg]; rfl, hh⟩
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    rw [handler_run_bind, cookieJar_make_run]
    dsimp only
    cases hmk : jar.makeWith ctx.clock.now peer peerNodeId ctx.entropy with
    | mk r? e1 =>
      cases r? with
      | none => exact ⟨ctx.keys, rfl, hh⟩
      | some reply =>
        dsimp only
        rw [handler_run_bind]
        let body : HandshakeContents β :=
          ⟨baseNonce, sessionKey, sha512 cookie.bytes.data, reply⟩
        obtain ⟨kr1, hseal1, hh1⟩ :=
          handler_run_keySeal lower peer body s w { ctx with entropy := e1 } events hh
        rw [hseal1]
        dsimp only [body, BoxRole.toKeyRole]
        cases sealPeerWith identity peer
            (HandshakeContents.mk baseNonce sessionKey (sha512 cookie.bytes.data) reply) e1 with
        | mk s? e2 =>
          cases s? with
          | none => exact ⟨kr1, rfl, hh1⟩
          | some p => cases p; exact ⟨kr1, rfl, hh1⟩

/-- `openHandshake` agrees with `openHandshakeWith` under `Program.run`, preserving
`HoldsBox` on `idHandle` and leaving state, lower state, entropy, and events
unchanged. -/
theorem openHandshake_run
    [Std.TransOrd (CacheKey β)] [Std.LawfulEqOrd (CacheKey β)]
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    (jar : CookieJar σ) {idHandle : BoxHandle .identity} {identity : SecretKey σ .identity}
    {selfIdentity : PublicKey β .identity} (handshake : Handshake β)
    (s : st) (w : ω) (ctx : StepCtx β σ) (events : Array ε)
    (hh : ctx.keys.HoldsBox idHandle identity)
    (hself : selfIdentity = identity.publicKey) :
    ∃ kr',
      Program.run lower ((openHandshake jar idHandle selfIdentity handshake :
          Handler β σ below ε st _) s) w ctx events =
        ((openHandshakeWith jar identity ctx.clock.now handshake, s), w,
          { ctx with keys := kr' }, events)
      ∧ kr'.HoldsBox idHandle identity := by
  subst hself
  rw [openHandshakeWith_eq]
  unfold openHandshake
  rw [handler_run_bind, handler_run_now]
  dsimp only
  unfold openHandshakeM
  by_cases hsz : (WireBytes.size handshake.payload.cipher != handshakeCipherSize) = true
  · exact ⟨ctx.keys, by simp [hsz]; rfl, hh⟩
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
    cases jar.open ctx.clock.now handshake.cookie with
    | none => exact ⟨ctx.keys, rfl, hh⟩
    | some pd =>
      rcases pd with ⟨peer, nodeId⟩
      dsimp only
      by_cases hpk : (peer == identity.publicKey) = true
      · exact ⟨ctx.keys, by simp [hpk]; rfl, hh⟩
      · simp only [hpk, Bool.false_eq_true, ↓reduceIte]
        rw [handler_run_bind]
        obtain ⟨kr1, hop1, hh1⟩ :=
          handler_run_keyOpen lower peer handshake.nonce handshake.payload s w ctx events hh
        rw [hop1]
        dsimp only [openPeerWith, BoxRole.toKeyRole]
        cases (identity.shared peer).bind (fun sh => handshake.payload.open sh handshake.nonce) with
        | none => exact ⟨kr1, rfl, hh1⟩
        | some _ => exact ⟨kr1, rfl, hh1⟩

/-- Monadic `makeHandshake` rejects handshakes addressed to `selfIdentity`. -/
theorem makeHandshake_rejects_self
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    (jar : CookieJar σ) (idHandle : BoxHandle .identity)
    (selfIdentity : PublicKey β .identity) (cookie : Cookie β) (baseNonce : Nonce β)
    (sessPk : PublicKey β .session) (peerDht : PublicKey β .node)
    (s : st) (w : ω) (ctx : StepCtx β σ) (events : Array ε) :
    (Program.run lower ((makeHandshake jar idHandle selfIdentity cookie baseNonce sessPk
        selfIdentity peerDht : Handler β σ below ε st _) s) w ctx events).1.1 = none := by
  unfold makeHandshake makeHandshakeM
  simp; rfl

/-- Monadic `CookieJar.answer` rejects any cookie request claiming
`selfIdentity`. -/
theorem answer_rejects_self
    [Std.TransOrd (CacheKey β)] [Std.LawfulEqOrd (CacheKey β)]
    (lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ)
    (jar : CookieJar σ) {nodeHandle : BoxHandle .node} {dhtSecret : SecretKey σ .node}
    (selfIdentity : PublicKey β .identity) (request : CookieRequest β)
    (s : st) (w : ω) (ctx : StepCtx β σ) (events : Array ε)
    (hh : ctx.keys.HoldsBox nodeHandle dhtSecret)
    {shared : SharedKey σ} {query : CookieRequestContents β}
    (hsh : dhtSecret.shared request.sender = some shared)
    (hopen : request.payload.open shared request.nonce = some query)
    (hself : query.identity = selfIdentity) :
    (Program.run lower ((jar.answer nodeHandle selfIdentity request : Handler β σ below ε st _) s)
        w ctx events).1.1 = none := by
  obtain ⟨_, hrun, _⟩ := cookieJar_answer_run lower jar selfIdentity request s w ctx events hh
  rw [hrun]
  exact answerWith_rejects_self jar ctx.clock.now dhtSecret selfIdentity request ctx.entropy
    hsh hopen hself

end HandlerEquiv

section LiftedSymbolic

variable {ω : Type} {below : Interface} {ε st : Type}

/-- Single-call stage 1 handshake authenticity lifted to the monadic
`openHandshake` handler on `SymBytes` (no extra `Ord` assumptions). -/
theorem handshake_authenticity_run {K : Knowledge}
    {idA idB : SymKey} {jarB : CookieJar SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    (hnoA : ¬ DerivesKey K idA)
    (hnoB : ¬ DerivesKey K idB)
    (hnoDhInit : ¬ K.keys (SymKey.mkDh idA idB))
    (hnoCk : ¬ DerivesKey K jarB.key.secret)
    (hinit : ∀ m, K.msgs m →
      ListOk (HandshakePolicy idA idB jarB.key.secret IssuedCookieB SentA SentB) m)
    (hB_no_self : ∀ c bn sp rc, SentB c bn sp rc →
      ¬ IsCookieOfFor jarB.key.secret (SecretKey.publicKey ⟨idA⟩) c)
    {lower : {δ : Type} → below.Op δ → ω → StepCtx SymBytes SymKey →
      δ × ω × StepCtx SymBytes SymKey}
    {idHandle : BoxHandle .identity} {selfIdentity : PublicKey SymBytes .identity}
    {s : st} {w : ω} {ctx : StepCtx SymBytes SymKey} {events : Array ε}
    (hh : ctx.keys.HoldsBox idHandle ⟨idB⟩)
    (hself : selfIdentity = SecretKey.publicKey ⟨idB⟩)
    {hs : Handshake SymBytes} {opened : Opened SymBytes}
    (hderCk : Derives K hs.cookie.bytes.data)
    (hderCt : Derives K hs.payload.cipher)
    (hopen : (Program.run lower ((openHandshake jarB idHandle selfIdentity hs :
        Handler SymBytes SymKey below ε st _) s) w ctx events).1.1 = some opened)
    (hpeer : opened.identity = SecretKey.publicKey ⟨idA⟩) :
    idA ≠ idB
    ∧ IsCookieOfFor jarB.key.secret (SecretKey.publicKey ⟨idA⟩) hs.cookie
    ∧ (∃ p, IssuedCookieB (WireBytes.slice hs.cookie.bytes.data 0 24) p)
    ∧ SentA hs.cookie opened.baseNonce opened.sessionKey opened.cookie := by
  obtain ⟨_, hrun, _⟩ := openHandshake_run lower jarB hs s w ctx events hh hself
  rw [hrun] at hopen
  exact handshake_authenticity hnoA hnoB hnoDhInit hnoCk hinit hB_no_self
    hderCk hderCt hopen hpeer

/-- Single-call stage 1 wire-level handshake authenticity lifted to the monadic
`openHandshake` handler on `SymBytes` (no extra `Ord` assumptions). -/
theorem handshake_authenticity_from_wire_run {K : Knowledge}
    {idA idB : SymKey} {jarB : CookieJar SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    (hnoA : ¬ DerivesKey K idA)
    (hnoB : ¬ DerivesKey K idB)
    (hnoDhInit : ¬ K.keys (SymKey.mkDh idA idB))
    (hnoCk : ¬ DerivesKey K jarB.key.secret)
    (hinit : ∀ m, K.msgs m →
      ListOk (HandshakePolicy idA idB jarB.key.secret IssuedCookieB SentA SentB) m)
    (hB_no_self : ∀ c bn sp rc, SentB c bn sp rc →
      ¬ IsCookieOfFor jarB.key.secret (SecretKey.publicKey ⟨idA⟩) c)
    {lower : {δ : Type} → below.Op δ → ω → StepCtx SymBytes SymKey →
      δ × ω × StepCtx SymBytes SymKey}
    {idHandle : BoxHandle .identity} {selfIdentity : PublicKey SymBytes .identity}
    {s : st} {w : ω} {ctx : StepCtx SymBytes SymKey} {events : Array ε}
    (hh : ctx.keys.HoldsBox idHandle ⟨idB⟩)
    (hself : selfIdentity = SecretKey.publicKey ⟨idB⟩)
    {wire : SymBytes} {hs : Handshake SymBytes} {opened : Opened SymBytes}
    (hder : Derives K wire)
    (hdec : Wire.decode (β := SymBytes) wire = some (SessionPacket.handshake hs))
    (hopen : (Program.run lower ((openHandshake jarB idHandle selfIdentity hs :
        Handler SymBytes SymKey below ε st _) s) w ctx events).1.1 = some opened)
    (hpeer : opened.identity = SecretKey.publicKey ⟨idA⟩) :
    SentA hs.cookie opened.baseNonce opened.sessionKey opened.cookie := by
  obtain ⟨_, hrun, _⟩ := openHandshake_run lower jarB hs s w ctx events hh hself
  rw [hrun] at hopen
  exact handshake_authenticity_from_wire hnoA hnoB hnoDhInit hnoCk hinit hB_no_self
    hder hdec hopen hpeer

/-- Monadic `makeHandshake` rejects every cookie sealed under `jar.key`. -/
theorem makeHandshake_not_own_cookie
    {lower : {δ : Type} → below.Op δ → ω → StepCtx SymBytes SymKey →
      δ × ω × StepCtx SymBytes SymKey}
    {jar : CookieJar SymKey} {idHandle : BoxHandle .identity}
    {selfIdentity : PublicKey SymBytes .identity}
    {cookie : Cookie SymBytes} {baseNonce : Nonce SymBytes}
    {sessPk : PublicKey SymBytes .session} {peer : PublicKey SymBytes .identity}
    {peerDht : PublicKey SymBytes .node}
    {s : st} {w : ω} {ctx : StepCtx SymBytes SymKey} {events : Array ε}
    {hs : Handshake SymBytes}
    (h : (Program.run lower ((makeHandshake jar idHandle selfIdentity cookie baseNonce sessPk
        peer peerDht : Handler SymBytes SymKey below ε st _) s) w ctx events).1.1 = some hs) :
    ¬ IsCookieOf jar.key.secret cookie := by
  rintro ⟨p, hp⟩
  have hown : jar.isOurs cookie = true := by
    simp [CookieJar.isOurs, sym_cookie_split, SharedKey.openRaw, Primitives.open, hp]
  unfold makeHandshake makeHandshakeM at h
  simp [hown, pure, StateT.pure, Program.run, Program.done] at h

/-- Monadic `makeHandshake` preserves `HandshakePolicy` on `SymBytes` (no extra
`Ord` assumptions). -/
theorem makeHandshake_preserves_policy_run
    {idA idB cookieKeyB : SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    {lower : {δ : Type} → below.Op δ → ω → StepCtx SymBytes SymKey →
      δ × ω × StepCtx SymBytes SymKey}
    {jar : CookieJar SymKey} {idHandle : BoxHandle .identity}
    {sender : SecretKey SymKey .identity} {selfIdentity : PublicKey SymBytes .identity}
    {cookie : Cookie SymBytes} {baseNonce : Nonce SymBytes}
    {sessPk : PublicKey SymBytes .session} {peer : PublicKey SymBytes .identity}
    {peerDht : PublicKey SymBytes .node}
    {s : st} {w : ω} {ctx : StepCtx SymBytes SymKey} {events : Array ε}
    {hs : Handshake SymBytes}
    (hh : ctx.keys.HoldsBox idHandle sender)
    (hself : selfIdentity = sender.publicKey)
    (hmk : (Program.run lower ((makeHandshake jar idHandle selfIdentity cookie baseNonce sessPk
        peer peerDht : Handler SymBytes SymKey below ε st _) s) w ctx events).1.1 = some hs)
    (hckOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      cookie.bytes.data)
    (hbnOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      baseNonce.bytes.data)
    (hspOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      sessPk.bytes.data)
    (hpeerOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      peer.bytes.data)
    (hpeerDhtOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      peerDht.bytes.data)
    (hdhNeCk : ∀ peerSk, SymKey.mkDh sender.secret peerSk ≠ cookieKeyB)
    (hissue : jar.key.secret = cookieKeyB →
      IssuedCookieB ctx.entropy.nonce.1.bytes.data
        (Wire.encode (β := SymBytes)
          (⟨ctx.clock.now.toSeconds.toUInt64, peer, peerDht⟩ : CookieContents SymBytes)))
    (hsent : ∀ reply : Cookie SymBytes,
      (jar.makeWith ctx.clock.now peer peerDht ctx.entropy).1 = some reply →
      (∃ peerSk, peer.bytes.data = ofAtom (.pub peerSk)
        ∧ SymKey.mkDh sender.secret peerSk = SymKey.mkDh idA idB) →
      SentA cookie baseNonce sessPk reply ∨ SentB cookie baseNonce sessPk reply) :
    let P := HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB
    ListOk P hs.cookie.bytes.data
    ∧ ListOk P hs.nonce.bytes.data
    ∧ ListOk P hs.payload.cipher
    ∧ ListOk P (Wire.encode (β := SymBytes) (SessionPacket.handshake hs)) := by
  obtain ⟨_, hrun, _⟩ :=
    makeHandshake_run lower jar cookie baseNonce sessPk peer peerDht s w ctx events hh hself
  rw [hrun] at hmk
  exact makeHandshakeWith_preserves_policy hmk hckOk hbnOk hspOk hpeerOk hpeerDhtOk
    hdhNeCk hissue hsent

/-- Monadic `CookieJar.answer` rejects a reflected `CookieRequest` claiming
`pub idB` on `SymBytes` (no extra `Ord` assumptions). -/
theorem answer_rejects_reflected_request
    (lower : {δ : Type} → below.Op δ → ω → StepCtx SymBytes SymKey →
      δ × ω × StepCtx SymBytes SymKey)
    (jarB : CookieJar SymKey) {nodeHandle : BoxHandle .node}
    (idB dhtA dhtB : SymKey) (echoB : UInt64) (eReq : Entropy SymBytes SymKey)
    (s : st) (w : ω) (ctx : StepCtx SymBytes SymKey) (events : Array ε)
    (hh : ctx.keys.HoldsBox nodeHandle ⟨dhtB⟩) :
    let pubIdB : PublicKey SymBytes .identity := SecretKey.publicKey ⟨idB⟩
    let pubDhtA : PublicKey SymBytes .node := SecretKey.publicKey ⟨dhtA⟩
    let (nReq, sealed, _) :=
      (SharedKey.mk (SymKey.mkDh dhtB dhtA)).sealFresh (CookieRequestContents.mk pubIdB echoB) eReq
    let reflected : CookieRequest SymBytes := ⟨pubDhtA, nReq, sealed⟩
    (Program.run lower ((jarB.answer nodeHandle pubIdB reflected :
        Handler SymBytes SymKey below ε st _) s) w ctx events).1.1 = none := by
  intro pubIdB pubDhtA
  apply answer_rejects_self lower jarB pubIdB _ s w ctx events hh
    (shared := ⟨SymKey.mkDh dhtB dhtA⟩) (query := ⟨pubIdB, echoB⟩)
  · exact sym_shared_pub dhtB dhtA
  · exact (sym_sealed_open_seal (SymKey.mkDh dhtB dhtA) eReq.nonce.1
      (Wire.encode (CookieRequestContents.mk pubIdB echoB))).trans (sym_cookieQuery_roundtrip _)
  · rfl

/-- Monadic `Session.makeCookieRequest` preserves `HandshakePolicy` on `SymBytes`. This covers the
questions of an established session as well. -/
theorem makeCookieRequest_preserves_policy_run
    {idA idB cookieKeyB : SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    {lower : {δ : Type} → below.Op δ → ω → StepCtx SymBytes SymKey →
      δ × ω × StepCtx SymBytes SymKey}
    {nodeHandle : BoxHandle .node} {dhtSecret : SecretKey SymKey .node}
    {selfNode peerNode : PublicKey SymBytes .node} {selfId : PublicKey SymBytes .identity}
    {echo : UInt64} {s : st} {w : ω} {ctx : StepCtx SymBytes SymKey} {events : Array ε}
    {req : CookieRequest SymBytes}
    (hh : ctx.keys.HoldsBox nodeHandle dhtSecret)
    (hrun : (Program.run lower
        ((Session.makeCookieRequest nodeHandle selfNode selfId peerNode echo :
          Handler SymBytes SymKey below ε st _) s) w ctx events).1.1 = some req)
    (hselfNode : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      selfNode.bytes.data)
    (hselfId : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      selfId.bytes.data)
    (hdhtNeCk : ∀ peerSk, SymKey.mkDh dhtSecret.secret peerSk ≠ cookieKeyB) :
    let P := HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB
    ListOk P req.nonce.bytes.data
    ∧ ListOk P req.payload.cipher
    ∧ ListOk P (Wire.encode (β := SymBytes) (SessionPacket.cookieRequest req)) := by
  unfold Session.makeCookieRequest at hrun
  rw [handler_run_bind] at hrun
  obtain ⟨kr1, hseal1, _⟩ :=
    handler_run_keySeal lower peerNode (CookieRequestContents.mk selfId echo) s w ctx events hh
  rw [hseal1] at hrun
  dsimp only [BoxRole.toKeyRole] at hrun
  cases hs : (sealPeerWith dhtSecret peerNode (CookieRequestContents.mk selfId echo)
      ctx.entropy).1 with
  | none =>
    simp only [hs] at hrun
    cases hrun
  | some np =>
    rcases np with ⟨nonce, payload⟩
    simp only [hs] at hrun
    change some _ = some req at hrun
    cases hrun
    exact cookieRequest_preserves_policy hs hselfNode hselfId hdhtNeCk

/-- Monadic `Session.startOutgoing` preserves `HandshakePolicy` on `SymBytes`
when no DH key derived from `dhtSecret` equals `cookieKeyB`. -/
theorem startOutgoing_preserves_policy_run
    {idA idB cookieKeyB : SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    {lower : {δ : Type} → below.Op δ → ω → StepCtx SymBytes SymKey →
      δ × ω × StepCtx SymBytes SymKey}
    {nodeHandle : BoxHandle .node} {dhtSecret : SecretKey SymKey .node}
    {selfNode peerNode : PublicKey SymBytes .node} {selfId : PublicKey SymBytes .identity}
    {s : st} {w : ω} {ctx : StepCtx SymBytes SymKey} {events : Array ε}
    {req : Requesting SymBytes SymKey}
    (hh : ctx.keys.HoldsBox nodeHandle dhtSecret)
    (hrun : (Program.run lower ((Session.startOutgoing nodeHandle selfNode selfId peerNode :
        Handler SymBytes SymKey below ε st _) s) w ctx events).1.1 = some req)
    (hselfNode : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      selfNode.bytes.data)
    (hselfId : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      selfId.bytes.data)
    (hdhtNeCk : ∀ peerSk, SymKey.mkDh dhtSecret.secret peerSk ≠ cookieKeyB) :
    let P := HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB
    ListOk P req.pending.packet.nonce.bytes.data
    ∧ ListOk P req.pending.packet.payload.cipher
    ∧ ListOk P (Wire.encode (β := SymBytes)
        (SessionPacket.cookieRequest req.pending.packet)) := by
  unfold Session.startOutgoing at hrun
  rw [handler_run_bind, handler_run_randSecret] at hrun
  dsimp only at hrun
  rw [handler_run_bind, handler_run_randNonceSeed] at hrun
  dsimp only at hrun
  rw [handler_run_bind, handler_run_randU64] at hrun
  dsimp only at hrun
  rw [handler_run_bind] at hrun
  split at hrun
  rename_i packet s' w' ctx' events' hmade
  cases packet with
  | none =>
    change none = some req at hrun
    cases hrun
  | some packet =>
    change some _ = some req at hrun
    cases hrun
    exact makeCookieRequest_preserves_policy_run
      (ctx := { ctx with entropy := ctx.entropy.secretKey.2.nonceSeed.2.u64.2 })
      hh (congrArg (·.1.1) hmade) hselfNode hselfId hdhtNeCk

/-- Monadic `Session.onHandshakeUnconfirmedReply` either leaves `u` unchanged
when `rekeyed = false`, or rebuilds a classic pending handshake that preserves
`HandshakePolicy` when `rekeyed = true`. -/
theorem onHandshakeUnconfirmedReply_preserves_policy_run
    {idA idB cookieKeyB : SymKey}
    {IssuedCookieB : SymBytes → SymBytes → Prop}
    {SentA SentB : Cookie SymBytes → Nonce SymBytes → PublicKey SymBytes .session →
      Cookie SymBytes → Prop}
    {lower : {δ : Type} → below.Op δ → ω → StepCtx SymBytes SymKey →
      δ × ω × StepCtx SymBytes SymKey}
    {u u'' : Unconfirmed SymBytes SymKey} {c : ClassicUnconfirmed SymBytes SymKey}
    {rekeyed : Bool} {jar : CookieJar SymKey} {idHandle : BoxHandle .identity}
    {sender : SecretKey SymKey .identity} {selfId : PublicKey SymBytes .identity}
    {opened : Opened SymBytes}
    {s : st} {w : ω} {ctx : StepCtx SymBytes SymKey} {events : Array ε}
    (hkind : u.kind = .classic c)
    (hh : ctx.keys.HoldsBox idHandle sender)
    (hself : selfId = sender.publicKey)
    (hrun : (Program.run lower ((Session.onHandshakeUnconfirmedReply u jar idHandle selfId opened :
        Handler SymBytes SymKey below ε st _) s) w ctx events).1.1 = some (u'', rekeyed))
    (hckOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      opened.cookie.bytes.data)
    (hbnOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      c.baseNonce.bytes.data)
    (hspOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      c.sessionPub.bytes.data)
    (hpeerOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      opened.identity.bytes.data)
    (hpeerDhtOk : ListOk (HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB)
      opened.nodeId.bytes.data)
    (hdhNeCk : ∀ peerSk, SymKey.mkDh sender.secret peerSk ≠ cookieKeyB)
    (hissue : jar.key.secret = cookieKeyB →
      IssuedCookieB ctx.entropy.nonce.1.bytes.data
        (Wire.encode (β := SymBytes)
          (⟨ctx.clock.now.toSeconds.toUInt64, opened.identity, opened.nodeId⟩ :
            CookieContents SymBytes)))
    (hsent : ∀ reply : Cookie SymBytes,
      (jar.makeWith ctx.clock.now opened.identity opened.nodeId ctx.entropy).1 = some reply →
      (∃ peerSk, opened.identity.bytes.data = ofAtom (.pub peerSk)
        ∧ SymKey.mkDh sender.secret peerSk = SymKey.mkDh idA idB) →
      SentA opened.cookie c.baseNonce c.sessionPub reply
        ∨ SentB opened.cookie c.baseNonce c.sessionPub reply) :
    let P := HandshakePolicy idA idB cookieKeyB IssuedCookieB SentA SentB
    (rekeyed = false ∧ u'' = u)
    ∨ (rekeyed = true ∧ ∃ c' : ClassicUnconfirmed SymBytes SymKey,
        u''.kind = .classic c'
        ∧ ListOk P c'.pending.packet.cookie.bytes.data
        ∧ ListOk P c'.pending.packet.nonce.bytes.data
        ∧ ListOk P c'.pending.packet.payload.cipher
        ∧ ListOk P (Wire.encode (β := SymBytes)
            (SessionPacket.handshake c'.pending.packet))) := by
  unfold Session.onHandshakeUnconfirmedReply at hrun
  cases hon : Session.onHandshakeUnconfirmed u jar opened with
  | none =>
    simp only [hon] at hrun
    cases hrun
  | some ur =>
    rcases ur with ⟨u', rk⟩
    simp only [hon] at hrun
    unfold Session.onHandshakeUnconfirmed at hon
    rw [hkind] at hon
    cases hch : u.channel with
    | noise _ _ => simp [hch] at hon
    | classic cs cr =>
      simp only [hch] at hon
      split at hon
      · cases hon
      split at hon
      · cases hon
        change some (u, false) = some (u'', rekeyed) at hrun
        cases hrun
        exact .inl ⟨rfl, rfl⟩
      · cases hsh : c.sessionSecret.shared opened.sessionKey with
        | none => simp [hsh] at hon
        | some shared =>
          simp only [hsh, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hon
          rcases hon with ⟨rfl, rfl⟩
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
          rw [handler_run_bind] at hrun
          obtain ⟨kr1, hmkRun, _⟩ :=
            makeHandshake_run lower jar opened.cookie c.baseNonce c.sessionPub
              opened.identity opened.nodeId s w ctx events hh hself
          rw [hmkRun] at hrun
          dsimp only at hrun
          cases hmk : (makeHandshakeWith jar ctx.clock.now sender opened.cookie c.baseNonce
              c.sessionPub opened.identity opened.nodeId ctx.entropy).1 with
          | none =>
            simp only [hmk] at hrun
            cases hrun
          | some hs =>
            simp only [hmk] at hrun
            change some _ = some (u'', rekeyed) at hrun
            cases hrun
            exact .inr ⟨rfl, _, rfl, makeHandshakeWith_preserves_policy hmk hckOk hbnOk hspOk
              hpeerOk hpeerDhtOk hdhNeCk hissue hsent⟩

end LiftedSymbolic

/-! ### (e) `Channel` and `Session` invariants -/

section SessionTheorems

variable {β σ : Type} [WireBytes β]

/-- Raw nonce and ciphertext produced by sealing `plain` with the active sender
of `ch`. -/
def channelSealRaw [Primitives β σ] (ch : Channel β σ) (plain : β) : Nonce β × β :=
  match ch with
  | .classic s _ =>
    let (n, c, _) := s.sealRaw plain
    (n, c)
  | .noise s _ =>
    let (n, c, _) := s.sealRaw plain
    (n, c)

theorem channelSealRaw_nonce [Primitives β σ] (ch : Channel β σ) (plain : β) :
    (channelSealRaw ch plain).1 = ch.nextNonce := by
  cases ch with
  | classic s _ => exact (counterSender_sealRaw_step s plain).1
  | noise s _ => exact (noiseSender_sealRaw_step s plain).1

/-- Rekeying a `Channel` preserves the outgoing nonce counter for both classic
and Noise channels. -/
theorem channel_rekey_next (ch : Channel β σ) (shared : SharedKey σ) (peerBase : Nonce β) :
    (ch.rekey shared peerBase).nextNonce = ch.nextNonce := by
  cases ch with
  | classic s _ => exact counterSender_rekey_next s shared
  | noise _ _ => rfl

theorem channel_rekey_noise (s : NoiseSender β σ) (r : NoiseReceiver β σ)
    (shared : SharedKey σ) (peerBase : Nonce β) :
    (Channel.noise s r).rekey shared peerBase = .noise s r := rfl

/-- Every successful `Channel.seal` uses `ch.nextNonce` as the sealing nonce,
advances the outgoing nonce counter by 1, and leaves the receiver unchanged. -/
theorem channel_seal_step [Primitives β σ]
    {ch ch' : Channel β σ} {received number : UInt32} {kind : UInt8} {payload : β}
    {pkt : CryptoData β}
    (h : ch.seal received number kind payload = some (pkt, ch')) :
    ch'.nextNonce = ch.nextNonce.add 1
    ∧ pkt.nonceTail = ch.nextNonce.tail
    ∧ ch'.recvBase = ch.recvBase
    ∧ ch'.handshake = ch.handshake
    ∧ (match ch, ch' with
        | .classic _ r, .classic _ r' => r' = r
        | .noise _ r, .noise _ r' => r' = r
        | _, _ => False)
    ∧ ∃ plain : β,
        (channelSealRaw ch plain).1 = ch.nextNonce
        ∧ (channelSealRaw ch plain).2 = pkt.cipher := by
  unfold Channel.seal at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  cases ch with
  | classic sender receiver =>
    dsimp only [CounterSender.sealWire] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩
  | noise sender receiver =>
    dsimp only [NoiseSender.sealWire] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩

theorem channel_seal_next [Primitives β σ]
    {ch ch' : Channel β σ} {received number : UInt32} {kind : UInt8} {payload : β}
    {pkt : CryptoData β}
    (h : ch.seal received number kind payload = some (pkt, ch')) :
    ch'.nextNonce = ch.nextNonce.add 1 :=
  (channel_seal_step h).1

theorem channel_seal_nonce [Primitives β σ]
    {ch ch' : Channel β σ} {received number : UInt32} {kind : UInt8} {payload : β}
    {pkt : CryptoData β}
    (h : ch.seal received number kind payload = some (pkt, ch')) :
    pkt.nonceTail = ch.nextNonce.tail :=
  (channel_seal_step h).2.1

theorem channel_seal_next_of_add [Primitives β σ] [LawfulPrimitives β σ]
    {ch ch' : Channel β σ} {received number : UInt32} {kind : UInt8} {payload : β}
    {pkt : CryptoData β} {base : Nonce β} {k : Nat}
    (hch : ch.nextNonce = base.add k)
    (h : ch.seal received number kind payload = some (pkt, ch')) :
    ch'.nextNonce = base.add (k + 1) := by
  rw [channel_seal_next h, hch, nonce_add_add]

/-- Two `Channel.seal` calls with offsets `k1 < k2 < nonceMod` from one base
nonce use distinct full nonces on both classic and Noise channels. -/
theorem channel_no_nonce_reuse [Primitives β σ] [LawfulPrimitives β σ]
    {ch1 ch1' ch2 ch2' : Channel β σ}
    {r1 n1 r2 n2 : UInt32} {kd1 kd2 : UInt8} {pl1 pl2 : β}
    {pkt1 pkt2 : CryptoData β} {base : Nonce β} {k1 k2 : Nat}
    (h1 : ch1.nextNonce = base.add k1)
    (h2 : ch2.nextNonce = base.add k2)
    (hlt : k1 < k2) (hbound : k2 < nonceMod)
    (hs1 : ch1.seal r1 n1 kd1 pl1 = some (pkt1, ch1'))
    (hs2 : ch2.seal r2 n2 kd2 pl2 = some (pkt2, ch2')) :
    ∃ p1 p2 : β,
      (channelSealRaw ch1 p1).2 = pkt1.cipher
      ∧ (channelSealRaw ch2 p2).2 = pkt2.cipher
      ∧ (channelSealRaw ch1 p1).1 ≠ (channelSealRaw ch2 p2).1 := by
  obtain ⟨_, _, _, _, _, p1, hn1, hp1⟩ := channel_seal_step hs1
  obtain ⟨_, _, _, _, _, p2, hn2, hp2⟩ := channel_seal_step hs2
  refine ⟨p1, p2, hp1, hp2, ?_⟩
  rw [hn1, hn2, h1, h2]
  exact nonce_add_ne_of_lt base hlt hbound

/-- Two `Channel.seal` calls on Noise channels with offsets
`k1 < k2 < nonceMod` from one base nonce use distinct full nonces. -/
theorem channel_noise_no_nonce_reuse [Primitives β σ] [LawfulPrimitives β σ]
    {s1 s2 : NoiseSender β σ} {recv1 recv2 : NoiseReceiver β σ}
    {ch1' ch2' : Channel β σ}
    {r1 n1 r2 n2 : UInt32} {kd1 kd2 : UInt8} {pl1 pl2 : β}
    {pkt1 pkt2 : CryptoData β} {base : Nonce β} {k1 k2 : Nat}
    (h1 : s1.next = base.add k1)
    (h2 : s2.next = base.add k2)
    (hlt : k1 < k2) (hbound : k2 < nonceMod)
    (hs1 : (Channel.noise s1 recv1).seal r1 n1 kd1 pl1 = some (pkt1, ch1'))
    (hs2 : (Channel.noise s2 recv2).seal r2 n2 kd2 pl2 = some (pkt2, ch2')) :
    ∃ p1 p2 : β,
      (s1.sealRaw p1).2.1 = pkt1.cipher
      ∧ (s2.sealRaw p2).2.1 = pkt2.cipher
      ∧ (s1.sealRaw p1).1 ≠ (s2.sealRaw p2).1 := by
  obtain ⟨_, _, _, _, _, p1, _, hp1⟩ := channel_seal_step hs1
  obtain ⟨_, _, _, _, _, p2, _, hp2⟩ := channel_seal_step hs2
  exact ⟨p1, p2, hp1, hp2, noiseSender_no_nonce_reuse h1 h2 hlt hbound p1 p2⟩

/-- `Session.onHandshakeUnconfirmed` never rewinds or alters the outgoing nonce
counter. -/
theorem onHandshakeUnconfirmed_sender_next [Primitives β σ]
    {u u' : Unconfirmed β σ} {jar : CookieJar σ} {opened : Opened β} {rekeyed : Bool}
    (h : Session.onHandshakeUnconfirmed u jar opened = some (u', rekeyed)) :
    u'.channel.nextNonce = u.channel.nextNonce := by
  unfold Session.onHandshakeUnconfirmed at h
  cases hk : u.kind with
  | noise _ => simp [hk] at h
  | classic c =>
    cases hc : u.channel with
    | noise _ _ => simp [hk, hc] at h
    | classic s r =>
      simp only [hk, hc] at h
      split at h
      · cases h
      split at h
      · cases h; exact congrArg Channel.nextNonce hc
      cases hsh : c.sessionSecret.shared opened.sessionKey with
      | none => simp [hsh] at h
      | some shared =>
        simp only [hsh, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact channel_rekey_next (Channel.classic s r) shared opened.baseNonce

/-- When a valid repeated handshake carries the existing peer session key on a
classic `unconfirmed` session, `Session.onHandshakeUnconfirmed` returns
`some (u, false)`, keeping both sender and receiver unchanged. -/
theorem onHandshakeUnconfirmed_same_key [Primitives β σ]
    (u : Unconfirmed β σ) {c : ClassicUnconfirmed β σ}
    {s : CounterSender β σ} {r : WindowedReceiver β σ}
    (jar : CookieJar σ) (opened : Opened β)
    (hkind : u.kind = .classic c)
    (hch : u.channel = .classic s r)
    (hvalid : Session.validPeerHandshake jar c.sessionPub c.baseNonce opened = true)
    (hsame : opened.sessionKey = c.peerSessionKey) :
    Session.onHandshakeUnconfirmed u jar opened = some (u, false) := by
  simp [Session.onHandshakeUnconfirmed, hkind, hch, hvalid, hsame]

/-- `Session.onHandshakeUnconfirmed` rejects every Noise `unconfirmed` session. -/
theorem onHandshakeUnconfirmed_rejects_noise [Primitives β σ]
    (u : Unconfirmed β σ) (jar : CookieJar σ) (opened : Opened β)
    (hnoise : u.isNoise = true) :
    Session.onHandshakeUnconfirmed u jar opened = none := by
  unfold Session.onHandshakeUnconfirmed
  cases hk : u.kind with
  | noise _ => rfl
  | classic _ =>
    cases hc : u.channel with
    | noise _ _ => rfl
    | classic _ _ =>
      simp [Unconfirmed.isNoise, Unconfirmed.handshake, Channel.handshake, hk, hc] at hnoise

/-- Monadic `Session.onHandshakeUnconfirmedReply` keeps the outgoing nonce
counter unchanged. -/
theorem onHandshakeUnconfirmedReply_next [Primitives β σ]
    {ω : Type} {below : Interface} {ε st : Type}
    {lower : {δ : Type} → below.Op δ → ω → StepCtx β σ → δ × ω × StepCtx β σ}
    {u u'' : Unconfirmed β σ} {rekeyed : Bool} {jar : CookieJar σ}
    {idHandle : BoxHandle .identity} {selfId : PublicKey β .identity}
    {opened : Opened β}
    {s : st} {w : ω} {ctx : StepCtx β σ} {events : Array ε}
    (hrun : (Program.run lower ((Session.onHandshakeUnconfirmedReply u jar idHandle selfId opened :
        Handler β σ below ε st _) s) w ctx events).1.1 = some (u'', rekeyed)) :
    u''.channel.nextNonce = u.channel.nextNonce := by
  unfold Session.onHandshakeUnconfirmedReply at hrun
  cases hon : Session.onHandshakeUnconfirmed u jar opened with
  | none => simp only [hon] at hrun; cases hrun
  | some ur =>
    rcases ur with ⟨u', rk⟩
    have hnext := onHandshakeUnconfirmed_sender_next hon
    simp only [hon] at hrun
    cases rk with
    | false =>
      change some (u', false) = some (u'', rekeyed) at hrun
      cases hrun; exact hnext
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
      cases hk : u'.kind with
      | noise _ => simp only [hk] at hrun; cases hrun
      | classic c =>
        simp only [hk] at hrun
        rw [handler_run_bind] at hrun
        cases hmk : Program.run lower ((makeHandshake jar idHandle selfId opened.cookie c.baseNonce
            c.sessionPub opened.identity opened.nodeId : Handler β σ below ε st _) s)
            w ctx events with
        | mk p rest =>
          rcases p with ⟨hs?, s'⟩
          rcases rest with ⟨w', ctx', ev'⟩
          rw [hmk] at hrun
          cases hs? with
          | none => cases hrun
          | some hs =>
            change some _ = some (u'', rekeyed) at hrun
            cases hrun; exact hnext

/-- Every successful `Unconfirmed.sealRequest` seals with `u.channel.nextNonce`
and advances the outgoing nonce counter by 1. -/
theorem unconfirmed_sealRequest_step [Primitives β σ]
    {u u' : Unconfirmed β σ} {pkt : CryptoData β}
    (h : u.sealRequest = some (pkt, u')) :
    u'.channel.nextNonce = u.channel.nextNonce.add 1
    ∧ pkt.nonceTail = u.channel.nextNonce.tail
    ∧ ∃ plain : β,
        (channelSealRaw u.channel plain).1 = u.channel.nextNonce
        ∧ (channelSealRaw u.channel plain).2 = pkt.cipher := by
  unfold Unconfirmed.sealRequest at h
  cases hs : u.channel.seal 0 0 dataRequest WireBytes.empty with
  | none => simp [hs] at h
  | some r =>
    rcases r with ⟨p, ch'⟩
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hnext, htail, _, _, _, hplain⟩ := channel_seal_step hs
    exact ⟨hnext, htail, hplain⟩

theorem unconfirmed_sealRequest_next [Primitives β σ]
    {u u' : Unconfirmed β σ} {pkt : CryptoData β}
    (h : u.sealRequest = some (pkt, u')) :
    u'.channel.nextNonce = u.channel.nextNonce.add 1 :=
  (unconfirmed_sealRequest_step h).1

theorem unconfirmed_sealRequest_next_of_add [Primitives β σ] [LawfulPrimitives β σ]
    {u u' : Unconfirmed β σ} {pkt : CryptoData β} {base : Nonce β} {k : Nat}
    (hu : u.channel.nextNonce = base.add k)
    (h : u.sealRequest = some (pkt, u')) :
    u'.channel.nextNonce = base.add (k + 1) := by
  rw [unconfirmed_sealRequest_next h, hu, nonce_add_add]

/-- Two `Unconfirmed.sealRequest` calls at offsets `k1 < k2 < nonceMod` from the
same base nonce use strictly distinct full nonces, regardless of rekeys. -/
theorem unconfirmed_no_nonce_reuse [Primitives β σ] [LawfulPrimitives β σ]
    {u1 u1' u2 u2' : Unconfirmed β σ} {pkt1 pkt2 : CryptoData β}
    {base : Nonce β} {k1 k2 : Nat}
    (h1 : u1.channel.nextNonce = base.add k1)
    (h2 : u2.channel.nextNonce = base.add k2)
    (hlt : k1 < k2) (hbound : k2 < nonceMod)
    (hs1 : u1.sealRequest = some (pkt1, u1'))
    (hs2 : u2.sealRequest = some (pkt2, u2')) :
    ∃ p1 p2 : β,
      (channelSealRaw u1.channel p1).2 = pkt1.cipher
      ∧ (channelSealRaw u2.channel p2).2 = pkt2.cipher
      ∧ (channelSealRaw u1.channel p1).1 ≠ (channelSealRaw u2.channel p2).1 := by
  obtain ⟨_, _, p1, hn1, hp1⟩ := unconfirmed_sealRequest_step hs1
  obtain ⟨_, _, p2, hn2, hp2⟩ := unconfirmed_sealRequest_step hs2
  refine ⟨p1, p2, hp1, hp2, ?_⟩
  rw [hn1, hn2, h1, h2]
  exact nonce_add_ne_of_lt base hlt hbound

/-- Rekeying an `Unconfirmed` session from peer key A to B and back to A after
sealing a `dataRequest` never reuses the earlier outgoing nonce when
`k + 1 < nonceMod`. -/
theorem unconfirmed_rekey_aba_no_nonce_reuse [Primitives β σ] [LawfulPrimitives β σ]
    {u0 u1 u2 u3 u4 : Unconfirmed β σ} {jar : CookieJar σ}
    {openedB openedA : Opened β} {rB rA : Bool} {pkt1 pkt2 : CryptoData β}
    {base : Nonce β} {k : Nat}
    (h0 : u0.channel.nextNonce = base.add k)
    (hbound : k + 1 < nonceMod)
    (hs1 : u0.sealRequest = some (pkt1, u1))
    (hrB : Session.onHandshakeUnconfirmed u1 jar openedB = some (u2, rB))
    (hrA : Session.onHandshakeUnconfirmed u2 jar openedA = some (u3, rA))
    (hs2 : u3.sealRequest = some (pkt2, u4)) :
    u3.channel.nextNonce = base.add (k + 1)
    ∧ u4.channel.nextNonce = base.add (k + 2)
    ∧ ∃ p1 p2 : β,
        (channelSealRaw u0.channel p1).2 = pkt1.cipher
        ∧ (channelSealRaw u3.channel p2).2 = pkt2.cipher
        ∧ (channelSealRaw u0.channel p1).1 ≠ (channelSealRaw u3.channel p2).1 := by
  have h1 : u1.channel.nextNonce = base.add (k + 1) :=
    unconfirmed_sealRequest_next_of_add h0 hs1
  have h3 : u3.channel.nextNonce = base.add (k + 1) := by
    rw [onHandshakeUnconfirmed_sender_next hrA, onHandshakeUnconfirmed_sender_next hrB, h1]
  have h4 : u4.channel.nextNonce = base.add (k + 2) :=
    unconfirmed_sealRequest_next_of_add h3 hs2
  exact ⟨h3, h4, unconfirmed_no_nonce_reuse h0 h3 (Nat.lt_succ_self k) hbound hs1 hs2⟩

private theorem applyFrame_spec
    (now : Time) (load : Load) (room : Nat) (est : Established β σ) (frame : Frame β)
    (became : Bool) (fallback : Session β σ) :
    (∀ s', Session.onData.applyFrame now load room est frame became fallback =
        .authenticatedInvalid s' → s' = fallback)
    ∧ (∀ out, Session.onData.applyFrame now load room est frame became fallback =
        .ok out → out.becameEstablished = became) := by
  unfold Session.onData.applyFrame
  dsimp only
  split
  · simp
  · split
    · split
      · simp
      · split
        · split <;> split <;> simp_all
        · simp
    · split
      · split
        · split <;> simp
        · simp
      · split <;> simp

/-- On an `unconfirmed` session, `Session.onData` leaves the entire session
(including `u.channel`) unchanged on `.authenticatedInvalid`, and always sets
`becameEstablished = true` on `.ok`. -/
theorem onData_unconfirmed_channel [Primitives β σ]
    (u : Unconfirmed β σ) (packet : CryptoData β) (now : Time) (load : Load) (room : Nat) :
    (∀ s', Session.onData (.unconfirmed u) packet now load room =
        .authenticatedInvalid s' → s' = .unconfirmed u)
    ∧ (∀ out, Session.onData (.unconfirmed u) packet now load room =
        .ok out → out.becameEstablished = true) := by
  unfold Session.onData
  dsimp only
  cases u.channel.open packet with
  | bad => simp
  | malformed _ => simp
  | ok frame ch' =>
    dsimp only
    split
    · simp
    split
    · simp
    split
    · simp
    exact applyFrame_spec now load room _ frame true (.unconfirmed u)

end SessionTheorems

/-! ### (f) Nonce-tail and `WindowedReceiver` round-trips -/

/-- Symbolic `Nonce.add` and `Nonce.tail` reconstruction for every 24-byte
`SymBytes` nonce (fresh, literal, or mixed) and any `diff < 65536`. -/
theorem sym_nonce_tail_roundtrip (base : Nonce SymBytes) (k diff : Nat) (hdiff : diff < 65536) :
    reconstructNonce (base.add k) (base.add (k + diff)).tail =
      (base.add (k + diff), UInt16.ofNat diff) :=
  reconstructNonce_add base k diff hdiff

/-- Symbolic `WindowedReceiver.openRaw` round-trip across any `diff < 65536`. -/
theorem sym_windowedReceiver_roundtrip (key : SharedKey SymKey) (base : Nonce SymBytes)
    (k diff : Nat) (hdiff : diff < 65536) (plain : SymBytes) :
    let sendNonce := base.add (k + diff)
    let cipher := Primitives.seal key.secret sendNonce.bytes plain
    let base' :=
      if UInt16.ofNat diff > nonceWindowStep * 2 then
        (base.add k).add nonceWindowStep.toNat
      else base.add k
    (WindowedReceiver.start key (base.add k)).openRaw sendNonce.tail cipher =
      some (plain, WindowedReceiver.start key base') :=
  windowedReceiver_openRaw_seal key base k diff hdiff plain

/-- `Nonce.add` on a freshly drawn symbolic nonce preserves `asAtom?`. -/
theorem sym_fresh_nonce_asAtom (e : Entropy SymBytes SymKey) (k : Nat) :
    asAtom? (e.nonce.1.add k).bytes.data =
      some (.nonce e.seed e.index ⟨k % nonceMod, Nat.mod_lt _ nonceMod_pos⟩) := by
  simp [Entropy.nonce, Nonce.add, Primitives.randomNonce, Primitives.nonceAdd,
    symNonceAdd, finAdd, zeroOff]

/-! ### (g) Group data-packet reflection guard -/

private theorem sym_slice_ofAtom_head (a : Atom) (lo hi : Nat) (hlo : lo < hi)
    (hhi : hi ≤ a.wireLen) :
    (WireBytes.slice (ofAtom a) lo hi)[0]? = some (.atom a lo) := by
  change (((ofAtom a).drop lo).take (hi - lo))[0]? = some (.atom a lo)
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
  simp only [ofAtom, List.getElem?_map, List.getElem?_range (by omega : lo < a.wireLen),
    Option.map_some]

/-- A freshly drawn random nonce (as sent by `c-toxcore`) is never falsely flagged
as our own tagged nonce in the symbolic model. -/
theorem sym_isTaggedNonce_fresh_nonce_false (k : AuthKey SymKey) (e : Entropy SymBytes SymKey) :
    k.isTaggedNonce e.nonce.1 = false := by
  cases h : k.isTaggedNonce e.nonce.1 with
  | false => rfl
  | true =>
    exfalso
    unfold AuthKey.isTaggedNonce at h
    have heq :
        WireBytes.slice e.nonce.1.bytes.data 16 24 =
          WireBytes.slice (Primitives.mac k.secret (WireBytes.slice e.nonce.1.bytes.data 0 16)).data 0 8 :=
      beq_iff_eq.mp h
    have h0 := congrArg (fun bs : SymBytes => bs[0]?) heq
    have hL : (WireBytes.slice e.nonce.1.bytes.data 16 24)[0]? =
        some (.atom (.nonce e.seed e.index zeroOff) 16) :=
      sym_slice_ofAtom_head (.nonce e.seed e.index zeroOff) 16 24 (by decide) (by simp [Atom.wireLen])
    have hR :
        (WireBytes.slice (Primitives.mac k.secret (WireBytes.slice e.nonce.1.bytes.data 0 16)).data 0 8)[0]? =
          some (.atom (.mac k.secret (WireBytes.slice e.nonce.1.bytes.data 0 16)) 0) :=
      sym_slice_ofAtom_head (.mac k.secret _) 0 8 (by decide) (by simp [Atom.wireLen])
    rw [hL, hR] at h0
    cases h0

/-- A packet sealed by a peer using `SharedKey.sealFreshRaw` (random nonce) opens
cleanly under `SharedKey.openUntaggedRaw`. -/
theorem sym_openUntaggedRaw_sealFreshRaw (k : SharedKey SymKey) (tagKey : AuthKey SymKey)
    (plain : SymBytes) (e : Entropy SymBytes SymKey) :
    let (nonce, cipher, _) := k.sealFreshRaw plain e
    k.openUntaggedRaw tagKey nonce cipher = some plain := by
  dsimp only [SharedKey.sealFreshRaw]
  exact openUntaggedRaw_of_not_tagged k tagKey e.nonce.1 plain
    (sym_isTaggedNonce_fresh_nonce_false tagKey e)

/-- A nonce tagged under another key `k2 ≠ k1` is never falsely flagged under `k1`
in the symbolic model. -/
theorem sym_isTaggedNonce_other_key_false {k1 k2 : AuthKey SymKey}
    (hne : k1.secret ≠ k2.secret) (p : Fixed SymBytes 16) :
    k1.isTaggedNonce (k2.tagNonce p) = false := by
  cases h : k1.isTaggedNonce (k2.tagNonce p) with
  | false => rfl
  | true =>
    exfalso
    unfold AuthKey.isTaggedNonce at h
    rw [authKey_tagNonce_data] at h
    let tag := WireBytes.slice (Primitives.mac k2.secret p.data).data 0 8
    have hp : WireBytes.size p.data = 16 := p.size_eq
    have htag : WireBytes.size tag = 8 := by
      rw [LawfulWireBytes.size_slice, (Primitives.mac k2.secret p.data).size_eq]; rfl
    change (WireBytes.slice (WireBytes.append p.data tag) 16 24 ==
      WireBytes.slice (Primitives.mac k1.secret (WireBytes.slice (WireBytes.append p.data tag) 0 16)).data 0 8) = true at h
    rw [LawfulWireBytes.slice_append_right p.data tag (lo := 16) (hi := 24) (by omega),
      LawfulWireBytes.slice_append_left p.data tag (lo := 0) (hi := 16) (by omega),
      hp, show 16 - 16 = 0 by rfl, show 24 - 16 = 8 by rfl] at h
    have h1 : WireBytes.slice p.data 0 16 = p.data := by
      simpa [hp] using LawfulWireBytes.slice_full p.data
    have h2 : WireBytes.slice tag 0 8 = tag := by
      simpa [htag] using LawfulWireBytes.slice_full tag
    rw [h1, h2] at h
    have heq := beq_iff_eq.mp h
    have h0 := congrArg (fun bs : SymBytes => bs[0]?) heq
    have hL := sym_slice_ofAtom_head (.mac k2.secret p.data) 0 8 (by decide) (by simp [Atom.wireLen])
    have hR := sym_slice_ofAtom_head (.mac k1.secret p.data) 0 8 (by decide) (by simp [Atom.wireLen])
    change (WireBytes.slice (ofAtom (.mac k2.secret p.data)) 0 8)[0]? =
      (WireBytes.slice (ofAtom (.mac k1.secret p.data)) 0 8)[0]? at h0
    rw [hL, hR] at h0
    simp only [Option.some.injEq, SymByte.atom.injEq, Atom.mac.injEq] at h0
    exact hne h0.1.1.symm

/-- A packet sealed by a peer using `SharedKey.sealTaggedRaw` with a distinct key
`k2 ≠ k1` opens cleanly under `SharedKey.openUntaggedRaw` with `k1`. -/
theorem sym_openUntaggedRaw_sealTaggedRaw_other_key (k : SharedKey SymKey)
    {k1 k2 : AuthKey SymKey} (hne : k1.secret ≠ k2.secret)
    (plain : SymBytes) (e : Entropy SymBytes SymKey) :
    let (nonce, cipher, _) := k.sealTaggedRaw k2 plain e
    k.openUntaggedRaw k1 nonce cipher = some plain := by
  dsimp only [SharedKey.sealTaggedRaw]
  exact openUntaggedRaw_of_not_tagged k k1 (k2.tagNonce (Fixed.ofLit (e.bytes 16).1)) plain
    (sym_isTaggedNonce_other_key_false hne (Fixed.ofLit (e.bytes 16).1))

end Proof
