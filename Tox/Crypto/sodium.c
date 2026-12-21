// libsodium calls for `Tox.Crypto`.
//
// A `Secret` is 32 bytes in memory owned by this file. It is zeroed when the
// last reference is dropped.
//
// Byte array sizes aren't checked here. The Lean types (`Bytes n`) fix them.
#include <lean/lean.h>
#include <pthread.h>
#include <sodium.h>
#include <stdlib.h>
#include <string.h>

#define SECRET_SIZE 32
#define BLAKE2B_HASH_SIZE 64
#define BLAKE2B_BLOCK_SIZE 128

_Static_assert(crypto_scalarmult_BYTES == SECRET_SIZE, "x25519 output size");
_Static_assert(crypto_scalarmult_SCALARBYTES == SECRET_SIZE, "x25519 scalar size");
_Static_assert(crypto_generichash_BYTES_MAX == BLAKE2B_HASH_SIZE, "blake2b-512 size");
_Static_assert(crypto_aead_chacha20poly1305_IETF_KEYBYTES == SECRET_SIZE, "ietf key size");
_Static_assert(crypto_aead_chacha20poly1305_IETF_NPUBBYTES == 12, "ietf nonce size");
_Static_assert(crypto_aead_chacha20poly1305_IETF_ABYTES == 16, "ietf tag size");
_Static_assert(crypto_aead_xchacha20poly1305_ietf_KEYBYTES == SECRET_SIZE, "xchacha key size");
_Static_assert(crypto_aead_xchacha20poly1305_ietf_NPUBBYTES == 24, "xchacha nonce size");
_Static_assert(crypto_aead_xchacha20poly1305_ietf_ABYTES == 16, "xchacha tag size");

static lean_external_class *secret_class;
static pthread_once_t init_once = PTHREAD_ONCE_INIT;

static void secret_finalize(void *secret) {
  sodium_memzero(secret, SECRET_SIZE);
  free(secret);
}

static void secret_foreach(void *secret, b_lean_obj_arg fn) {}

static void init(void) {
  if (sodium_init() < 0) {
    lean_internal_panic("sodium_init failed");
  }
  secret_class = lean_register_external_class(secret_finalize, secret_foreach);
}

static uint8_t *secret_new(lean_object **obj) {
  pthread_once(&init_once, init);
  uint8_t *secret = malloc(SECRET_SIZE);
  if (secret == NULL) {
    lean_internal_panic_out_of_memory();
  }
  *obj = lean_alloc_external(secret_class, secret);
  return secret;
}

static const uint8_t *secret_get(b_lean_obj_arg obj) {
  return lean_get_external_data(obj);
}

static uint8_t *bytes_new(size_t size, lean_object **obj) {
  *obj = lean_alloc_sarray(1, size, size);
  return lean_sarray_cptr(*obj);
}

static lean_obj_res some(lean_obj_arg value) {
  lean_object *obj = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(obj, 0, value);
  return obj;
}

static lean_obj_res none(void) { return lean_box(0); }

static lean_obj_res pair(lean_obj_arg fst, lean_obj_arg snd) {
  lean_object *obj = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(obj, 0, fst);
  lean_ctor_set(obj, 1, snd);
  return obj;
}

static void stream(uint8_t *out, size_t size, b_lean_obj_arg seed,
                   uint64_t index) {
  uint8_t nonce[crypto_stream_chacha20_NONCEBYTES];
  for (size_t i = 0; i < sizeof nonce; ++i) {
    nonce[i] = (uint8_t)(index >> (8 * i));
  }
  crypto_stream_chacha20(out, size, nonce, secret_get(seed));
}

lean_obj_res tox_secret_of_bytes(b_lean_obj_arg bytes) {
  lean_object *obj;
  memcpy(secret_new(&obj), lean_sarray_cptr(bytes), SECRET_SIZE);
  return obj;
}

lean_obj_res tox_secret_to_bytes(b_lean_obj_arg secret) {
  lean_object *obj;
  memcpy(bytes_new(SECRET_SIZE, &obj), secret_get(secret), SECRET_SIZE);
  return obj;
}

lean_obj_res tox_secret_random(void) {
  lean_object *obj;
  uint8_t *secret = secret_new(&obj);
  randombytes_buf(secret, SECRET_SIZE);
  return lean_io_result_mk_ok(obj);
}

lean_obj_res tox_secret_public(b_lean_obj_arg secret) {
  lean_object *obj;
  crypto_scalarmult_base(bytes_new(crypto_box_PUBLICKEYBYTES, &obj),
                         secret_get(secret));
  return obj;
}

lean_obj_res tox_secret_shared(b_lean_obj_arg secret, b_lean_obj_arg pub) {
  lean_object *obj;
  if (crypto_box_beforenm(secret_new(&obj), lean_sarray_cptr(pub),
                          secret_get(secret)) != 0) {
    lean_dec_ref(obj);
    return none();
  }
  return some(obj);
}

lean_obj_res tox_secret_x25519(b_lean_obj_arg secret, b_lean_obj_arg pub) {
  lean_object *obj;
  uint8_t *out = secret_new(&obj);
  if (crypto_scalarmult(out, secret_get(secret), lean_sarray_cptr(pub)) != 0 ||
      sodium_is_zero(out, SECRET_SIZE) != 0) {
    lean_dec_ref(obj);
    return none();
  }
  return some(obj);
}

lean_obj_res tox_stream_bytes(b_lean_obj_arg seed, uint64_t index,
                              b_lean_obj_arg size) {
  if (!lean_is_scalar(size)) {
    lean_internal_panic_out_of_memory();
  }
  lean_object *obj;
  const size_t n = lean_unbox(size);
  stream(bytes_new(n, &obj), n, seed, index);
  return obj;
}

lean_obj_res tox_stream_secret(b_lean_obj_arg seed, uint64_t index) {
  lean_object *obj;
  stream(secret_new(&obj), SECRET_SIZE, seed, index);
  return obj;
}

lean_obj_res tox_box_seal(b_lean_obj_arg key, b_lean_obj_arg nonce,
                          b_lean_obj_arg plain) {
  lean_object *obj;
  const size_t size = lean_sarray_size(plain);
  crypto_box_easy_afternm(bytes_new(size + crypto_box_MACBYTES, &obj),
                          lean_sarray_cptr(plain), size,
                          lean_sarray_cptr(nonce), secret_get(key));
  return obj;
}

lean_obj_res tox_box_open(b_lean_obj_arg key, b_lean_obj_arg nonce,
                          b_lean_obj_arg cipher) {
  const size_t size = lean_sarray_size(cipher);
  if (size < crypto_box_MACBYTES) {
    return none();
  }
  lean_object *obj;
  if (crypto_box_open_easy_afternm(
          bytes_new(size - crypto_box_MACBYTES, &obj), lean_sarray_cptr(cipher),
          size, lean_sarray_cptr(nonce), secret_get(key)) != 0) {
    lean_dec_ref(obj);
    return none();
  }
  return some(obj);
}

lean_obj_res tox_aead_seal(b_lean_obj_arg key, b_lean_obj_arg ad,
                           b_lean_obj_arg plain) {
  static const uint8_t zero_nonce[crypto_aead_chacha20poly1305_IETF_NPUBBYTES] = {0};
  const size_t size = lean_sarray_size(plain);
  lean_object *obj;
  crypto_aead_chacha20poly1305_ietf_encrypt(
      bytes_new(size + crypto_aead_chacha20poly1305_IETF_ABYTES, &obj), NULL,
      lean_sarray_cptr(plain), size, lean_sarray_cptr(ad), lean_sarray_size(ad),
      NULL, zero_nonce, secret_get(key));
  return obj;
}

lean_obj_res tox_aead_open(b_lean_obj_arg key, b_lean_obj_arg ad,
                           b_lean_obj_arg cipher) {
  static const uint8_t zero_nonce[crypto_aead_chacha20poly1305_IETF_NPUBBYTES] = {0};
  const size_t size = lean_sarray_size(cipher);
  if (size < crypto_aead_chacha20poly1305_IETF_ABYTES) {
    return none();
  }
  lean_object *obj;
  if (crypto_aead_chacha20poly1305_ietf_decrypt(
          bytes_new(size - crypto_aead_chacha20poly1305_IETF_ABYTES, &obj),
          NULL, NULL, lean_sarray_cptr(cipher), size, lean_sarray_cptr(ad),
          lean_sarray_size(ad), zero_nonce, secret_get(key)) != 0) {
    lean_dec_ref(obj);
    return none();
  }
  return some(obj);
}

lean_obj_res tox_xchacha_seal(b_lean_obj_arg key, b_lean_obj_arg nonce,
                              b_lean_obj_arg plain) {
  const size_t size = lean_sarray_size(plain);
  lean_object *obj;
  crypto_aead_xchacha20poly1305_ietf_encrypt(
      bytes_new(size + crypto_aead_xchacha20poly1305_ietf_ABYTES, &obj), NULL,
      lean_sarray_cptr(plain), size, NULL, 0, NULL, lean_sarray_cptr(nonce),
      secret_get(key));
  return obj;
}

lean_obj_res tox_xchacha_open(b_lean_obj_arg key, b_lean_obj_arg nonce,
                              b_lean_obj_arg cipher) {
  const size_t size = lean_sarray_size(cipher);
  if (size < crypto_aead_xchacha20poly1305_ietf_ABYTES) {
    return none();
  }
  lean_object *obj;
  if (crypto_aead_xchacha20poly1305_ietf_decrypt(
          bytes_new(size - crypto_aead_xchacha20poly1305_ietf_ABYTES, &obj),
          NULL, NULL, lean_sarray_cptr(cipher), size, NULL, 0,
          lean_sarray_cptr(nonce), secret_get(key)) != 0) {
    lean_dec_ref(obj);
    return none();
  }
  return some(obj);
}

lean_obj_res tox_auth(b_lean_obj_arg key, b_lean_obj_arg data) {
  lean_object *obj;
  crypto_auth(bytes_new(crypto_auth_BYTES, &obj), lean_sarray_cptr(data),
              lean_sarray_size(data), secret_get(key));
  return obj;
}

uint8_t tox_auth_verify(b_lean_obj_arg key, b_lean_obj_arg tag,
                        b_lean_obj_arg data) {
  return crypto_auth_verify(lean_sarray_cptr(tag), lean_sarray_cptr(data),
                            lean_sarray_size(data), secret_get(key)) == 0;
}

lean_obj_res tox_sha512(b_lean_obj_arg data) {
  pthread_once(&init_once, init);
  lean_object *obj;
  crypto_hash_sha512(bytes_new(crypto_hash_sha512_BYTES, &obj),
                     lean_sarray_cptr(data), lean_sarray_size(data));
  return obj;
}

lean_obj_res tox_sha256(b_lean_obj_arg data) {
  pthread_once(&init_once, init);
  lean_object *obj;
  crypto_hash_sha256(bytes_new(crypto_hash_sha256_BYTES, &obj),
                     lean_sarray_cptr(data), lean_sarray_size(data));
  return obj;
}

lean_obj_res tox_blake2b(b_lean_obj_arg data) {
  pthread_once(&init_once, init);
  lean_object *obj;
  crypto_generichash(bytes_new(BLAKE2B_HASH_SIZE, &obj), BLAKE2B_HASH_SIZE,
                     lean_sarray_cptr(data), lean_sarray_size(data), NULL, 0);
  return obj;
}

// RFC 2104 HMAC with BLAKE2b-512 for a 64-byte key.
static void hmac_blake2b(uint8_t out[BLAKE2B_HASH_SIZE],
                         const uint8_t key[BLAKE2B_HASH_SIZE],
                         const uint8_t *msg, size_t msg_len) {
  crypto_generichash_state state;
  uint8_t pad[BLAKE2B_BLOCK_SIZE];
  uint8_t inner[BLAKE2B_HASH_SIZE];

  for (size_t i = 0; i < BLAKE2B_HASH_SIZE; ++i) {
    pad[i] = key[i] ^ 0x36;
  }
  memset(pad + BLAKE2B_HASH_SIZE, 0x36, BLAKE2B_BLOCK_SIZE - BLAKE2B_HASH_SIZE);
  crypto_generichash_init(&state, NULL, 0, BLAKE2B_HASH_SIZE);
  crypto_generichash_update(&state, pad, sizeof pad);
  if (msg_len > 0) {
    crypto_generichash_update(&state, msg, msg_len);
  }
  crypto_generichash_final(&state, inner, sizeof inner);

  for (size_t i = 0; i < BLAKE2B_BLOCK_SIZE; ++i) {
    pad[i] ^= 0x36 ^ 0x5c;
  }
  crypto_generichash_init(&state, NULL, 0, BLAKE2B_HASH_SIZE);
  crypto_generichash_update(&state, pad, sizeof pad);
  crypto_generichash_update(&state, inner, sizeof inner);
  crypto_generichash_final(&state, out, BLAKE2B_HASH_SIZE);

  sodium_memzero(&state, sizeof state);
  sodium_memzero(pad, sizeof pad);
  sodium_memzero(inner, sizeof inner);
}

// Two-output Noise HKDF using HMAC-BLAKE2b-512.
static void noise_hkdf(uint8_t out1[BLAKE2B_HASH_SIZE],
                       uint8_t out2[BLAKE2B_HASH_SIZE], b_lean_obj_arg ck0,
                       b_lean_obj_arg ck1, const uint8_t *ikm, size_t ikm_len) {
  uint8_t ck[BLAKE2B_HASH_SIZE];
  uint8_t temp_key[BLAKE2B_HASH_SIZE];
  uint8_t info[BLAKE2B_HASH_SIZE + 1];

  memcpy(ck, secret_get(ck0), SECRET_SIZE);
  memcpy(ck + SECRET_SIZE, secret_get(ck1), SECRET_SIZE);
  hmac_blake2b(temp_key, ck, ikm, ikm_len);

  info[0] = 0x01;
  hmac_blake2b(out1, temp_key, info, 1);

  memcpy(info, out1, BLAKE2B_HASH_SIZE);
  info[BLAKE2B_HASH_SIZE] = 0x02;
  hmac_blake2b(out2, temp_key, info, sizeof info);

  sodium_memzero(ck, sizeof ck);
  sodium_memzero(temp_key, sizeof temp_key);
  sodium_memzero(info, sizeof info);
}

lean_obj_res tox_noise_mix_key(b_lean_obj_arg ck0, b_lean_obj_arg ck1,
                               b_lean_obj_arg dh) {
  lean_object *next0_obj, *next1_obj, *key_obj;
  uint8_t *next0 = secret_new(&next0_obj);
  uint8_t *next1 = secret_new(&next1_obj);
  uint8_t *key = secret_new(&key_obj);
  uint8_t out1[BLAKE2B_HASH_SIZE];
  uint8_t out2[BLAKE2B_HASH_SIZE];

  noise_hkdf(out1, out2, ck0, ck1, secret_get(dh), SECRET_SIZE);
  memcpy(next0, out1, SECRET_SIZE);
  memcpy(next1, out1 + SECRET_SIZE, SECRET_SIZE);
  memcpy(key, out2, SECRET_SIZE);

  sodium_memzero(out1, sizeof out1);
  sodium_memzero(out2, sizeof out2);
  return pair(pair(next0_obj, next1_obj), key_obj);
}

lean_obj_res tox_noise_split(b_lean_obj_arg ck0, b_lean_obj_arg ck1) {
  lean_object *k1_obj, *k2_obj;
  uint8_t *k1 = secret_new(&k1_obj);
  uint8_t *k2 = secret_new(&k2_obj);
  uint8_t out1[BLAKE2B_HASH_SIZE];
  uint8_t out2[BLAKE2B_HASH_SIZE];

  noise_hkdf(out1, out2, ck0, ck1, NULL, 0);
  memcpy(k1, out1, SECRET_SIZE);
  memcpy(k2, out2, SECRET_SIZE);

  sodium_memzero(out1, sizeof out1);
  sodium_memzero(out2, sizeof out2);
  return pair(k1_obj, k2_obj);
}

// Signing keys are just stored as 32-byte seeds. The full libsodium secret key
// is derived on each call and zeroed afterwards.

lean_obj_res tox_sign_public(b_lean_obj_arg seed) {
  lean_object *obj;
  uint8_t secret[crypto_sign_SECRETKEYBYTES];
  crypto_sign_seed_keypair(bytes_new(crypto_sign_PUBLICKEYBYTES, &obj), secret,
                           secret_get(seed));
  sodium_memzero(secret, sizeof secret);
  return obj;
}

lean_obj_res tox_sign(b_lean_obj_arg seed, b_lean_obj_arg message) {
  lean_object *obj;
  uint8_t public[crypto_sign_PUBLICKEYBYTES];
  uint8_t secret[crypto_sign_SECRETKEYBYTES];
  crypto_sign_seed_keypair(public, secret, secret_get(seed));
  crypto_sign_detached(bytes_new(crypto_sign_BYTES, &obj), NULL,
                       lean_sarray_cptr(message), lean_sarray_size(message),
                       secret);
  sodium_memzero(secret, sizeof secret);
  return obj;
}

uint8_t tox_sign_verify(b_lean_obj_arg public, b_lean_obj_arg message,
                        b_lean_obj_arg signature) {
  pthread_once(&init_once, init);
  return crypto_sign_verify_detached(lean_sarray_cptr(signature),
                                     lean_sarray_cptr(message),
                                     lean_sarray_size(message),
                                     lean_sarray_cptr(public)) == 0;
}

// Convert an Ed25519 signing key seed to the corresponding Curve25519 secret
// key.
lean_obj_res tox_sign_box_secret(b_lean_obj_arg seed) {
  lean_object *obj;
  uint8_t public[crypto_sign_PUBLICKEYBYTES];
  uint8_t secret[crypto_sign_SECRETKEYBYTES];
  crypto_sign_seed_keypair(public, secret, secret_get(seed));
  crypto_sign_ed25519_sk_to_curve25519(secret_new(&obj), secret);
  sodium_memzero(secret, sizeof secret);
  return obj;
}

// Convert an Ed25519 public key to the corresponding Curve25519 public key (or
// none if invalid).
lean_obj_res tox_sign_box_public(b_lean_obj_arg public) {
  pthread_once(&init_once, init);
  lean_object *obj;
  if (crypto_sign_ed25519_pk_to_curve25519(
          bytes_new(crypto_box_PUBLICKEYBYTES, &obj),
          lean_sarray_cptr(public)) != 0) {
    lean_dec_ref(obj);
    return none();
  }
  return some(obj);
}
