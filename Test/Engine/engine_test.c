// Checks that a C host can drive the versioned single-step engine API.
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "lean-toxcore/Tox/Engine/tox_engine.h"

static int failed = 0;

static void check(const char *name, bool ok) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", name);
    failed = 1;
  }
}

// Minimal MessagePack writer into a caller-supplied buffer.
typedef struct Writer {
  uint8_t *data;
  size_t len;
  size_t cap;
  bool overflow;
} Writer;

static void w_byte(Writer *w, uint8_t b) {
  if (w->len < w->cap) {
    w->data[w->len++] = b;
  } else {
    w->overflow = true;
  }
}

static void w_be(Writer *w, uint64_t v, size_t n) {
  for (size_t i = n; i > 0; --i) {
    w_byte(w, (uint8_t)(v >> (8 * (i - 1))));
  }
}

static void w_nil(Writer *w) { w_byte(w, 0xc0); }

static void w_bool(Writer *w, bool v) { w_byte(w, v ? 0xc3 : 0xc2); }

static void w_uint(Writer *w, uint64_t v) {
  if (v < 128) {
    w_byte(w, (uint8_t)v);
  } else if (v < 256) {
    w_byte(w, 0xcc);
    w_be(w, v, 1);
  } else if (v < 65536) {
    w_byte(w, 0xcd);
    w_be(w, v, 2);
  } else if (v < 4294967296ULL) {
    w_byte(w, 0xce);
    w_be(w, v, 4);
  } else {
    w_byte(w, 0xcf);
    w_be(w, v, 8);
  }
}

static void w_array(Writer *w, size_t n) {
  if (n < 16) {
    w_byte(w, (uint8_t)(0x90 + n));
  } else {
    w_byte(w, 0xdc);
    w_be(w, n, 2);
  }
}

static void w_bin(Writer *w, const uint8_t *data, size_t n) {
  if (n < 256) {
    w_byte(w, 0xc4);
    w_be(w, n, 1);
  } else if (n < 65536) {
    w_byte(w, 0xc5);
    w_be(w, n, 2);
  } else {
    w_byte(w, 0xc6);
    w_be(w, n, 4);
  }
  if (n > w->cap - w->len) {
    w->overflow = true;
    return;
  }
  if (n != 0) {
    memcpy(w->data + w->len, data, n);
    w->len += n;
  }
}

static void w_str(Writer *w, const char *s) {
  w_bin(w, (const uint8_t *)s, strlen(s));
}

// Minimal MessagePack reader for the subset emitted by the engine.
typedef struct Reader {
  const uint8_t *data;
  size_t len;
  size_t pos;
} Reader;

static bool r_byte(Reader *r, uint8_t *out) {
  if (r->data == NULL || r->pos >= r->len) {
    return false;
  }
  *out = r->data[r->pos++];
  return true;
}

static bool r_be(Reader *r, size_t n, uint64_t *out) {
  if (r->data == NULL || n > r->len - r->pos) {
    return false;
  }
  uint64_t v = 0;
  for (size_t i = 0; i < n; ++i) {
    v = (v << 8) | r->data[r->pos++];
  }
  *out = v;
  return true;
}

static bool r_nil(Reader *r) {
  if (r->data != NULL && r->pos < r->len && r->data[r->pos] == 0xc0) {
    r->pos++;
    return true;
  }
  return false;
}

static bool r_bool(Reader *r, bool *out) {
  uint8_t tag = 0;
  if (!r_byte(r, &tag)) {
    return false;
  }
  if (tag == 0xc2) {
    *out = false;
    return true;
  }
  if (tag == 0xc3) {
    *out = true;
    return true;
  }
  return false;
}

static bool r_uint(Reader *r, uint64_t *out) {
  uint8_t tag = 0;
  if (!r_byte(r, &tag)) {
    return false;
  }
  if (tag < 128) {
    *out = tag;
    return true;
  }
  if (tag == 0xcc) return r_be(r, 1, out);
  if (tag == 0xcd) return r_be(r, 2, out);
  if (tag == 0xce) return r_be(r, 4, out);
  if (tag == 0xcf) return r_be(r, 8, out);
  return false;
}

static bool r_due(Reader *r, bool *has_due, uint64_t *due) {
  if (r_nil(r)) {
    *has_due = false;
    *due = 0;
    return true;
  }
  if (r_uint(r, due)) {
    *has_due = true;
    return true;
  }
  return false;
}

static bool r_array(Reader *r, size_t *count) {
  uint8_t tag = 0;
  uint64_t n = 0;
  if (!r_byte(r, &tag)) {
    return false;
  }
  if (tag >= 0x90 && tag < 0xa0) {
    n = (uint64_t)(tag - 0x90);
  } else if (tag == 0xdc) {
    if (!r_be(r, 2, &n)) return false;
  } else if (tag == 0xdd) {
    if (!r_be(r, 4, &n)) return false;
  } else {
    return false;
  }
  if (n > r->len - r->pos) {
    return false;
  }
  *count = (size_t)n;
  return true;
}

static bool r_bin(Reader *r, const uint8_t **out, size_t *size) {
  uint8_t tag = 0;
  uint64_t n = 0;
  if (!r_byte(r, &tag)) {
    return false;
  }
  if (tag == 0xc4) {
    if (!r_be(r, 1, &n)) return false;
  } else if (tag == 0xc5) {
    if (!r_be(r, 2, &n)) return false;
  } else if (tag == 0xc6) {
    if (!r_be(r, 4, &n)) return false;
  } else {
    return false;
  }
  if (n > r->len - r->pos) {
    return false;
  }
  *out = r->data + r->pos;
  *size = (size_t)n;
  r->pos += (size_t)n;
  return true;
}

static bool r_skip(Reader *r, int depth) {
  if (depth <= 0 || r->data == NULL || r->pos >= r->len) {
    return false;
  }
  const uint8_t tag = r->data[r->pos];
  if (tag == 0xc0) return r_nil(r);
  if (tag == 0xc2 || tag == 0xc3) {
    bool b = false;
    return r_bool(r, &b);
  }
  if (tag < 128 || (tag >= 0xcc && tag <= 0xcf)) {
    uint64_t v = 0;
    return r_uint(r, &v);
  }
  if (tag >= 0xc4 && tag <= 0xc6) {
    const uint8_t *p = NULL;
    size_t n = 0;
    return r_bin(r, &p, &n);
  }
  size_t count = 0;
  if (!r_array(r, &count)) {
    return false;
  }
  for (size_t i = 0; i < count; ++i) {
    if (!r_skip(r, depth - 1)) return false;
  }
  return true;
}

static bool r_res_tag(Reader *r, bool want_ok) {
  size_t n = 0;
  bool ok = false;
  return r_array(r, &n) && n == 2 && r_bool(r, &ok) && ok == want_ok;
}

static bool r_ok_nil(Reader *r) { return r_res_tag(r, true) && r_nil(r); }

static bool r_ok_bin(Reader *r, const uint8_t **out, size_t *size) {
  return r_res_tag(r, true) && r_bin(r, out, size);
}

static bool r_ok_uint(Reader *r, uint64_t *out) {
  return r_res_tag(r, true) && r_uint(r, out);
}

static bool r_err(Reader *r, uint64_t *code) {
  return r_res_tag(r, false) && r_uint(r, code);
}

static bool r_step_head(Reader *r) {
  size_t n = 0;
  return r_array(r, &n) && n == 3;
}

static bool r_step_tail(Reader *r, bool *has_due, uint64_t *due,
                        size_t *out_count) {
  return r_due(r, has_due, due) && r_array(r, out_count);
}

static size_t encode_options(uint8_t *buf, size_t cap, uint64_t version,
                             uint64_t handshake, const uint8_t *save,
                             size_t save_size, const uint8_t *secret,
                             size_t secret_size) {
  Writer w = {buf, 0, cap, false};
  w_array(&w, 12);
  w_uint(&w, version);
  w_bool(&w, true);   // udp
  w_bool(&w, false);  // ipv6
  w_bool(&w, false);  // lan
  w_bool(&w, false);  // relayServer
  w_bool(&w, true);   // onionRouter
  w_bool(&w, true);   // conferences
  w_bool(&w, true);   // groups
  w_uint(&w, handshake);
  if (save != NULL) {
    w_bin(&w, save, save_size);
  } else {
    w_nil(&w);
  }
  if (secret != NULL) {
    w_bin(&w, secret, secret_size);
  } else {
    w_nil(&w);
  }
  w_uint(&w, 1000);  // clientRoom
  return w.overflow ? 0 : w.len;
}

static bool contains_bytes(const uint8_t *hay, size_t hay_len,
                           const uint8_t *needle, size_t needle_len) {
  if (hay == NULL || needle == NULL || needle_len == 0 ||
      needle_len > hay_len) {
    return false;
  }
  for (size_t i = 0; i <= hay_len - needle_len; ++i) {
    if (memcmp(hay + i, needle, needle_len) == 0) {
      return true;
    }
  }
  return false;
}

static bool parse_start(const uint8_t *data, size_t size, uint8_t pk[32],
                        uint8_t dht[32]) {
  Reader r = {data, size, 0};
  size_t n = 0;
  const uint8_t *p = NULL, *d = NULL;
  size_t pn = 0, dn = 0, outs = 0;
  bool has_due = false;
  uint64_t due = 0;
  if (!r_array(&r, &n) || n != 4) return false;
  if (!r_bin(&r, &p, &pn) || pn != 32) return false;
  if (!r_bin(&r, &d, &dn) || dn != 32) return false;
  if (!r_due(&r, &has_due, &due)) return false;
  if (!r_array(&r, &outs)) return false;
  for (size_t i = 0; i < outs; ++i) {
    if (!r_skip(&r, 4)) return false;
  }
  if (r.pos != r.len) return false;
  memcpy(pk, p, 32);
  memcpy(dht, d, 32);
  return true;
}

static uint8_t *run_step(Tox_Engine *engine, uint64_t now_us, uint64_t unix_s,
                         const uint8_t seed[32], const Writer *w,
                         size_t *out_size) {
  *out_size = 0;
  if (w->overflow) {
    return NULL;
  }
  uint8_t *out = NULL;
  const Tox_Engine_Status status =
      tox_engine_step(engine, now_us, unix_s, seed, 32, w->data, w->len, &out,
                      out_size);
  if (status != TOX_ENGINE_OK || out == NULL || *out_size == 0) {
    tox_engine_free(out);
    *out_size = 0;
    return NULL;
  }
  return out;
}

static bool export_secret(Tox_Engine *engine, uint64_t now_us, uint64_t unix_s,
                          const uint8_t seed[32], uint8_t sk[32]) {
  const uint8_t req[] = {0x91, 94};
  uint8_t *out = NULL;
  size_t out_size = 0;
  const Tox_Engine_Status status = tox_engine_step(
      engine, now_us, unix_s, seed, 32, req, sizeof req, &out, &out_size);
  Reader r = {out, out_size, 0};
  const uint8_t *s = NULL;
  size_t sn = 0, outs = 0;
  bool has_due = false;
  uint64_t due = 0;
  const bool ok = status == TOX_ENGINE_OK && out != NULL && r_step_head(&r) &&
                  r_bin(&r, &s, &sn) && sn == 32 &&
                  r_step_tail(&r, &has_due, &due, &outs);
  if (ok) {
    memcpy(sk, s, 32);
  }
  tox_engine_free(out);
  return ok;
}

static bool first_datagram(const uint8_t *resp, size_t resp_size,
                           const uint8_t ip[4], uint64_t want_port,
                           const uint8_t **pkt_out, size_t *pkt_len_out) {
  Reader r = {resp, resp_size, 0};
  bool has_due = false;
  uint64_t due = 0;
  size_t outs = 0;
  bool ok = r_step_head(&r) && r_nil(&r) &&
            r_step_tail(&r, &has_due, &due, &outs);
  for (size_t i = 0; ok && i < outs; ++i) {
    size_t fields = 0;
    uint64_t tag = 0;
    ok = r_array(&r, &fields) && fields >= 1 && r_uint(&r, &tag);
    if (ok && tag == 0 && fields == 4) {
      const uint8_t *dst = NULL, *pkt = NULL;
      size_t dst_len = 0, pkt_len = 0;
      uint64_t port = 0;
      ok = r_bin(&r, &dst, &dst_len) && r_uint(&r, &port) &&
           r_bin(&r, &pkt, &pkt_len);
      if (ok && dst_len == 4 && memcmp(dst, ip, 4) == 0 && port == want_port &&
          pkt_len > 0) {
        *pkt_out = pkt;
        *pkt_len_out = pkt_len;
        return true;
      }
    } else {
      for (size_t j = 1; ok && j < fields; ++j) ok = r_skip(&r, 4);
    }
  }
  return false;
}

static void check_start_fails(const char *name, const uint8_t *opts,
                              size_t opts_size, uint64_t now_us,
                              uint64_t unix_s, const uint8_t *seed,
                              size_t seed_size) {
  uint8_t dummy = 0;
  uint8_t *out = &dummy;
  size_t out_size = 99;
  Tox_Engine *e = tox_engine_start(opts, opts_size, now_us, unix_s, seed,
                                   seed_size, &out, &out_size);
  check(name, e == NULL && out == NULL && out_size == 0);
  if (e != NULL) {
    tox_engine_free(out);
    tox_engine_stop(e, now_us, unix_s, NULL, 0, NULL);
  }
}

static void check_step_fails(const char *name, Tox_Engine *engine,
                             uint64_t now_us, uint64_t unix_s,
                             const uint8_t *seed, size_t seed_size,
                             const uint8_t *input, size_t input_size) {
  uint8_t dummy = 0;
  uint8_t *out = &dummy;
  size_t out_size = 99;
  const Tox_Engine_Status status =
      tox_engine_step(engine, now_us, unix_s, seed, seed_size, input,
                      input_size, &out, &out_size);
  check(name, status == TOX_ENGINE_BAD_INPUT && out == NULL && out_size == 0);
  if (out != &dummy) {
    tox_engine_free(out);
  }
}

typedef struct Turn {
  Tox_Engine *engine;
  uint64_t now_us;
  bool ok;
} Turn;

// Run some steps on another thread. The engine has to work on all of them.
static void *run_turn(void *arg) {
  Turn *turn = (Turn *)arg;
  const uint8_t tick[] = {0x91, 0};
  uint8_t seed[32];
  memset(seed, 3, sizeof seed);
  turn->ok = true;
  for (int i = 0; i < 100; ++i) {
    uint8_t *out = NULL;
    size_t size = 0;
    turn->now_us += 1000000;
    if (tox_engine_step(turn->engine, turn->now_us, turn->now_us / 1000000,
                        seed, sizeof seed, tick, sizeof tick, &out,
                        &size) != TOX_ENGINE_OK) {
      turn->ok = false;
    }
    tox_engine_free(out);
  }
  return NULL;
}

static void check_threads(const uint8_t *opts, size_t opts_len,
                          uint64_t now_us) {
  uint8_t seed[32];
  memset(seed, 4, sizeof seed);
  uint8_t *out = NULL;
  size_t size = 0;
  Turn turn = {NULL, now_us, true};
  turn.engine = tox_engine_start(opts, opts_len, now_us, now_us / 1000000,
                                 seed, sizeof seed, &out, &size);
  tox_engine_free(out);
  check("start for several threads", turn.engine != NULL);
  bool ok = true;
  for (int i = 0; i < 8; ++i) {
    pthread_t thread;
    if (pthread_create(&thread, NULL, run_turn, &turn) != 0) {
      ok = false;
      break;
    }
    pthread_join(thread, NULL);
    ok = ok && turn.ok;
    run_turn(&turn);
    ok = ok && turn.ok;
  }
  check("steps on several threads", ok);
  tox_engine_free(tox_engine_stop(turn.engine, turn.now_us,
                                  turn.now_us / 1000000, seed, sizeof seed,
                                  &size));
}

int main(void) {
  const uint64_t unix_s = 1700000000ULL;
  const uint64_t now_us = unix_s * 1000000ULL;
  uint8_t seed[32];
  memset(seed, 7, sizeof seed);

  check("init", tox_engine_init());
  check("init idempotent", tox_engine_init());
  check("version", tox_engine_version() == TOX_ENGINE_VERSION);

  // NULL-safety checks.
  tox_engine_free(NULL);
  {
    size_t n = 42;
    check("stop NULL",
          tox_engine_stop(NULL, now_us, unix_s, seed, sizeof seed, &n) ==
                  NULL &&
              n == 0);
    check("stop NULL out_size",
          tox_engine_stop(NULL, now_us, unix_s, seed, sizeof seed, NULL) ==
              NULL);
  }

  // Invalid start calls.
  uint8_t opts[128];
  const size_t opts_len =
      encode_options(opts, sizeof opts, TOX_ENGINE_VERSION, 0, NULL, 0, NULL, 0);
  check("encode options", opts_len > 0);
  check_start_fails("start NULL options", NULL, 4, now_us, unix_s, seed, 32);
  check_start_fails("start empty options", opts, 0, now_us, unix_s, seed, 32);
  check_start_fails("start NULL seed", opts, opts_len, now_us, unix_s, NULL, 32);
  check_start_fails("start short seed", opts, opts_len, now_us, unix_s, seed, 5);
  {
    uint8_t *out = NULL;
    size_t n = 99;
    check("start NULL out",
          tox_engine_start(opts, opts_len, now_us, unix_s, seed, 32, NULL,
                           &n) == NULL &&
              n == 0);
    check("start NULL out_size",
          tox_engine_start(opts, opts_len, now_us, unix_s, seed, 32, &out,
                           NULL) == NULL &&
              out == NULL);
  }
  {
    uint8_t bad[128];
    size_t n = encode_options(bad, sizeof bad, 0, 0, NULL, 0, NULL, 0);
    check_start_fails("start version 0", bad, n, now_us, unix_s, seed, 32);
    n = encode_options(bad, sizeof bad, 2, 0, NULL, 0, NULL, 0);
    check_start_fails("start version 2", bad, n, now_us, unix_s, seed, 32);
    n = encode_options(bad, sizeof bad, TOX_ENGINE_VERSION, 9, NULL, 0, NULL, 0);
    check_start_fails("start bad handshake", bad, n, now_us, unix_s, seed, 32);
    n = encode_options(bad, sizeof bad, TOX_ENGINE_VERSION, 0, NULL, 0, seed, 5);
    check_start_fails("start short secret", bad, n, now_us, unix_s, seed, 32);
    n = encode_options(bad, sizeof bad, TOX_ENGINE_VERSION, 0, seed, 4, seed, 32);
    check_start_fails("start save and secret", bad, n, now_us, unix_s, seed, 32);
    const uint8_t short_arr[] = {0x91, 1};
    check_start_fails("start short array", short_arr, sizeof short_arr, now_us,
                      unix_s, seed, 32);
    memcpy(bad, opts, opts_len);
    bad[opts_len] = 0xc0;
    check_start_fails("start trailing byte", bad, opts_len + 1, now_us, unix_s,
                      seed, 32);
  }

  check_threads(opts, opts_len, now_us);

  // Start a fresh engine.
  uint8_t *start_out = NULL;
  size_t start_size = 0;
  Tox_Engine *engine = tox_engine_start(opts, opts_len, now_us, unix_s, seed,
                                        sizeof seed, &start_out, &start_size);
  check("start", engine != NULL && start_out != NULL && start_size > 0);
  uint8_t pk[32] = {0}, sk[32] = {0}, dht[32] = {0};
  check("start reply", parse_start(start_out, start_size, pk, dht));
  if (engine == NULL) {
    tox_engine_free(start_out);
    return 1;
  }
  const bool got_sk = export_secret(engine, now_us, unix_s, seed, sk);
  check("export secret key", got_sk);
  check("start omits generated secret",
        got_sk && !contains_bytes(start_out, start_size, sk, sizeof sk));
  tox_engine_free(start_out);

  // Restoring from the same secret key yields the same identity key without
  // echoing the secret in the startup reply.
  memset(seed, 9, sizeof seed);
  uint8_t opts2[128];
  const size_t opts2_len = encode_options(opts2, sizeof opts2,
                                          TOX_ENGINE_VERSION, 0, NULL, 0, sk, 32);
  Tox_Engine *again = tox_engine_start(opts2, opts2_len, now_us, unix_s, seed,
                                       sizeof seed, &start_out, &start_size);
  uint8_t pk2[32] = {0}, sk2[32] = {0}, dht2[32] = {0};
  check("restored start",
        again != NULL && parse_start(start_out, start_size, pk2, dht2) &&
            memcmp(pk, pk2, 32) == 0);
  check("start omits supplied secret",
        again != NULL && !contains_bytes(start_out, start_size, sk, sizeof sk));
  tox_engine_free(start_out);
  check("restored export secret",
        again != NULL && export_secret(again, now_us, unix_s, seed, sk2) &&
            memcmp(sk, sk2, 32) == 0);

  // Invalid step calls return TOX_ENGINE_BAD_INPUT and leave the engine usable.
  {
    const uint8_t tick_req[] = {0x91, 0};
    const uint8_t unknown_op[] = {0x91, 127};
    const uint8_t extra_arg[] = {0x92, 51, 0xc3};
    const uint8_t export_extra[] = {0x92, 94, 0xc3};
    const uint8_t trailing[] = {0x91, 51, 0xc0};
    const uint8_t huge_arr[] = {0xdd, 0xff, 0xff, 0xff, 0xff, 51};
    const uint8_t status_256[] = {0x92, 66, 0xcd, 0x01, 0x00};
    uint8_t dummy = 0;
    uint8_t *null_out = &dummy;
    size_t null_size = 99;
    check_step_fails("step NULL engine", NULL, now_us, unix_s, seed, 32,
                     tick_req, sizeof tick_req);
    check("step NULL out",
          tox_engine_step(engine, now_us, unix_s, seed, 32, tick_req,
                          sizeof tick_req, NULL, &null_size) ==
                  TOX_ENGINE_BAD_INPUT &&
              null_size == 0);
    check("step NULL out_size",
          tox_engine_step(engine, now_us, unix_s, seed, 32, tick_req,
                          sizeof tick_req, &null_out, NULL) ==
                  TOX_ENGINE_BAD_INPUT &&
              null_out == NULL);
    check_step_fails("step NULL seed", engine, now_us, unix_s, NULL, 32,
                     tick_req, sizeof tick_req);
    check_step_fails("step short seed", engine, now_us, unix_s, seed, 5,
                     tick_req, sizeof tick_req);
    check_step_fails("step NULL input", engine, now_us, unix_s, seed, 32, NULL,
                     1);
    check_step_fails("step empty input", engine, now_us, unix_s, seed, 32,
                     tick_req, 0);
    check_step_fails("step unknown op", engine, now_us, unix_s, seed, 32,
                     unknown_op, sizeof unknown_op);
    check_step_fails("step extra arg", engine, now_us, unix_s, seed, 32,
                     extra_arg, sizeof extra_arg);
    check_step_fails("step export extra arg", engine, now_us, unix_s, seed, 32,
                     export_extra, sizeof export_extra);
    check_step_fails("step trailing byte", engine, now_us, unix_s, seed, 32,
                     trailing, sizeof trailing);
    check_step_fails("step huge array32", engine, now_us, unix_s, seed, 32,
                     huge_arr, sizeof huge_arr);
    check_step_fails("step status 256", engine, now_us, unix_s, seed, 32,
                     status_256, sizeof status_256);
  }

  uint8_t req[2048];
  uint8_t *resp = NULL;
  size_t resp_size = 0;
  bool has_due = false;
  uint64_t due = 0;
  size_t outs = 0;

  // Address and nospam (ops 60, 61, 62).
  uint8_t addr_nospam[4] = {0};
  {
    Writer w = {req, 0, sizeof req, false};
    w_array(&w, 1);
    w_uint(&w, 60);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    Reader r = {resp, resp_size, 0};
    const uint8_t *addr = NULL;
    size_t addr_len = 0;
    const bool ok = r_step_head(&r) && r_bin(&r, &addr, &addr_len) &&
                    addr_len == 38 && memcmp(addr, pk, 32) == 0 &&
                    r_step_tail(&r, &has_due, &due, &outs);
    check("address", ok);
    if (ok) memcpy(addr_nospam, addr + 32, 4);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 1);
    w_uint(&w, 61);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    const uint8_t *ns = NULL;
    size_t ns_len = 0;
    check("nospam", r_step_head(&r) && r_bin(&r, &ns, &ns_len) && ns_len == 4 &&
                        memcmp(ns, addr_nospam, 4) == 0);
    tox_engine_free(resp);

    const uint8_t new_ns[4] = {9, 9, 9, 9};
    bool b = false;
    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 62);
    w_bin(&w, new_ns, 1);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("bad nospam", r_step_head(&r) && r_bool(&r, &b) && !b);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 62);
    w_bin(&w, new_ns, 4);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("set nospam", r_step_head(&r) && r_bool(&r, &b) && b);
    tox_engine_free(resp);
  }

  // Tick (op 0) with no peers; any next deadline must advance past `now_us`.
  {
    Writer w = {req, 0, sizeof req, false};
    w_array(&w, 1);
    w_uint(&w, 0);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    Reader r = {resp, resp_size, 0};
    const bool ok = r_step_head(&r) && r_nil(&r) &&
                    r_step_tail(&r, &has_due, &due, &outs);
    check("tick", ok && outs == 0);
    check("tick advances due", ok && (!has_due || due > now_us));
    tox_engine_free(resp);
  }

  // Check connection status with op 63 and status text with op 91.
  {
    Writer w = {req, 0, sizeof req, false};
    w_array(&w, 1);
    w_uint(&w, 63);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    Reader r = {resp, resp_size, 0};
    uint64_t st = 99;
    check("not connected", r_step_head(&r) && r_uint(&r, &st) && st == 0);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 1);
    w_uint(&w, 91);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    const uint8_t *txt = NULL;
    size_t txt_len = 0;
    check("status text", r_step_head(&r) && r_bin(&r, &txt, &txt_len) &&
                             txt_len >= 6 && memcmp(txt, "table ", 6) == 0);
    tox_engine_free(resp);
  }

  // Check that bootstrap op 2 emits a UDP datagram with tag 0, and that
  // repeating the same seed across two steps emits distinct datagrams.
  const uint8_t ip[4] = {127, 0, 0, 1};
  {
    Writer w = {req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 2);
    w_bin(&w, ip, sizeof ip);
    w_uint(&w, 33445);
    w_bin(&w, dht2, 32);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    size_t resp2_size = 0;
    uint8_t *resp2 = run_step(engine, now_us, unix_s, seed, &w, &resp2_size);
    const uint8_t *pkt1 = NULL, *pkt2 = NULL;
    size_t pkt1_len = 0, pkt2_len = 0;
    const bool ok1 =
        first_datagram(resp, resp_size, ip, 33445, &pkt1, &pkt1_len);
    const bool ok2 =
        first_datagram(resp2, resp2_size, ip, 33445, &pkt2, &pkt2_len);
    check("bootstrap", ok1);
    check("bootstrap repeated seed distinct",
          ok1 && ok2 &&
              (pkt1_len != pkt2_len || memcmp(pkt1, pkt2, pkt1_len) != 0));
    tox_engine_free(resp2);
    tox_engine_free(resp);
  }

  // Add TCP relay (op 3), streamWritable (op 7), and streamClosed (op 6).
  {
    Writer w = {req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 3);
    w_bin(&w, ip, sizeof ip);
    w_uint(&w, 33445);
    w_bin(&w, dht2, 32);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    Reader r = {resp, resp_size, 0};
    bool ok = r_step_head(&r) && r_nil(&r) &&
              r_step_tail(&r, &has_due, &due, &outs);
    bool saw_connect = false, saw_write = false;
    uint64_t stream_num = 0;
    for (size_t i = 0; ok && i < outs; ++i) {
      size_t fields = 0;
      uint64_t tag = 0;
      ok = r_array(&r, &fields) && fields >= 1 && r_uint(&r, &tag);
      if (ok && tag == 16 && fields == 4) {
        const uint8_t *dst = NULL;
        size_t dst_len = 0;
        uint64_t port = 0;
        ok = r_uint(&r, &stream_num) && r_bin(&r, &dst, &dst_len) &&
             r_uint(&r, &port);
        saw_connect = ok && dst_len == 4 && port == 33445;
      } else if (ok && tag == 17 && fields == 4) {
        bool accepted = true;
        uint64_t num = 0;
        const uint8_t *bytes = NULL;
        size_t bytes_len = 0;
        ok = r_bool(&r, &accepted) && r_uint(&r, &num) &&
             r_bin(&r, &bytes, &bytes_len);
        if (ok && saw_connect && !accepted && num == stream_num &&
            bytes_len > 0) {
          saw_write = true;
        }
      } else {
        for (size_t j = 1; ok && j < fields; ++j) ok = r_skip(&r, 4);
      }
    }
    check("relay connect and handshake", ok && saw_connect && saw_write);
    check("relay schedules deadline", ok && has_due);
    tox_engine_free(resp);

    for (int writable = 0; writable <= 1; ++writable) {
      w = (Writer){req, 0, sizeof req, false};
      w_array(&w, 4);
      w_uint(&w, 7);
      w_bool(&w, false);
      w_uint(&w, stream_num);
      w_bool(&w, writable != 0);
      resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
      r = (Reader){resp, resp_size, 0};
      check(writable ? "stream writable" : "stream blocked",
            r_step_head(&r) && r_nil(&r));
      tox_engine_free(resp);
    }

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 3);
    w_uint(&w, 6);
    w_bool(&w, false);
    w_uint(&w, stream_num);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("stream closed", r_step_head(&r) && r_nil(&r));
    tox_engine_free(resp);
  }

  // Profile setters and getters (ops 64..69).
  {
    bool b = false;
    const uint8_t *txt = NULL;
    size_t txt_len = 0;
    uint64_t st = 99;
    uint64_t code = 99;
    uint8_t long_buf[1008];
    memset(long_buf, 'A', sizeof long_buf);

    Writer w = {req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 64);
    w_bin(&w, long_buf, 129);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    Reader r = {resp, resp_size, 0};
    check("set name too long",
          r_step_head(&r) && r_err(&r, &code) && code == 0);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 64);
    w_str(&w, "host");
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("set name", r_step_head(&r) && r_ok_nil(&r));
    tox_engine_free(resp);

    // Rejected calls must not mutate the profile or increment node metrics.
    Writer mw = {req, 0, sizeof req, false};
    w_array(&mw, 1);
    w_uint(&mw, 93);
    size_t before_size = 0;
    uint8_t *before = run_step(engine, now_us, unix_s, seed, &mw, &before_size);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 3);
    w_uint(&w, 64);
    w_str(&w, "nope");
    w_bool(&w, true);
    check_step_fails("bad set name extra arg", engine, now_us, unix_s, seed, 32,
                     w.data, w.len);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 64);
    w_str(&w, "nope");
    check_step_fails("bad set name NULL seed", engine, now_us, unix_s, NULL, 32,
                     w.data, w.len);

    mw = (Writer){req, 0, sizeof req, false};
    w_array(&mw, 1);
    w_uint(&mw, 93);
    size_t after_size = 0;
    uint8_t *after = run_step(engine, now_us, unix_s, seed, &mw, &after_size);
    check("bad input keeps measures",
          before != NULL && after != NULL && before_size == after_size &&
              memcmp(before, after, before_size) == 0);
    tox_engine_free(before);
    tox_engine_free(after);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 1);
    w_uint(&w, 67);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("get name", r_step_head(&r) && r_bin(&r, &txt, &txt_len) &&
                          txt_len == 4 && memcmp(txt, "host", 4) == 0);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 65);
    w_bin(&w, long_buf, sizeof long_buf);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("set status message too long",
          r_step_head(&r) && r_err(&r, &code) && code == 0);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 65);
    w_str(&w, "ready");
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("set status message", r_step_head(&r) && r_ok_nil(&r));
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 1);
    w_uint(&w, 68);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("get status message", r_step_head(&r) && r_bin(&r, &txt, &txt_len) &&
                                    txt_len == 5 &&
                                    memcmp(txt, "ready", 5) == 0);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 66);
    w_uint(&w, 1);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("set status", r_step_head(&r) && r_bool(&r, &b) && b);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 66);
    w_uint(&w, 9);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("bad status", r_step_head(&r) && r_bool(&r, &b) && !b);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 1);
    w_uint(&w, 69);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("get status", r_step_head(&r) && r_uint(&r, &st) && st == 1);
    tox_engine_free(resp);
  }

  // Contacts, files, and conference join errors (ops 12, 70..80, 85..87).
  {
    uint8_t other[32];
    uint8_t stranger[32];
    memset(other, 5, sizeof other);
    memset(stranger, 42, sizeof stranger);
    uint64_t code = 99;
    bool b = false;

    Writer w = {req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 71);
    w_bin(&w, pk2, 5);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    Reader r = {resp, resp_size, 0};
    check("bad contact key", r_step_head(&r) && r_err(&r, &code) && code == 5);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 71);
    w_bin(&w, pk, 32);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("own contact key", r_step_head(&r) && r_err(&r, &code) && code == 2);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 75);
    w_bin(&w, other, 32);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("no contact yet", r_step_head(&r) && r_bool(&r, &b) && !b);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 71);
    w_bin(&w, other, 32);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("contact added", r_step_head(&r) && r_ok_nil(&r));
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 71);
    w_bin(&w, other, 32);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("contact already added",
          r_step_head(&r) && r_err(&r, &code) && code == 3);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 75);
    w_bin(&w, other, 32);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("contact known", r_step_head(&r) && r_bool(&r, &b) && b);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 76);
    w_bin(&w, other, 32);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("contact offline", r_step_head(&r) && r_uint(&r, &code) && code == 0);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 1);
    w_uint(&w, 79);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    size_t count = 0, klen = 0;
    const uint8_t *k = NULL;
    check("contacts list", r_step_head(&r) && r_array(&r, &count) &&
                               count == 1 && r_bin(&r, &k, &klen) &&
                               klen == 32 && memcmp(k, other, 32) == 0);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 80);
    w_bin(&w, other, 32);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("contact info", r_step_head(&r) && r_array(&r, &count) && count == 7);
    tox_engine_free(resp);

    // Stranger (0 = unknownContact) and offline contact (1 = offline).
    const uint8_t *targets[2] = {stranger, other};
    const uint8_t custom[2] = {160, 1};
    const uint8_t file_id[32] = {0};
    for (size_t i = 0; i < 2; ++i) {
      const uint64_t want = (uint64_t)i;
      w = (Writer){req, 0, sizeof req, false};
      w_array(&w, 4);
      w_uint(&w, 73);
      w_bin(&w, targets[i], 32);
      w_bool(&w, false);
      w_str(&w, "hi");
      resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
      r = (Reader){resp, resp_size, 0};
      code = 99;
      check(i == 0 ? "sendMessage stranger" : "sendMessage offline",
            r_step_head(&r) && r_err(&r, &code) && code == want);
      tox_engine_free(resp);

      w = (Writer){req, 0, sizeof req, false};
      w_array(&w, 3);
      w_uint(&w, 77);
      w_bin(&w, targets[i], 32);
      w_bin(&w, custom, sizeof custom);
      resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
      r = (Reader){resp, resp_size, 0};
      code = 99;
      check(i == 0 ? "sendReliable stranger" : "sendReliable offline",
            r_step_head(&r) && r_err(&r, &code) && code == want);
      tox_engine_free(resp);

      w = (Writer){req, 0, sizeof req, false};
      w_array(&w, 6);
      w_uint(&w, 85);
      w_bin(&w, targets[i], 32);
      w_uint(&w, 0);
      w_uint(&w, 4);
      w_bin(&w, file_id, sizeof file_id);
      w_str(&w, "f");
      resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
      r = (Reader){resp, resp_size, 0};
      code = 99;
      check(i == 0 ? "fileSend stranger" : "fileSend offline",
            r_step_head(&r) && r_err(&r, &code) && code == want);
      tox_engine_free(resp);

      w = (Writer){req, 0, sizeof req, false};
      w_array(&w, 6);
      w_uint(&w, 86);
      w_bin(&w, targets[i], 32);
      w_bool(&w, false);
      w_uint(&w, 1);
      w_uint(&w, 0);
      w_uint(&w, 0);
      resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
      r = (Reader){resp, resp_size, 0};
      code = 99;
      check(i == 0 ? "fileControl stranger" : "fileControl offline",
            r_step_head(&r) && r_err(&r, &code) && code == want);
      tox_engine_free(resp);

      w = (Writer){req, 0, sizeof req, false};
      w_array(&w, 5);
      w_uint(&w, 87);
      w_bin(&w, targets[i], 32);
      w_uint(&w, 1);
      w_uint(&w, 0);
      w_str(&w, "x");
      resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
      r = (Reader){resp, resp_size, 0};
      code = 99;
      check(i == 0 ? "fileSendChunk stranger" : "fileSendChunk offline",
            r_step_head(&r) && r_err(&r, &code) && code == want);
      tox_engine_free(resp);
    }

    // contactAdd (op 70) returns [true, pk] on success and [false, 5] on bad ID.
    uint8_t peer_seed[32];
    memset(peer_seed, 13, sizeof peer_seed);
    uint8_t *peer_out = NULL;
    size_t peer_out_size = 0;
    Tox_Engine *peer = tox_engine_start(opts, opts_len, now_us, unix_s,
                                        peer_seed, sizeof peer_seed, &peer_out,
                                        &peer_out_size);
    uint8_t peer_pk[32] = {0}, peer_dht[32] = {0}, peer_addr[38] = {0};
    bool got_peer =
        peer != NULL && parse_start(peer_out, peer_out_size, peer_pk, peer_dht);
    tox_engine_free(peer_out);
    if (got_peer) {
      w = (Writer){req, 0, sizeof req, false};
      w_array(&w, 1);
      w_uint(&w, 60);
      resp = run_step(peer, now_us, unix_s, peer_seed, &w, &resp_size);
      r = (Reader){resp, resp_size, 0};
      const uint8_t *a = NULL;
      size_t alen = 0;
      got_peer = r_step_head(&r) && r_bin(&r, &a, &alen) && alen == 38;
      if (got_peer) memcpy(peer_addr, a, 38);
      tox_engine_free(resp);
    }
    if (peer != NULL) {
      size_t ssz = 0;
      tox_engine_free(tox_engine_stop(peer, now_us, unix_s, peer_seed,
                                      sizeof peer_seed, &ssz));
    }
    check("peer address for contactAdd", got_peer);
    if (got_peer) {
      w = (Writer){req, 0, sizeof req, false};
      w_array(&w, 3);
      w_uint(&w, 70);
      w_bin(&w, peer_addr, sizeof peer_addr);
      w_str(&w, "hi");
      resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
      r = (Reader){resp, resp_size, 0};
      const uint8_t *added_pk = NULL;
      size_t added_len = 0;
      check("contactAdd ok", r_step_head(&r) &&
                                 r_ok_bin(&r, &added_pk, &added_len) &&
                                 added_len == 32 &&
                                 memcmp(added_pk, peer_pk, 32) == 0);
      tox_engine_free(resp);

      peer_addr[0] ^= 1u;
      w = (Writer){req, 0, sizeof req, false};
      w_array(&w, 3);
      w_uint(&w, 70);
      w_bin(&w, peer_addr, sizeof peer_addr);
      w_str(&w, "hi");
      resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
      r = (Reader){resp, resp_size, 0};
      code = 99;
      check("contactAdd bad Tox ID",
            r_step_head(&r) && r_err(&r, &code) && code == 5);
      tox_engine_free(resp);
    }

    // conferenceJoin (op 12) cookie errors.
    uint8_t cookie[35] = {0};
    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 3);
    w_uint(&w, 12);
    w_bin(&w, other, 32);
    w_bin(&w, cookie, 3);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("conferenceJoin badCookie",
          r_step_head(&r) && r_err(&r, &code) && code == 3);
    tox_engine_free(resp);

    cookie[2] = 2;
    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 3);
    w_uint(&w, 12);
    w_bin(&w, other, 32);
    w_bin(&w, cookie, sizeof cookie);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("conferenceJoin wrongType",
          r_step_head(&r) && r_err(&r, &code) && code == 10);
    tox_engine_free(resp);
  }

  // Groups (ops 30..33, 35, 36, 51, 52, 54, 55) and strict bounds (41, 46, 49).
  {
    uint8_t gid[32] = {0};
    uint8_t unknown_gid[32];
    memset(unknown_gid, 98, sizeof unknown_gid);
    uint8_t long_buf[1373];
    memset(long_buf, 'A', sizeof long_buf);
    uint64_t code = 99;
    Writer w = {req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 30);
    w_bool(&w, true);
    w_str(&w, "club");
    w_str(&w, "me");
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    Reader r = {resp, resp_size, 0};
    const uint8_t *g = NULL;
    size_t glen = 0;
    const bool created =
        r_step_head(&r) && r_ok_bin(&r, &g, &glen) && glen == 32;
    check("new group has key", created);
    if (created) memcpy(gid, g, 32);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 1);
    w_uint(&w, 51);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    size_t count = 0;
    check("group is in list", r_step_head(&r) && r_array(&r, &count) &&
                                  count == 1 && r_bin(&r, &g, &glen) &&
                                  glen == 32 && memcmp(g, gid, 32) == 0);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 52);
    w_bin(&w, gid, 32);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    const uint8_t *name = NULL;
    size_t nlen = 0;
    check("group has name", r_step_head(&r) && r_array(&r, &count) &&
                                count == 12 && r_bin(&r, &name, &nlen) &&
                                nlen == 4 && memcmp(name, "club", 4) == 0);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 3);
    w_uint(&w, 41);
    w_bin(&w, gid, 32);
    w_uint(&w, 256);
    check_step_fails("group status 256", engine, now_us, unix_s, seed, 32,
                     w.data, w.len);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 3);
    w_uint(&w, 46);
    w_bin(&w, gid, 32);
    w_uint(&w, 65536);
    check_step_fails("group peer limit 65536", engine, now_us, unix_s, seed, 32,
                     w.data, w.len);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 3);
    w_uint(&w, 49);
    w_bin(&w, gid, 32);
    w_uint(&w, 3);
    check_step_fails("group voice 3", engine, now_us, unix_s, seed, 32, w.data,
                     w.len);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 54);
    w_bin(&w, gid, 32);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    const uint8_t *gsave = NULL;
    size_t gsave_len = 0;
    check("group save one",
          r_step_head(&r) && r_bin(&r, &gsave, &gsave_len) && gsave_len > 0);
    tox_engine_free(resp);

    // groupSendMessage (op 36): ok, empty (4), tooLong (5).
    uint64_t msg_id = 0;
    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 36);
    w_bin(&w, gid, 32);
    w_bool(&w, false);
    w_str(&w, "hello");
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("groupSendMessage ok", r_step_head(&r) && r_ok_uint(&r, &msg_id));
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 36);
    w_bin(&w, gid, 32);
    w_bool(&w, false);
    w_str(&w, "");
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("groupSendMessage empty",
          r_step_head(&r) && r_err(&r, &code) && code == 4);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 36);
    w_bin(&w, gid, 32);
    w_bool(&w, false);
    w_bin(&w, long_buf, sizeof long_buf);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("groupSendMessage tooLong",
          r_step_head(&r) && r_err(&r, &code) && code == 5);
    tox_engine_free(resp);

    // groupJoin (op 31) and groupAccept (op 32) error codes.
    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 31);
    w_bin(&w, gid, 31);
    w_str(&w, "me");
    w_str(&w, "");
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("groupJoin short key",
          r_step_head(&r) && r_err(&r, &code) && code == 8);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 31);
    w_bin(&w, unknown_gid, 32);
    w_str(&w, "");
    w_str(&w, "");
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("groupJoin empty nick",
          r_step_head(&r) && r_err(&r, &code) && code == 6);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 31);
    w_bin(&w, unknown_gid, 32);
    w_bin(&w, long_buf, 129);
    w_str(&w, "");
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("groupJoin long nick",
          r_step_head(&r) && r_err(&r, &code) && code == 6);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 31);
    w_bin(&w, unknown_gid, 32);
    w_str(&w, "me");
    w_bin(&w, long_buf, 33);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("groupJoin long password",
          r_step_head(&r) && r_err(&r, &code) && code == 7);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 31);
    w_bin(&w, gid, 32);
    w_str(&w, "me");
    w_str(&w, "");
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("groupJoin alreadyJoined",
          r_step_head(&r) && r_err(&r, &code) && code == 9);
    tox_engine_free(resp);

    const uint8_t bad_inv[3] = {1, 2, 3};
    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 5);
    w_uint(&w, 32);
    w_bin(&w, pk2, 32);
    w_bin(&w, bad_inv, sizeof bad_inv);
    w_str(&w, "me");
    w_str(&w, "");
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("groupAccept badInvite",
          r_step_head(&r) && r_err(&r, &code) && code == 8);
    tox_engine_free(resp);

    // Wrong-length grp stays BAD_INPUT on ops 33 and 55.
    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 3);
    w_uint(&w, 33);
    w_bin(&w, gid, 31);
    w_bin(&w, pk2, 32);
    check_step_fails("groupInvite short key", engine, now_us, unix_s, seed, 32,
                     w.data, w.len);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 55);
    w_bin(&w, gid, 31);
    w_str(&w, "me");
    w_str(&w, "");
    check_step_fails("groupRejoin short key", engine, now_us, unix_s, seed, 32,
                     w.data, w.len);

    // groupRejoin (op 55): unknown (0), active, and after disconnect (op 35).
    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 55);
    w_bin(&w, unknown_gid, 32);
    w_str(&w, "");
    w_str(&w, "");
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    code = 99;
    check("groupRejoin unknownGroup",
          r_step_head(&r) && r_err(&r, &code) && code == 0);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 55);
    w_bin(&w, gid, 32);
    w_str(&w, "");
    w_str(&w, "");
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("groupRejoin active", r_step_head(&r) && r_ok_nil(&r));
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 35);
    w_bin(&w, gid, 32);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("groupDisconnect", r_step_head(&r) && r_ok_nil(&r));
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 4);
    w_uint(&w, 55);
    w_bin(&w, gid, 32);
    w_str(&w, "me2");
    w_str(&w, "");
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("groupRejoin disconnected", r_step_head(&r) && r_ok_nil(&r));
    tox_engine_free(resp);
  }

  // Save and reload (op 90).
  {
    Writer w = {req, 0, sizeof req, false};
    w_array(&w, 1);
    w_uint(&w, 90);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    Reader r = {resp, resp_size, 0};
    const uint8_t *saved = NULL;
    size_t saved_len = 0;
    const bool ok =
        r_step_head(&r) && r_bin(&r, &saved, &saved_len) && saved_len > 0;
    check("save", ok);
    if (ok) {
      const size_t cap = saved_len + 64;
      uint8_t *load_opts = (uint8_t *)malloc(cap);
      if (load_opts != NULL) {
        const size_t load_len = encode_options(
            load_opts, cap, TOX_ENGINE_VERSION, 0, saved, saved_len, NULL, 0);
        uint8_t *lout = NULL;
        size_t lout_size = 0;
        Tox_Engine *loaded =
            tox_engine_start(load_opts, load_len, now_us, unix_s, seed, 32,
                             &lout, &lout_size);
        uint8_t lpk[32] = {0}, lsk[32] = {0}, ldht[32] = {0};
        check("reload save",
              loaded != NULL && parse_start(lout, lout_size, lpk, ldht) &&
                  memcmp(lpk, pk, 32) == 0);
        check("start omits saved secret",
              loaded != NULL && !contains_bytes(lout, lout_size, sk, sizeof sk));
        tox_engine_free(lout);
        if (loaded != NULL) {
          check("reloaded export secret",
                export_secret(loaded, now_us, unix_s, seed, lsk) &&
                    memcmp(lsk, sk, 32) == 0);
          Writer nw = {req, 0, sizeof req, false};
          w_array(&nw, 1);
          w_uint(&nw, 67);
          size_t nsz = 0;
          uint8_t *nresp = run_step(loaded, now_us, unix_s, seed, &nw, &nsz);
          Reader nr = {nresp, nsz, 0};
          const uint8_t *nm = NULL;
          size_t nmlen = 0;
          check("reloaded name", r_step_head(&nr) && r_bin(&nr, &nm, &nmlen) &&
                                     nmlen == 4 && memcmp(nm, "host", 4) == 0);
          tox_engine_free(nresp);
          size_t ssz = 0;
          uint8_t *sout = tox_engine_stop(loaded, now_us, unix_s, seed, 32, &ssz);
          tox_engine_free(sout);
        }
        free(load_opts);
      } else {
        check("alloc load options", false);
      }
    }
    tox_engine_free(resp);
  }

  // Check diagnostics with ops 92 and 93 and clientRoom with op 8.
  {
    size_t count = 0;
    Writer w = {req, 0, sizeof req, false};
    w_array(&w, 1);
    w_uint(&w, 92);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    Reader r = {resp, resp_size, 0};
    check("sizes", r_step_head(&r) && r_array(&r, &count));
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 1);
    w_uint(&w, 93);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("measures", r_step_head(&r) && r_array(&r, &count) && count == 6);
    tox_engine_free(resp);

    w = (Writer){req, 0, sizeof req, false};
    w_array(&w, 2);
    w_uint(&w, 8);
    w_uint(&w, 10);
    resp = run_step(engine, now_us, unix_s, seed, &w, &resp_size);
    r = (Reader){resp, resp_size, 0};
    check("clientRoom", r_step_head(&r) && r_nil(&r));
    tox_engine_free(resp);
  }

  // Stop with an invalid seed still frees `again` and returns NULL.
  {
    size_t n = 77;
    check("stop bad seed",
          tox_engine_stop(again, now_us, unix_s, NULL, 0, &n) == NULL &&
              n == 0);
  }

  // Stop with a valid seed returns a MessagePack array of shutdown outputs.
  {
    size_t n = 0;
    uint8_t *stop_out = tox_engine_stop(engine, now_us, unix_s, seed, 32, &n);
    Reader r = {stop_out, n, 0};
    size_t count = 0;
    bool ok = stop_out != NULL && r_array(&r, &count);
    for (size_t i = 0; ok && i < count; ++i) ok = r_skip(&r, 4);
    check("stop", ok && r.pos == r.len);
    tox_engine_free(stop_out);
  }

  return failed;
}
