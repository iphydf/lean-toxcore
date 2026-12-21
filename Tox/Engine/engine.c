// C wrapper for the versioned single-step Lean engine. See tox_engine.h.
#include "tox_engine.h"

#include <lean/lean.h>
#include <pthread.h>
#include <sodium.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern lean_object *initialize_Tox_Engine_Engine(uint8_t builtin);

// Exported pure Lean functions in `Tox.Engine.Engine`. Every `lean_object *`
// parameter is owned (consumed by the callee; do not mark with `@&` in Lean).
extern uint32_t lean_tox_version(lean_object *unit);
extern lean_object *lean_tox_start(lean_object *options, uint64_t now_us,
                                   uint64_t unix_s, lean_object *seed);
extern lean_object *lean_tox_step(lean_object *state, uint64_t now_us,
                                  uint64_t unix_s, lean_object *seed,
                                  lean_object *input);
extern lean_object *lean_tox_stop(lean_object *state, uint64_t now_us,
                                  uint64_t unix_s, lean_object *seed);

struct Tox_Engine {
  lean_object *state;
  pthread_t owner;
};

static pthread_once_t init_once = PTHREAD_ONCE_INIT;
static bool init_ok = false;

static void run_init(void) {
  lean_initialize_runtime_module();
  lean_object *res = initialize_Tox_Engine_Engine(1);
  init_ok = lean_io_result_is_ok(res);
  lean_dec_ref(res);
  if (init_ok) {
    lean_io_mark_end_initialization();
  }
}

bool tox_engine_init(void) {
  pthread_once(&init_once, run_init);
  return init_ok;
}

void tox_engine_thread(void) { lean_initialize_thread(); }

// Header stored immediately before every buffer returned to callers so
// `tox_engine_free` can zero the payload while keeping `max_align_t` alignment.
typedef union ReplyHeader {
  size_t size;
  max_align_t align;
} ReplyHeader;

void tox_engine_free(uint8_t *data) {
  if (data == NULL) {
    return;
  }
  uint8_t *raw = data - sizeof(ReplyHeader);
  ReplyHeader *hdr = (ReplyHeader *)(void *)raw;
  if (hdr->size != 0) {
    sodium_memzero(data, hdr->size);
  }
  free(raw);
}

uint32_t tox_engine_version(void) { return lean_tox_version(lean_box(0)); }

// Copy a validated C buffer into a fresh owned Lean ByteArray.
static lean_object *make_bytes(const uint8_t *data, size_t size) {
  lean_object *array = lean_alloc_sarray(1, size, size);
  if (size != 0) {
    memcpy(lean_sarray_cptr(array), data, size);
  }
  return array;
}

// Copy a non-empty borrowed Lean ByteArray into a header-prefixed malloc
// buffer, then zero the Lean buffer when `can_zero` holds and the array is
// exclusive. An empty ByteArray signals rejection from Lean and returns
// TOX_ENGINE_BAD_INPUT without allocating.
static Tox_Engine_Status copy_reply(b_lean_obj_arg array, bool can_zero,
                                    uint8_t **out, size_t *out_size) {
  *out = NULL;
  *out_size = 0;
  const size_t length = lean_sarray_size(array);
  if (length == 0) {
    return TOX_ENGINE_BAD_INPUT;
  }
  Tox_Engine_Status status = TOX_ENGINE_OOM;
  if (length <= SIZE_MAX - sizeof(ReplyHeader)) {
    uint8_t *raw = (uint8_t *)malloc(sizeof(ReplyHeader) + length);
    if (raw != NULL) {
      ReplyHeader *hdr = (ReplyHeader *)(void *)raw;
      hdr->size = length;
      uint8_t *data = raw + sizeof(ReplyHeader);
      memcpy(data, lean_sarray_cptr(array), length);
      *out = data;
      *out_size = length;
      status = TOX_ENGINE_OK;
    }
  }
  if (can_zero && lean_is_exclusive(array)) {
    sodium_memzero(lean_sarray_cptr(array), length);
  }
  return status;
}

// Keep `state` single-threaded (RC = 1, eligible for in-place reuse) while it
// stays on one OS thread. Mark it multi-threaded only when moved to another.
static void adopt_thread(lean_object *state, pthread_t *owner) {
  const pthread_t self = pthread_self();
  if (!pthread_equal(*owner, self)) {
    if (!lean_is_scalar(state)) {
      lean_mark_mt(state);
    }
    *owner = self;
  }
}

Tox_Engine *tox_engine_start(const uint8_t *options, size_t options_size,
                             uint64_t now_us, uint64_t unix_s,
                             const uint8_t *seed, size_t seed_size,
                             uint8_t **out, size_t *out_size) {
  if (out != NULL) {
    *out = NULL;
  }
  if (out_size != NULL) {
    *out_size = 0;
  }
  if (!init_ok || out == NULL || out_size == NULL) {
    return NULL;
  }
  if (options == NULL || options_size == 0) {
    return NULL;
  }
  if (seed == NULL || seed_size != TOX_ENGINE_SEED_SIZE) {
    return NULL;
  }

  Tox_Engine *engine = (Tox_Engine *)malloc(sizeof *engine);
  if (engine == NULL) {
    return NULL;
  }

  lean_object *opt =
      lean_tox_start(make_bytes(options, options_size), now_us, unix_s,
                     make_bytes(seed, seed_size));
  if (lean_is_scalar(opt)) {
    free(engine);
    return NULL;
  }

  lean_object *pair = lean_ctor_get(opt, 0);
  lean_object *state = lean_ctor_get(pair, 0);
  lean_object *reply = lean_ctor_get(pair, 1);
  const bool can_zero = lean_is_exclusive(opt) && lean_is_exclusive(pair);
  lean_inc(state);
  uint8_t *data = NULL;
  const Tox_Engine_Status status = copy_reply(reply, can_zero, &data, out_size);
  lean_dec_ref(opt);

  if (status != TOX_ENGINE_OK) {
    lean_dec(state);
    free(engine);
    return NULL;
  }

  engine->state = state;
  engine->owner = pthread_self();
  *out = data;
  return engine;
}

Tox_Engine_Status tox_engine_step(Tox_Engine *engine, uint64_t now_us,
                                  uint64_t unix_s, const uint8_t *seed,
                                  size_t seed_size, const uint8_t *input,
                                  size_t input_size, uint8_t **out,
                                  size_t *out_size) {
  if (out != NULL) {
    *out = NULL;
  }
  if (out_size != NULL) {
    *out_size = 0;
  }
  if (!init_ok || engine == NULL || engine->state == NULL || out == NULL ||
      out_size == NULL) {
    return TOX_ENGINE_BAD_INPUT;
  }
  if (seed == NULL || seed_size != TOX_ENGINE_SEED_SIZE) {
    return TOX_ENGINE_BAD_INPUT;
  }
  if (input == NULL || input_size == 0) {
    return TOX_ENGINE_BAD_INPUT;
  }

  // Transfer the sole owned reference (RC = 1) into `lean_tox_step` without
  // incrementing it, so Lean can mutate unshared state in place.
  lean_object *state = engine->state;
  engine->state = NULL;
  adopt_thread(state, &engine->owner);

  lean_object *pair =
      lean_tox_step(state, now_us, unix_s, make_bytes(seed, seed_size),
                    make_bytes(input, input_size));
  lean_object *next_state = lean_ctor_get(pair, 0);
  lean_object *reply = lean_ctor_get(pair, 1);
  const bool can_zero = lean_is_exclusive(pair);
  lean_inc(next_state);
  const Tox_Engine_Status status = copy_reply(reply, can_zero, out, out_size);
  // Dropping `pair` releases its reference to `next_state`, restoring RC = 1.
  lean_dec_ref(pair);
  engine->state = next_state;
  return status;
}

uint8_t *tox_engine_stop(Tox_Engine *engine, uint64_t now_us, uint64_t unix_s,
                         const uint8_t *seed, size_t seed_size,
                         size_t *out_size) {
  if (out_size != NULL) {
    *out_size = 0;
  }
  if (engine == NULL) {
    return NULL;
  }

  uint8_t *data = NULL;
  lean_object *state = engine->state;
  engine->state = NULL;
  if (state != NULL) {
    adopt_thread(state, &engine->owner);
    if (init_ok && out_size != NULL && seed != NULL &&
        seed_size == TOX_ENGINE_SEED_SIZE) {
      // `lean_tox_stop` consumes and releases `state`.
      lean_object *reply =
          lean_tox_stop(state, now_us, unix_s, make_bytes(seed, seed_size));
      (void)copy_reply(reply, true, &data, out_size);
      lean_dec_ref(reply);
    } else {
      lean_dec(state);
    }
  }
  free(engine);
  return data;
}
