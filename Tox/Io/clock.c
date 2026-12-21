// The clock for `Tox.Io`.
#define _DEFAULT_SOURCE
#include <lean/lean.h>
#include <time.h>

// Use a clock that counts the time asleep. Our peers don't wait for us.
// `CLOCK_MONOTONIC` stands still on Linux, but not on macOS.
#ifdef CLOCK_BOOTTIME
#define TOX_CLOCK CLOCK_BOOTTIME
#else
#define TOX_CLOCK CLOCK_MONOTONIC
#endif

lean_obj_res tox_clock_micros(void) {
  struct timespec now;
  clock_gettime(TOX_CLOCK, &now);
  return lean_io_result_mk_ok(
      lean_box_uint64((uint64_t)now.tv_sec * 1000000 + (uint64_t)now.tv_nsec / 1000));
}
