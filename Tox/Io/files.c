#include <errno.h>
#include <fcntl.h>
#include <unistd.h>

#include <lean/lean.h>

// Write a file or a directory to the disk. Lean only gives the data to the kernel.
lean_obj_res tox_sync_file(b_lean_obj_arg path) {
#ifndef _WIN32
  const int fd = open(lean_string_cstr(path), O_RDONLY | O_CLOEXEC);
  if (fd < 0) {
    return lean_io_result_mk_error(lean_decode_io_error(errno, path));
  }
  const int result = fsync(fd);
  const int error = errno;
  close(fd);
  // Some file systems can't do this. That's no reason to lose the new data.
  if (result != 0 && error != EINVAL && error != ENOTSUP) {
    return lean_io_result_mk_error(lean_decode_io_error(error, path));
  }
#endif
  return lean_io_result_mk_ok(lean_box(0));
}
