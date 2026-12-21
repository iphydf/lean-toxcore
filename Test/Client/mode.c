#include <lean/lean.h>
#include <sys/stat.h>

// Check if only the owner can read and write a file. Windows doesn't have file modes, so we can't
// tell there.
lean_obj_res test_is_private(b_lean_obj_arg path) {
#ifdef _WIN32
  const bool is_private = true;
#else
  struct stat info;
  const bool is_private = stat(lean_string_cstr(path), &info) == 0 && (info.st_mode & 0777) == 0600;
#endif
  return lean_io_result_mk_ok(lean_box(is_private));
}
