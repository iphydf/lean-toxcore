# Build the Lean runtime and the modules of the Lean library that the
# lean-toxcore engine uses. Lean compiles to C, so the result targets whichever
# platform the C compiler is configured for. This takes much longer than the
# engine itself, and only changes with the version of Lean.
{
  lib,
  stdenv,
  lean4,
  python3,
  libuv,
}:
let
  # The modules that the engine imports.
  modules = [
    "Init"
    "Std.Data.TreeMap"
    "Std.Data.TreeSet"
  ];
  # The Lean runtime is C++20 and requires these defines.
  defines = "-std=c++20 -DLEAN_MULTI_THREAD -DLEAN_EXPORTING -DNDEBUG";
  # Runtime source files from the Lean build, excluding OpenSSL (we don't call
  # it).
  runtime = [
    "debug"
    "thread"
    "mpz"
    "utf8"
    "object"
    "apply"
    "exception"
    "interrupt"
    "memory"
    "stackinfo"
    "compact"
    "init_module"
    "io"
    "hash"
    "byteslice"
    "platform"
    "alloc"
    "allocprof"
    "sharecommon"
    "stack_overflow"
    "process"
    "object_ref"
    "mpn"
    "mutex"
    "libuv"
    "uv/net_addr"
    "uv/event_loop"
    "uv/timer"
    "uv/tcp"
    "uv/udp"
    "uv/dns"
    "uv/system"
    "uv/signal"
  ];
in
stdenv.mkDerivation {
  pname = "lean-runtime";
  inherit (lean4) version;
  src = lib.fileset.toSource {
    root = ./.;
    fileset = lib.fileset.unions [
      ./lean_compile.py
      ./lean_closure.py
    ];
  };
  # Lean runs on the build machine.
  nativeBuildInputs = [
    lean4
    python3
  ];
  propagatedBuildInputs = [ libuv ];
  leanSource = lean4.src;
  buildPhase = ''
    runHook preBuild
    prefix=$(lean --print-prefix)

    # Compile the library modules to C. Lean only ships them precompiled for the
    # build host.
    printf 'import %s\n' ${toString modules} >modules.lean
    python3 lean_closure.py "$leanSource/src" modules.lean >library.txt
    compile() {
      lean -R "$leanSource/src" "''${1#*=}" -c "library/''${1%%=*}.c"
    }
    export -f compile
    export leanSource
    mkdir library
    xargs -P "$NIX_BUILD_CORES" -n 1 bash -c 'compile "$0"' <library.txt

    # Copy Lean headers and configure the runtime without mimalloc or GMP.
    mkdir -p include/lean
    cp "$leanSource"/src/include/lean/*.h "$prefix/include/lean/version.h" include/lean/
    cat >include/lean/config.h <<'EOF'
    #pragma once
    #include <lean/version.h>
    #define LEAN_IS_STAGE0 0
    /* NDK r30+ declares C23 free_sized() with __INTRODUCED_IN(37), which makes
     * Lean's weak fallback declaration and call sites a hard error when
     * targeting Android API < 37. Include <stdlib.h> first so Bionic's
     * declaration is untouched, then redirect Lean's symbol to lean_free_sized. */
    #if defined(__ANDROID__) && __ANDROID_API__ < 37
    #include <stdlib.h>
    #define free_sized lean_free_sized
    #endif
    EOF
    printf '#define LEAN_GITHASH ""\n' >include/githash.h
    flags="-O2 -fPIC -pthread -ffunction-sections -fdata-sections -Iinclude -I$leanSource/src"

    mkdir -p objects/runtime/uv objects/library
    for file in ${toString runtime}; do
      echo "$CXX $flags ${defines} -c $leanSource/src/runtime/$file.cpp -o objects/runtime/$file.o"
    done >commands.txt
    for source in library/*.c; do
      echo "$CC $flags -c $source -o objects/$source.o"
    done >>commands.txt
    xargs -P "$NIX_BUILD_CORES" -I '{}' sh -c '{}' <commands.txt

    $AR rcs liblean.a $(find objects -name '*.o')
    runHook postBuild
  '';
  installPhase = ''
    runHook preInstall
    install -Dm644 liblean.a "$out/lib/liblean.a"
    cp -r include "$out/include"
    # For lean-toxcore.nix, to check that nothing is missing.
    cut -d= -f1 library.txt >"$out/lib/modules.txt"
    runHook postInstall
  '';
}
