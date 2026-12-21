"""Rules for Lean 4 libraries, binaries, and tests.

`lean_library` compiles Lean modules to `.olean` files (for downstream Lean
libraries) and to C files (built by a `cc_library`). `lean_binary` and
`lean_test` link `main` with the imported libraries and the Lean runtime.

Module names match the source paths in the package (e.g. `Tox/Core/Foo.lean`
becomes `Tox.Core.Foo`).
"""

load("@rules_cc//cc:defs.bzl", "cc_binary", "cc_library", "cc_test")

LeanInfo = provider(
    doc = "Compiled Lean modules.",
    fields = {
        "oleans": "Depset of direct and transitive .olean and .ilean files.",
        "paths": "Depset of output directories to add to LEAN_PATH.",
        "direct_modules": "List of module names defined directly by this target.",
        "modules": "Depset of direct and transitive module names.",
    },
)

# Same flags as leanc, except symbols stay visible because tests link each
# library as a shared library. Disable warnings on generated code.
_COPTS = [
    "-fstack-clash-protection",
    "-ffp-contract=off",
    "-w",
]

def _lean_library_impl(ctx):
    root = "/".join([p for p in [ctx.label.workspace_root, ctx.label.package] if p])
    prefix = root + "/" if root else ""
    outputs = []
    c_files = []
    modules = []
    module_names = []
    out_dir = None
    for src in ctx.files.srcs:
        if not src.path.startswith(prefix) or not src.path.endswith(".lean"):
            fail("%s is not a Lean source in %s" % (src.path, root or "the root package"))
        rel = src.path[len(prefix):-len(".lean")]
        olean = ctx.actions.declare_file("%s/%s.olean" % (ctx.label.name, rel))
        outputs.append(olean)
        outputs.append(ctx.actions.declare_file("%s/%s.ilean" % (ctx.label.name, rel)))
        c_files.append(ctx.actions.declare_file("%s/%s.c" % (ctx.label.name, rel)))
        out_dir = olean.path[:-len("/%s.olean" % rel)]
        mod_name = rel.replace("/", ".")
        module_names.append(mod_name)
        modules.append("%s=%s" % (mod_name, src.path))

    deps = [dep[LeanInfo] for dep in ctx.attr.deps]
    dep_paths = depset(transitive = [dep.paths for dep in deps])
    direct_mods = [m for dep in deps for m in dep.direct_modules]
    known_mods = depset(transitive = [dep.modules for dep in deps])

    args = ctx.actions.args()
    args.add(ctx.file._lean)
    args.add(out_dir)
    args.add("--strict-imports")
    args.add("--no-partial")
    args.add_all(dep_paths, before_each = "--path")
    args.add_all(direct_mods, before_each = "--direct")
    args.add_all(known_mods, before_each = "--known")
    args.add_all(modules)
    ctx.actions.run(
        executable = ctx.executable._compile,
        arguments = [args],
        inputs = depset(ctx.files.srcs + [ctx.file._lean], transitive = [dep.oleans for dep in deps]),
        outputs = outputs + c_files,
        mnemonic = "LeanCompile",
        progress_message = "Compiling Lean library %{label}",
    )

    return [
        LeanInfo(
            oleans = depset(outputs, transitive = [dep.oleans for dep in deps]),
            paths = depset([out_dir], transitive = [dep.paths for dep in deps]),
            direct_modules = module_names,
            modules = depset(module_names, transitive = [dep.modules for dep in deps]),
        ),
        DefaultInfo(files = depset(outputs)),
        OutputGroupInfo(c = depset(c_files)),
    ]

_lean_library = rule(
    implementation = _lean_library_impl,
    attrs = {
        "srcs": attr.label_list(allow_files = [".lean"], mandatory = True),
        "deps": attr.label_list(providers = [LeanInfo]),
        "_compile": attr.label(
            default = Label("//lean-toxcore/tools:lean_compile"),
            executable = True,
            cfg = "exec",
        ),
        "_lean": attr.label(
            default = Label("@lean4//:bin/lean"),
            allow_single_file = True,
            cfg = "exec",
        ),
    },
)

def _cc(label):
    """Return the C library label for a Lean library label."""
    if ":" not in label:
        label += ":" + label.split("/")[-1]
    return label + "_cc"

def lean_library(name, srcs, deps = [], c_deps = [], visibility = None, testonly = False):
    """Compile Lean modules into `.olean` files and a `cc_library`.

    Args:
      name: Target name. The generated C library is named `<name>_cc`.
      srcs: Lean source files.
      deps: Lean library dependencies.
      c_deps: C libraries called by `@[extern]` declarations.
      visibility: Target visibility.
      testonly: Whether the library is only for tests.
    """
    _lean_library(name = name, srcs = srcs, deps = deps, visibility = visibility, testonly = testonly)
    native.filegroup(name = name + "_c", srcs = [name], output_group = "c", testonly = testonly)
    cc_library(
        name = name + "_cc",
        srcs = [name + "_c"],
        copts = _COPTS,
        deps = [_cc(dep) for dep in deps] + c_deps + ["@lean4//:lean4"],
        visibility = visibility,
        testonly = testonly,
    )

def lean_binary(name, srcs, deps = [], c_deps = [], **kwargs):
    """Build a binary from Lean modules.

    One of the modules must define `main`.

    Args:
      name: Target name.
      srcs: Lean source files.
      deps: Lean library dependencies.
      c_deps: C libraries called by `@[extern]` declarations.
      **kwargs: Extra arguments passed to `cc_binary`.
    """
    lean_library(name = name + "_lib", srcs = srcs, deps = deps, c_deps = c_deps, testonly = kwargs.get("testonly", False))
    cc_binary(name = name, deps = [name + "_lib_cc"], **kwargs)

def lean_test(name, srcs, deps = [], c_deps = [], **kwargs):
    """Build a test binary from Lean modules.

    One of the modules must define `main`. A non-zero exit code fails the test.

    Args:
      name: Target name.
      srcs: Lean source files.
      deps: Lean library dependencies.
      c_deps: C libraries called by `@[extern]` declarations.
      **kwargs: Extra arguments passed to `cc_test`.
    """
    lean_library(name = name + "_lib", srcs = srcs, deps = deps, c_deps = c_deps, testonly = True)
    cc_test(name = name, deps = [name + "_lib_cc"], **kwargs)

def _lean_check_test_impl(ctx):
    deps = [dep[LeanInfo] for dep in ctx.attr.deps]
    oleans = [f for f in depset(transitive = [d.oleans for d in deps]).to_list() if f.path.endswith(".olean")]
    roots = depset(transitive = [d.paths for d in deps]).to_list()
    mappings = []
    for f in oleans:
        rel = None
        for r in roots:
            prefix = r + "/"
            if f.path.startswith(prefix):
                rel = f.path[len(prefix):]
                break
        if rel == None:
            fail("cannot determine module path for %s" % f.path)
        mappings.append("--olean=%s=%s" % (rel, f.short_path))
    checks = ["--check=%s" % m for m in ctx.attr.check_modules]
    runner = ctx.actions.declare_file(ctx.label.name + ".sh")
    parts = [
        "exec",
        "'%s'" % ctx.executable._checker.short_path,
        "'%s'" % ctx.file._lean.short_path,
        "'%s'" % ctx.file.src.short_path,
    ] + ["'%s'" % m for m in mappings] + ["'%s'" % c for c in checks]
    ctx.actions.write(
        output = runner,
        content = "#!/usr/bin/env bash\nset -euo pipefail\n" + " ".join(parts) + "\n",
        is_executable = True,
    )
    runfiles = ctx.runfiles(files = oleans + [ctx.file.src, ctx.file._lean]).merge(
        ctx.attr._checker[DefaultInfo].default_runfiles,
    )
    return [DefaultInfo(executable = runner, runfiles = runfiles)]

lean_check_test = rule(
    implementation = _lean_check_test_impl,
    test = True,
    attrs = {
        "src": attr.label(allow_single_file = [".lean"], mandatory = True),
        "deps": attr.label_list(providers = [LeanInfo]),
        "check_modules": attr.string_list(),
        "_checker": attr.label(
            default = Label("//lean-toxcore/tools:lean_check"),
            executable = True,
            cfg = "exec",
        ),
        "_lean": attr.label(
            default = Label("@lean4//:bin/lean"),
            allow_single_file = True,
            cfg = "exec",
        ),
    },
)
