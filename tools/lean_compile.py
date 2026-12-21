#!/usr/bin/env python3
"""Compile the modules of a Lean library in import order.

Each module produces OUT/<module path>.olean, .ilean, and .c.

Lean only looks for a module in the first LEAN_PATH directory containing its
top-level name, so libraries sharing a namespace cannot be separate entries.
We put symlinks to all imported libraries and earlier outputs from the same run
into one temporary LEAN_PATH directory.
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from graphlib import CycleError, TopologicalSorter
from pathlib import Path

OUTER_TOKEN = re.compile(r"/-|--")
INNER_TOKEN = re.compile(r"/-|-/")
IMPORT = re.compile(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)$")
PARTIAL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:public|private|protected|noncomputable)\s+)*partial\s+def\s+(\S+)")


def strip_block_comments(source: str) -> str:
    """Remove nested `/- ... -/` block comments outside `--` line comments."""
    out: list[str] = []
    depth = 0
    pos = 0
    while match := (OUTER_TOKEN if depth == 0 else INNER_TOKEN).search(source, pos):
        start, end = match.span()
        token = match.group(0)
        if depth == 0:
            out.append(source[pos:start])
            if token == "--":
                newline = source.find("\n", end)
                if newline == -1:
                    out.append(source[start:])
                    return "".join(out)
                out.append(source[start : newline + 1])
                pos = newline + 1
                continue
            depth = 1
            out.append(" ")
        elif token == "/-":
            depth += 1
        else:
            depth -= 1
        pos = end
    if depth == 0:
        out.append(source[pos:])
    return "".join(out)


def imports(source: str) -> list[str]:
    """Return the module names imported in the header of `source`."""
    found = []
    for line in strip_block_comments(source).splitlines():
        line = line.split("--", 1)[0].strip()
        if not line or line in ("module", "prelude"):
            continue
        match = IMPORT.match(line)
        if match is None:
            break
        found.append(match.group(1))
    return found


def partial_functions(source: str) -> list[str]:
    """Return the names of the `partial` functions defined in `source`."""
    lines = (line.split("--", 1)[0].strip() for line in strip_block_comments(source).splitlines())
    return [match.group(1) for line in lines if (match := PARTIAL.match(line))]


def link_tree(source: Path, target: Path) -> None:
    """Link every file under `source` at the same relative path under `target`."""
    for directory, _, files in os.walk(source):
        relative = Path(directory).relative_to(source)
        (target / relative).mkdir(parents=True, exist_ok=True)
        for name in files:
            link = target / relative / name
            if not link.exists():
                link.symlink_to(os.path.abspath(Path(directory) / name))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", help="lean binary")
    parser.add_argument("out", type=Path, help="output directory")
    parser.add_argument("--path", action="append", default=[], help="directory of imported modules")
    parser.add_argument(
        "--direct",
        action="append",
        default=[],
        help="module provided by a direct dependency (with --strict-imports)",
    )
    parser.add_argument(
        "--known",
        action="append",
        default=[],
        help="module provided by any transitive dependency (with --strict-imports)",
    )
    parser.add_argument(
        "--strict-imports",
        action="store_true",
        help="reject imports of transitive dependencies that are not listed with --direct",
    )
    parser.add_argument(
        "--no-partial",
        action="store_true",
        help="reject `partial` functions",
    )
    parser.add_argument("modules", nargs="*", help="MODULE=SOURCE")
    args = parser.parse_args()

    sources = dict(module.split("=", 1) for module in args.modules)
    texts = {module: Path(source).read_text() for module, source in sources.items()}
    if args.no_partial:
        bad = [(module, name) for module, text in texts.items() for name in partial_functions(text)]
        if bad:
            for module, name in bad:
                print(
                    f"{sources[module]}: {name} is partial. Proofs can't see into it, and an Async "
                    "loop that calls itself keeps a task for every step. Use `repeat` instead.",
                    file=sys.stderr,
                )
            return 1
    module_imports = {module: imports(text) for module, text in texts.items()}
    if args.strict_imports:
        allowed = set(sources) | set(args.direct)
        known = set(args.known)
        bad = [
            (module, imp)
            for module, imps in module_imports.items()
            for imp in imps
            if imp in known and imp not in allowed
        ]
        if bad:
            for module, imp in bad:
                print(
                    f"{sources[module]}: {module} imports {imp}, which is not a direct dependency",
                    file=sys.stderr,
                )
            return 1
    graph = {
        module: [m for m in imps if m in sources]
        for module, imps in module_imports.items()
    }
    try:
        order = list(TopologicalSorter(graph).static_order())
    except CycleError as e:
        print(f"import cycle: {' -> '.join(e.args[1])}", file=sys.stderr)
        return 1

    with tempfile.TemporaryDirectory() as tmp:
        search = Path(tmp)
        for path in args.path:
            link_tree(Path(path), search)
        env = {**os.environ, "LEAN_PATH": str(search)}
        for module in order:
            rel = module.replace(".", "/")
            base = args.out / rel
            base.parent.mkdir(parents=True, exist_ok=True)
            # Lean follows symlinks in the sandbox. Pass the real source root to -R.
            source = os.path.realpath(sources[module])
            compiled = subprocess.run(
                [
                    args.lean,
                    "-R", source[: -len(f"{rel}.lean")],
                    source,
                    "-o", f"{base}.olean",
                    "-i", f"{base}.ilean",
                    "-c", f"{base}.c",
                ],
                env=env,
            )
            if compiled.returncode != 0:
                return compiled.returncode
            link_tree(args.out, search)
    return 0


if __name__ == "__main__":
    sys.exit(main())
