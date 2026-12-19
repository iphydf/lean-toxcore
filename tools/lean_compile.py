#!/usr/bin/env python3
"""Compile the modules of a Lean library in import order.

Each module produces OUT/<module path>.olean, .ilean, and .c. LEAN_PATH includes
the directories of imported libraries, plus OUT for modules compiled earlier in
the same run.
"""

import argparse
import os
import re
import subprocess
import sys
from graphlib import CycleError, TopologicalSorter
from pathlib import Path

BLOCK_COMMENT = re.compile(r"/-.*?-/", re.S)
IMPORT = re.compile(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)$")


def imports(source: str) -> list[str]:
    """Return the module names imported in the header of `source`."""
    found = []
    for line in BLOCK_COMMENT.sub("", source).splitlines():
        line = line.split("--", 1)[0].strip()
        if not line or line in ("module", "prelude"):
            continue
        match = IMPORT.match(line)
        if match is None:
            break
        found.append(match.group(1))
    return found


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", help="lean binary")
    parser.add_argument("out", type=Path, help="output directory")
    parser.add_argument("--path", action="append", default=[], help="directory of imported modules")
    parser.add_argument("modules", nargs="*", help="MODULE=SOURCE")
    args = parser.parse_args()

    sources = dict(module.split("=", 1) for module in args.modules)
    graph = {
        module: [m for m in imports(Path(source).read_text()) if m in sources]
        for module, source in sources.items()
    }
    try:
        order = list(TopologicalSorter(graph).static_order())
    except CycleError as e:
        print(f"import cycle: {' -> '.join(e.args[1])}", file=sys.stderr)
        return 1

    env = {**os.environ, "LEAN_PATH": ":".join([*args.path, str(args.out)])}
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
    return 0


if __name__ == "__main__":
    sys.exit(main())
