#!/usr/bin/env python3
"""List the Lean standard library modules needed by a set of sources.

Prints MODULE=SOURCE for every module under ROOT imported directly or
transitively by the given sources. A program linking these sources needs
exactly these modules.
"""

import argparse
import sys
from pathlib import Path

from lean_compile import imports


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="directory with Init.lean and Std.lean")
    parser.add_argument("sources", nargs="+", type=Path, help="sources that use the library")
    args = parser.parse_args()

    found: dict[str, Path] = {}
    # Modules without `prelude` implicitly import Init.
    waiting = ["Init"] + [m for source in args.sources for m in imports(source.read_text())]
    while waiting:
        module = waiting.pop()
        source = args.root / (module.replace(".", "/") + ".lean")
        if module in found or not source.exists():
            continue
        found[module] = source
        text = source.read_text()
        waiting.extend(imports(text))
        if not any(line.strip() == "prelude" for line in text.splitlines()[:40]):
            waiting.append("Init")
    for module in sorted(found):
        print(f"{module}={found[module]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
