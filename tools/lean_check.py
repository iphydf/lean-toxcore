#!/usr/bin/env python3
"""Run a Lean check script (and optionally leanchecker) against built .oleans.

Copies the supplied .olean files into a single temporary LEAN_PATH directory
because leanchecker rejects symlinked .olean files and Lean only searches the
first directory matching a top-level namespace.
"""

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", help="lean binary")
    parser.add_argument("script", help="Lean script executed with --run")
    parser.add_argument("--olean", action="append", default=[], help="REL=PATH")
    parser.add_argument("--check", action="append", default=[], help="module for leanchecker")
    args = parser.parse_args()

    lean_real = os.path.realpath(args.lean)
    lean_bin = os.path.dirname(lean_real)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for item in args.olean:
            rel, src = item.split("=", 1)
            dst = root / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
        env = {
            **os.environ,
            "LEAN_PATH": str(root),
            "PATH": f"{lean_bin}:{os.environ.get('PATH', '')}",
        }
        res = subprocess.run([lean_real, "--run", args.script], env=env)
        if res.returncode != 0:
            return res.returncode
        checker = os.path.join(lean_bin, "leanchecker")
        if args.check:
            if not os.path.isfile(checker):
                print(f"leanchecker not found next to {lean_real}", file=sys.stderr)
                return 1
            for mod in args.check:
                res = subprocess.run([checker, mod], env=env)
                if res.returncode != 0:
                    print(f"leanchecker failed on {mod}", file=sys.stderr)
                    return res.returncode
    return 0


if __name__ == "__main__":
    sys.exit(main())
