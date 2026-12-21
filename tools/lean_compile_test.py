"""Tests for the checks of lean_compile: strict imports and partial functions."""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import lean_compile

LEAN = os.path.abspath(os.environ["LEAN"])

# A chain of modules: Mid imports Base. With `prelude`, Lean doesn't load Init, which is slow.
BASE = "prelude\ninductive T | mk\ndef secret : T := T.mk\n"
MID = "prelude\nimport Pkg.Base\ndef shown : T := secret\n"


class LeanCompileTest(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.work = Path(directory.name)

    def run_compile(self, name: str, source: str, *args: str, lean: str = LEAN) -> "subprocess.CompletedProcess[str]":
        """Compile the module Pkg.<name> to the directory <name>."""
        path = self.work / "src" / "Pkg" / f"{name}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
        return subprocess.run(
            [sys.executable, lean_compile.__file__, lean, str(self.work / name), *args, f"Pkg.{name}={path}"],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            check=False,
        )

    def assert_compiles(self, name: str, source: str, *args: str) -> None:
        result = self.run_compile(name, source, *args)
        self.assertEqual(result.returncode, 0, result.stdout)

    def assert_rejects(self, name: str, source: str, error: str, *args: str) -> None:
        """Check that we reject a module before we run Lean, which doesn't exist here."""
        result = self.run_compile(name, source, *args, lean="no-such-lean")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(error, result.stdout)

    def compile_chain(self) -> list[str]:
        """Compile Base and Mid. Return the arguments for a module that depends on Mid."""
        base = ["--path", str(self.work / "Base"), "--known", "Pkg.Base"]
        self.assert_compiles("Base", BASE, "--strict-imports")
        self.assert_compiles("Mid", MID, "--strict-imports", *base, "--direct", "Pkg.Base")
        return [
            "--strict-imports",
            *base,
            "--path",
            str(self.work / "Mid"),
            "--known",
            "Pkg.Mid",
            "--direct",
            "Pkg.Mid",
        ]

    def test_accepts_direct_import(self) -> None:
        source = "prelude\n/- outer /- inner -/\nimport Pkg.Base\n--/\nimport Pkg.Mid\ndef ok : T := shown\n"
        self.assert_compiles("Ok", source, *self.compile_chain())

    def test_rejects_transitive_import(self) -> None:
        args = ["--strict-imports", "--known", "Pkg.Base", "--known", "Pkg.Mid", "--direct", "Pkg.Mid"]
        for source in [
            "import Pkg.Base\ndef bad : T := secret\n",
            "/- outer /- inner -/ still comment -/\nimport Pkg.Base\n",
            "-- /-\nimport Pkg.Base\n/- -/\n",
        ]:
            with self.subTest(source=source):
                self.assert_rejects("Bad", source, "imports Pkg.Base, which is not a direct dependency", *args)

    def test_rejects_missing_import(self) -> None:
        result = self.run_compile("MissingUser", "prelude\nimport Pkg.Missing\n", *self.compile_chain())
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Pkg.Missing", result.stdout)

    def test_rejects_partial_function(self) -> None:
        source = "private partial def loop : IO Unit := loop\n"
        self.assert_rejects("Partial", source, "loop is partial", "--no-partial")

    def test_accepts_partial_in_comment(self) -> None:
        source = "prelude\n-- partial def shown\n/-\npartial def shown\n-/\ninductive T | mk\n"
        self.assert_compiles("NoPartial", source, "--no-partial")


if __name__ == "__main__":
    unittest.main()
