"""Runs Tox programs for a test and waits for the lines that they print."""

import os
import re
import socket
import subprocess
import tempfile
import time
from pathlib import Path
from types import TracebackType


def free_port() -> int:
    """Return a TCP port that nobody uses at the moment."""
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port: int = sock.getsockname()[1]
        return port


def flags(name: str, values: list[str]) -> list[str]:
    """Return the arguments `name value` for each value."""
    return [arg for value in values for arg in (name, value)]


class Output:
    """The output of a program. Most lines are a name and its value, like `TOX_ID 1234`."""

    def __init__(self, name: str, path: Path) -> None:
        self.name = name
        self.path = path

    def lines(self) -> list[str]:
        """Return the lines that are complete."""
        text = self.path.read_text(errors="replace")
        return text[: text.rfind("\n") + 1].splitlines()

    def values(self, name: str) -> list[str]:
        return [line[len(name) + 1 :] for line in self.lines() if line.startswith(f"{name} ")]

    def value(self, name: str) -> str:
        values = self.values(name)
        assert values, f"{self.name} didn't print {name}"
        return values[0]

    def expect(self, line: str) -> None:
        """Check that the program has printed a line."""
        assert line in self.lines(), f"{self.name} didn't print: {line}"


class Peer(Output):
    """A running program."""

    def __init__(self, name: str, path: Path, args: list[str]) -> None:
        super().__init__(name, path)
        self.errors = Output(f"{name} (stderr)", path.with_suffix(".stderr.log"))
        with open(path, "wb") as out, open(self.errors.path, "wb") as err:
            self.process = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=out, stderr=err)

    def wait_for_match(self, pattern: str, seconds: float) -> None:
        """Wait for a line that matches a regular expression as a whole."""
        regex = re.compile(pattern)
        deadline = time.monotonic() + seconds
        while True:
            # Check this first: a program can print the line and then exit.
            running = self.process.poll() is None
            if any(regex.fullmatch(line) for line in self.lines()):
                return
            assert running, f"{self.name} exited with {self.process.returncode} before it printed: {pattern}"
            assert time.monotonic() < deadline, f"{self.name} didn't print this in {seconds} seconds: {pattern}"
            time.sleep(0.1)

    def wait_for(self, line: str, seconds: float) -> None:
        self.wait_for_match(re.escape(line), seconds)

    def wait_for_value(self, name: str, seconds: float) -> str:
        self.wait_for_match(f"{re.escape(name)} .*", seconds)
        return self.value(name)

    def stop(self) -> None:
        self.process.terminate()
        try:
            self.process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            self.kill()

    def kill(self) -> None:
        self.process.kill()
        self.process.wait()


class Peers:
    """The programs of a test. At the end, this stops them, and shows their output if the test failed."""

    def __init__(self) -> None:
        self.work = Path(os.environ.get("TEST_TMPDIR") or tempfile.mkdtemp())
        self.outputs: list[Output] = []
        self.peers: list[Peer] = []

    def __enter__(self) -> "Peers":
        return self

    def __exit__(
        self, kind: type[BaseException] | None, error: BaseException | None, trace: TracebackType | None
    ) -> None:
        for peer in self.peers:
            peer.process.terminate()
        for peer in self.peers:
            peer.stop()
        if error is not None:
            for output in self.outputs:
                print(f"=== {output.name}", *output.lines()[-50:], sep="\n")

    def start(self, name: str, *args: str) -> Peer:
        """Start a program that runs until the test ends."""
        peer = Peer(name, self.work / f"{name}.log", list(args))
        self.peers.append(peer)
        self.outputs += [peer, peer.errors]
        return peer

    def run(self, name: str, *args: str) -> Output:
        """Run a program that ends by itself."""
        output = Output(name, self.work / f"{name}.log")
        self.outputs.append(output)
        with open(output.path, "wb") as out:
            subprocess.run(args, stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT, check=True, timeout=30)
        return output
