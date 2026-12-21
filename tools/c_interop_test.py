"""Runs the Lean node against a c-toxcore peer on this machine.

The C peer starts a small network of C DHT nodes. Both peers find each other through the onion network,
and the C peer echoes messages. Each mode is a function at the end of this file.
"""

import os
import sys
import time
from collections.abc import Callable, Iterable

from peers import Peer, Peers, flags, free_port

MESSAGE = "hello from lean"
# The seed of a second Lean node that is a relay.
RELAY_SEED = "7"


class Interop:
    """A C peer `c` and a Lean node `lean`."""

    c: Peer
    lean: Peer

    def __init__(self, peers: Peers, c_peer: str, lean_node: str, seed: str) -> None:
        self.peers = peers
        self.work = peers.work
        self.c_peer = c_peer
        self.lean_node = lean_node
        self.seed = seed
        self.port = free_port()
        identity = peers.run("lean-id", lean_node, "--seed", seed, "--print-id")
        self.pk = identity.value("PUBLIC_KEY")
        self.tox_id = identity.value("TOX_ID")
        self.dht = identity.value("DHT_ID")

    def start_c(self, *args: str, name: str = "c-peer") -> Peer:
        """Start the C peer with its DHT nodes."""
        self.c = self.peers.start(name, self.c_peer, "--dht-nodes", "8", *args)
        self.c.wait_for_value("TOX_ID", 10)
        self.c_pk = self.c.value("PUBLIC_KEY")
        # Without UDP, we can't bootstrap from the C peer itself.
        self.c_node = f"127.0.0.1:{self.c.value('UDP_PORT')}:{self.c.value('DHT_ID')}"
        self.c_nodes = self.c.values("DHT_NODE")
        return self.c

    def start_c_relay(self, *args: str) -> list[str]:
        """Start the C peer as a relay. Return the arguments for a Lean node that only uses this relay."""
        c = self.start_c("--friend", self.pk, "--tcp-relay-port", str(self.port), "--tcp-relay-self", *args)
        return ["--friend", self.c_pk, "--no-udp", "--tcp-relay", c.value("TCP_RELAY")]

    def start_lean(self, *args: str, nodes: list[str] | None = None) -> Peer:
        """Start the Lean node. It bootstraps from the C peer if there are no other nodes."""
        bootstrap = flags("--bootstrap", nodes or [self.c_node])
        self.lean = self.peers.start(
            "lean-node", self.lean_node, "--seed", self.seed, "--status", *bootstrap, *args, "--message", MESSAGE
        )
        return self.lean

    def start_lean_relay(self, port: int) -> str:
        """Start a second Lean node as a relay. Return its address."""
        relay = self.peers.start(
            "lean-relay", self.lean_node, "--seed", RELAY_SEED, "--tcp-port", str(port), "--local-discovery",
            *flags("--bootstrap", self.c_nodes),
        )  # fmt: skip
        relay.wait_for_value("TOX_ID", 10)
        return self.lean_relay(port)

    def lean_relay(self, port: int) -> str:
        """Return the address of the second Lean node."""
        identity = self.peers.run("lean-relay-id", self.lean_node, "--seed", RELAY_SEED, "--print-id")
        return f"127.0.0.1:{port}:{identity.value('DHT_ID')}"

    def check_friends(self, tcp: bool = False) -> None:
        """Check that both peers are friends, and exchange a message and their names."""
        self.lean.wait_for(f"FRIEND_ONLINE {self.c_pk}", 40)
        if tcp:
            self.c.wait_for("FRIEND_CONNECTION 0 TOX_CONNECTION_TCP", 10)
        self.c.wait_for(f"MESSAGE 0 {MESSAGE}", 10)
        self.lean.wait_for(f"MESSAGE {self.c_pk} {MESSAGE}", 10)
        self.lean.wait_for(f"RECEIPT {self.c_pk} 1", 10)
        self.lean.wait_for(f"FRIEND_NAME {self.c_pk} C peer", 10)
        self.c.wait_for("FRIEND_NAME 0 Lean peer", 10)

    def check_files(self) -> None:
        """Check that the C peer gets a file and sends it back."""
        data = (self.work / "data.bin").read_bytes()
        self.c.wait_for(f"FILE_RECEIVED data.bin {len(data)}", 30)
        assert (self.work / "c-files" / "data.bin").read_bytes() == data, "the C peer got a different file"
        self.lean.wait_for("FILE_SENT data.bin", 10)
        self.lean.wait_for(f"FILE_RECEIVED echo-data.bin {len(data)}", 30)
        assert (self.work / "files" / "echo-data.bin").read_bytes() == data, "the Lean node got a different file"

    def check_conference(self) -> None:
        """Check that both peers talk in a conference."""
        self.c.wait_for("CONFERENCE_MESSAGE 0 hi all", 15)
        self.lean.wait_for(f"CONFERENCE_MESSAGE 0 {self.c_pk} echo: hi all", 10)
        self.lean.wait_for(f"CONFERENCE_PEER_NAME 0 {self.c_pk} C peer", 10)

    def check_group_invite_from_c(self) -> None:
        """Check that the Lean node joins the group of the C peer."""
        self.lean.wait_for(f"GROUP_INVITE {self.c_pk} C group", 10)
        self.lean.wait_for("GROUP_JOINED 0 C group", 20)
        self.lean.wait_for("GROUP_TOPIC 0 C topic", 10)
        self.c.wait_for("GROUP_PEER_JOIN 0 Lean peer", 10)

    def check_group_invite_from_lean(self) -> None:
        """Check that the C peer joins the group of the Lean node."""
        self.c.wait_for("GROUP_INVITE Lean group TOX_ERR_GROUP_INVITE_ACCEPT_OK 0", 10)
        self.c.wait_for("GROUP_SELF_JOIN 0", 20)

    def check_group(self) -> None:
        """Check that both peers talk in a group."""
        self.lean.wait_for("GROUP_PEER_JOINED 0 C peer", 20)
        self.c.wait_for("GROUP_MESSAGE 0 hi group", 15)
        self.lean.wait_for("GROUP_MESSAGE 0 C peer echo: hi group", 10)

    def stop_both(self) -> None:
        """Stop both peers, after they had time to save the last changes."""
        time.sleep(2)
        self.c.stop()
        self.lean.stop()

    def swap_profiles(self, *args: str) -> None:
        """Start both peers again, each with the profile of the other one."""
        self.start_c("--load", str(self.work / "lean.tox"), name="c-peer2")
        self.lean = self.peers.start(
            "lean-node2", self.lean_node, "--load", str(self.work / "c.tox"), "--status", "--bootstrap", self.c_node,
            *args,
        )  # fmt: skip


# A function gets the name of its mode, because some have more than one.
Mode = Callable[[Interop, str], None]
MODES: dict[str, Mode] = {}


def modes(*names: str) -> Callable[[Mode], Mode]:
    """Register a function for one or more modes."""

    def register(function: Mode) -> Mode:
        MODES.update(dict.fromkeys(names, function))
        return function

    return register


def wait_for_all(peer: Peer, lines: Iterable[str]) -> None:
    for line in lines:
        peer.wait_for(line, 10)


@modes("direct", "classic", "noise-only")
def direct(test: Interop, mode: str) -> None:
    """Both peers add each other, without a friend request. Two modes only allow one handshake."""
    test.start_c("--friend", test.pk)
    handshake = [] if mode == "direct" else ["--handshake", mode]
    test.start_lean("--friend", test.c_pk, *handshake)
    test.check_friends()


@modes("noise-only-c-init")
def noise_only_c_init(test: Interop, _mode: str) -> None:
    """The C peer starts a Noise handshake.

    If both peers start one, the larger public key wins. So we use a second C peer with the key of seed
    42, which is larger than the key of this Lean node.
    """
    test.start_c()
    lean = test.start_lean("--accept-requests", "--handshake", "noise-only")

    profile = test.work / "c-init.tox"
    maker = test.peers.start(
        "c-init-profile", test.lean_node, "--seed", "42", "--name", "C peer", "--save", str(profile)
    )
    deadline = time.monotonic() + 5
    while not (profile.exists() and profile.stat().st_size > 0):
        assert time.monotonic() < deadline, "the Lean node didn't write a profile for the C peer"
        time.sleep(0.1)
    maker.stop()

    lean.wait_for("SELF_CONNECTION true", 20)
    c = test.peers.start(
        "c-init", test.c_peer, "--verbose", "--load", str(profile), "--bootstrap", test.c_node, "--add", test.tox_id
    )
    c.wait_for_value("TOX_ID", 10)
    c_pk = c.value("PUBLIC_KEY")
    lean.wait_for(f"FRIEND_ONLINE {c_pk}", 40)
    c.wait_for(f"MESSAGE 0 {MESSAGE}", 10)
    lean.wait_for(f"MESSAGE {c_pk} {MESSAGE}", 10)
    lean.wait_for(f"RECEIPT {c_pk} 1", 10)
    log = "\n".join(c.errors.lines())
    assert "create_noise_initiator_handshake" in log, "the C peer didn't start a Noise handshake"
    assert "initiator: got the responder's reply" in log, "the C peer didn't complete its Noise handshake"
    assert "create_noise_responder_handshake" not in log, "the C peer answered a handshake"


@modes("lean-request")
def lean_request(test: Interop, _mode: str) -> None:
    """The Lean node sends a friend request."""
    c = test.start_c("--accept-requests")
    test.start_lean("--friend", c.value("TOX_ID"))
    c.wait_for(f"FRIEND_REQUEST {test.pk}", 20)
    c.wait_for("FRIEND_REQUEST_MESSAGE Hello from Lean", 1)
    test.check_friends()


@modes("c-request")
def c_request(test: Interop, _mode: str) -> None:
    """The C peer sends a friend request."""
    test.start_c("--add", test.tox_id)
    lean = test.start_lean("--accept-requests")
    lean.wait_for(f"FRIEND_REQUEST {test.c_pk} Hello from C", 20)
    test.check_friends()


def make_file(test: Interop) -> tuple[list[str], list[str]]:
    """Make a file to send. Return the arguments for the C peer and the Lean node."""
    (test.work / "data.bin").write_bytes(os.urandom(300_000))
    for directory in ["c-files", "files"]:
        (test.work / directory).mkdir()
    return (
        ["--file-dir", str(test.work / "c-files")],
        ["--send-file", str(test.work / "data.bin"), "--receive-dir", str(test.work / "files")],
    )


@modes("file")
def file(test: Interop, _mode: str) -> None:
    """The Lean node sends a file, and the C peer sends it back."""
    c_args, lean_args = make_file(test)
    test.start_c("--friend", test.pk, *c_args)
    test.start_lean("--friend", test.c_pk, *lean_args)
    test.check_friends()
    test.check_files()


@modes("tcp", "noise-only-tcp")
def tcp(test: Interop, mode: str) -> None:
    """The Lean node has no UDP and uses the C peer as a relay."""
    lean_args = test.start_c_relay()
    handshake = [] if mode == "tcp" else ["--handshake", "noise-only"]
    test.start_lean(*lean_args, *handshake, nodes=test.c_nodes)
    test.check_friends(tcp=True)


@modes("tcp-file")
def tcp_file(test: Interop, _mode: str) -> None:
    """The same as `tcp`, with the file of `file`."""
    c_args, file_args = make_file(test)
    lean_args = test.start_c_relay(*c_args)
    test.start_lean(*lean_args, *file_args, nodes=test.c_nodes)
    test.check_friends(tcp=True)
    test.check_files()


@modes("tcp-c")
def tcp_c(test: Interop, _mode: str) -> None:
    """The C peer has no UDP and uses the Lean node as a relay."""
    test.start_c("--friend", test.pk, "--no-udp", "--tcp-relay", f"127.0.0.1:{test.port}:{test.dht}")
    test.start_lean("--friend", test.c_pk, "--tcp-port", str(test.port), "--local-discovery", nodes=test.c_nodes)
    test.check_friends(tcp=True)


@modes("tcp-both")
def tcp_both(test: Interop, _mode: str) -> None:
    """Neither peer has UDP. Both use a second Lean node as a relay."""
    test.start_c("--friend", test.pk, "--no-udp", "--tcp-relay", test.lean_relay(test.port))
    relay = test.start_lean_relay(test.port)
    test.start_lean("--friend", test.c_pk, "--no-udp", "--tcp-relay", relay, nodes=test.c_nodes)
    test.check_friends(tcp=True)


@modes("save")
def save(test: Interop, _mode: str) -> None:
    """Both peers save their profile. Then they start again, each with the profile of the other one."""
    lean_save, c_save = test.work / "lean.tox", test.work / "c.tox"
    test.start_c("--friend", test.pk, "--save", str(c_save))
    test.start_lean("--friend", test.c_pk, "--save", str(lean_save))
    test.check_friends()
    test.stop_both()
    mode = lean_save.stat().st_mode & 0o777
    assert mode == 0o600, f"others can read the save file of the Lean node: its mode is {mode:o}"

    c_loaded = test.peers.run("c-loaded", test.c_peer, "--load", str(lean_save), "--print-id")
    for line in [f"PUBLIC_KEY {test.pk}", "NAME Lean peer", f"FRIEND {test.c_pk}"]:
        c_loaded.expect(line)
    lean_loaded = test.peers.run("lean-loaded", test.lean_node, "--load", str(c_save), "--print-id")
    for line in [f"PUBLIC_KEY {test.c_pk}", "NAME C peer", f"FRIEND {test.pk}"]:
        lean_loaded.expect(line)

    test.swap_profiles("--message", "again")
    test.lean.wait_for(f"FRIEND_ONLINE {test.pk}", 40)
    test.c.wait_for("MESSAGE 0 again", 10)
    test.lean.wait_for(f"MESSAGE {test.pk} again", 10)


@modes("conference")
def conference(test: Interop, _mode: str) -> None:
    """The C peer invites the Lean node to a conference. Both save it, and can read each other's save file."""
    lean_save, c_save = str(test.work / "lean.tox"), str(test.work / "c.tox")
    test.start_c("--friend", test.pk, "--conference-new", "C room", "--save", c_save)
    lean = test.start_lean("--friend", test.c_pk, "--conference-message", "hi all", "--save", lean_save)
    test.check_friends()
    wait_for_all(lean, [f"CONFERENCE_INVITE {test.c_pk}", "CONFERENCE_CONNECTED 0", "CONFERENCE_TITLE 0 C room"])
    test.check_conference()
    test.stop_both()

    for name, path in [("lean-loaded", c_save), ("lean-reloaded", lean_save)]:
        test.peers.run(name, test.lean_node, "--load", path, "--print-id").expect("CONFERENCE 0 C room")
    c_loaded = test.peers.run("c-loaded", test.c_peer, "--load", lean_save, "--print-id")
    c_loaded.expect(f"PUBLIC_KEY {test.pk}")


@modes("conference-lean")
def conference_lean(test: Interop, _mode: str) -> None:
    """The Lean node invites the C peer to a conference."""
    c = test.start_c("--friend", test.pk)
    test.start_lean("--friend", test.c_pk, "--conference-new", "Lean room", "--conference-message", "hi all")
    test.check_friends()
    wait_for_all(c, ["CONFERENCE_JOINED 0", "CONFERENCE_TITLE 0 Lean room"])
    test.check_conference()


@modes("group")
def group(test: Interop, _mode: str) -> None:
    """The C peer invites the Lean node to a group."""
    test.start_c("--friend", test.pk, "--group-new", "C group")
    test.start_lean("--friend", test.c_pk, "--group-message", "hi group")
    test.check_friends()
    test.check_group_invite_from_c()
    test.check_group()


@modes("group-lean")
def group_lean(test: Interop, _mode: str) -> None:
    """The Lean node invites the C peer to a group."""
    test.start_c("--friend", test.pk)
    test.start_lean("--friend", test.c_pk, "--group-new", "Lean group", "--group-message", "hi group")
    test.check_friends()
    test.check_group_invite_from_lean()
    test.check_group()


@modes("group-tcp")
def group_tcp(test: Interop, _mode: str) -> None:
    """The same as `group`, but the Lean node has no UDP. Both members use a relay."""
    lean_args = test.start_c_relay("--group-new", "C group")
    test.start_lean(*lean_args, "--group-message", "hi group", nodes=test.c_nodes)
    test.check_friends()
    test.check_group_invite_from_c()
    test.check_group()


@modes("group-tcp-lean")
def group_tcp_lean(test: Interop, _mode: str) -> None:
    """The same as `group-lean`, but the Lean node has no UDP. Both members use a relay."""
    lean_args = test.start_c_relay()
    test.start_lean(*lean_args, "--group-new", "Lean group", "--group-message", "hi group", nodes=test.c_nodes)
    test.check_friends()
    test.check_group_invite_from_lean()
    test.check_group()


@modes("group-tcp-save", "group-tcp-late")
def group_tcp_save(test: Interop, mode: str) -> None:
    """After `group-tcp`, the Lean node starts again on another relay.

    It finds the C peer through the relay that it saved. In `group-tcp-late`, the C peer has removed the
    Lean node from the group by then, and is alone in it.
    """
    lean_save = str(test.work / "lean.tox")
    lean_args = test.start_c_relay("--group-new", "C group")
    test.start_lean(*lean_args, "--group-message", "hi group", "--save", lean_save, nodes=test.c_nodes)
    test.check_friends()
    test.check_group_invite_from_c()
    test.check_group()

    test.lean.stop()
    relay = test.start_lean_relay(free_port())
    # A member doesn't answer the same request for the state of the group again too soon.
    time.sleep(75 if mode == "group-tcp-late" else 13)
    lean = test.peers.start(
        "lean-node2", test.lean_node, "--load", lean_save, "--no-udp", "--local-discovery", "--tcp-relay", relay
    )
    lean.wait_for("GROUP_PEER_JOINED 0 C peer", 60)
    lean.wait_for("GROUP_JOINED 0 C group", 30)


@modes("group-public")
def group_public(test: Interop, _mode: str) -> None:
    """The Lean node joins a public group of the C peer. They aren't friends, and it only has the chat ID.

    The Lean node starts again before it has a network.
    """
    lean_save = str(test.work / "lean.tox")
    c = test.start_c("--group-public", "C open group")
    early = test.peers.start(
        "lean-early", test.lean_node, "--seed", test.seed, "--group-join", c.value("GROUP_CHAT_ID"), "--save", lean_save
    )
    time.sleep(2)
    early.kill()
    c_loaded = test.peers.run("c-loaded", test.c_peer, "--load", lean_save, "--print-id")
    c_loaded.expect(f"PUBLIC_KEY {test.pk}")

    lean = test.start_lean("--load", lean_save, "--group-message", "hi group")
    lean.wait_for("GROUP_JOINED 0 C open group", 60)
    test.check_group()


@modes("group-public-lean")
def group_public_lean(test: Interop, _mode: str) -> None:
    """A second C peer joins a public group of the Lean node. It only has the chat ID."""
    test.start_c()
    lean = test.start_lean("--group-public", "Lean open group")
    chat_id = lean.wait_for_value("GROUP_CHAT_ID", 20)
    joiner = test.peers.start("c-joiner", test.c_peer, "--bootstrap", test.c_node, "--group-join", chat_id)
    joiner.wait_for("GROUP_SELF_JOIN 0", 45)
    lean.wait_for("GROUP_PEER_JOINED 0 C peer", 30)


@modes("group-save")
def group_save(test: Interop, _mode: str) -> None:
    """After `group`, both peers start again, each with the profile of the other one."""
    lean_save, c_save = str(test.work / "lean.tox"), str(test.work / "c.tox")
    c = test.start_c("--friend", test.pk, "--group-new", "C group", "--save", c_save)
    test.start_lean("--friend", test.c_pk, "--group-message", "hi group", "--save", lean_save)
    test.check_friends()
    test.check_group_invite_from_c()
    test.check_group()
    test.stop_both()

    chat_id = c.value("GROUP_CHAT_ID")
    for name, path, member in [("lean-loaded", c_save, "C peer"), ("lean-reloaded", lean_save, "Lean peer")]:
        loaded = test.peers.run(name, test.lean_node, "--load", path, "--print-id")
        loaded.expect(f"GROUP {chat_id} C group {member} C topic")
    test.peers.run("c-loaded", test.c_peer, "--load", lean_save, "--print-id").expect(f"GROUP {chat_id}")

    test.swap_profiles("--group-message", "back again")
    test.lean.wait_for("GROUP_PEER_JOINED 0 Lean peer", 60)
    test.c.wait_for("GROUP_MESSAGE 0 back again", 15)


def moderation(voice: str, topic_lock: str, moderator: str) -> list[str]:
    """Return what a member sees while the founder changes the settings, tries each role, and kicks it."""
    return [
        "GROUP_PEER_LIMIT 0 50",
        f"GROUP_VOICE 0 {voice}",
        f"GROUP_TOPIC_LOCK 0 {topic_lock}",
        "GROUP_PASSWORD 0 secret",
        *[f"GROUP_MODERATION 0 {event}" for event in (moderator, "OBSERVER", "USER", "KICK")],
    ]


@modes("group-moderate")
def group_moderate(test: Interop, _mode: str) -> None:
    """The C peer moderates its group."""
    c = test.start_c("--friend", test.pk, "--group-new", "C group", "--group-moderate")
    lean = test.start_lean("--friend", test.c_pk)
    test.check_friends()
    lean.wait_for("GROUP_JOINED 0 C group", 20)
    c.wait_for("GROUP_KICK TOX_ERR_GROUP_KICK_PEER_OK", 20)
    wait_for_all(lean, moderation(voice="1", topic_lock="false", moderator="MOD"))


@modes("group-moderate-lean")
def group_moderate_lean(test: Interop, _mode: str) -> None:
    """The Lean node moderates its group."""
    c = test.start_c("--friend", test.pk)
    lean = test.start_lean("--friend", test.c_pk, "--group-new", "Lean group", "--group-moderate")
    test.check_friends()
    c.wait_for("GROUP_SELF_JOIN 0", 20)
    lean.wait_for("GROUP_DID kick true", 20)
    wait_for_all(c, moderation(voice="MODERATOR", topic_lock="DISABLED", moderator="MODERATOR"))
    failed = [value for value in lean.values("GROUP_DID") if value.endswith(" false")]
    assert not failed, f"the Lean node couldn't moderate: {failed}"


def main(c_peer: str, lean_node: str, mode: str) -> None:
    with Peers() as peers:
        # The public key of seed 1 is smaller than the one of seed 42. See noise_only_c_init.
        seed = "1" if mode == "noise-only-c-init" else "42"
        MODES[mode](Interop(peers, c_peer, lean_node, seed), mode)


if __name__ == "__main__":
    main(*sys.argv[1:])
