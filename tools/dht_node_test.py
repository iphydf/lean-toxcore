"""Runs the Lean DHT node as a bootstrap node and a relay, next to C DHT nodes.

A Lean node without UDP and a C peer are friends. Both connect through the relay. We also ask the DHT
node for its version and its message of the day.
"""

import socket
import sys

from peers import Peers, flags, free_port

MESSAGE = "hello from lean"
MOTD = "a Lean node"


def request_info(port: int) -> bytes:
    """Ask a bootstrap node for its info. The request is a datagram of 78 bytes that starts with 0xf0."""
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sock:
        sock.settimeout(5)
        sock.sendto(b"\xf0" + bytes(77), ("127.0.0.1", port))
        return sock.recv(2048)


def main(c_peer: str, lean_node: str, lean_dht_node: str) -> None:
    with Peers() as peers:
        pk = peers.run("lean-id", lean_node, "--seed", "42", "--print-id").value("PUBLIC_KEY")

        c_nodes = peers.start("c-nodes", c_peer, "--dht-nodes", "8")
        c_nodes.wait_for_value("TOX_ID", 10)
        nodes = c_nodes.values("DHT_NODE")

        port = free_port()
        node_args = [part for node in nodes for part in node.split(":")]
        dht_node = peers.start(
            "dht-node", lean_dht_node, "120", "--port", str(port), "--lan", "--message", MOTD, *node_args
        )
        relay = f"127.0.0.1:{port}:{dht_node.wait_for_value('Node ID:', 10)}"

        # The response has the version in 4 bytes, and then the message of the day.
        info = request_info(port)
        assert info.startswith(b"\xf0\x00\x00\x00\x01" + MOTD.encode()), f"wrong info from the DHT node: {info!r}"

        # toxcore doesn't connect to a loopback relay that a peer sent, so the C peer adds the relay itself.
        c = peers.start("c-peer", c_peer, "--bootstrap", nodes[0], "--friend", pk, "--tcp-relay", relay)
        c.wait_for_value("TOX_ID", 10)
        c_pk = c.value("PUBLIC_KEY")

        lean = peers.start(
            "lean-node", lean_node, "--seed", "42", "--status", *flags("--bootstrap", nodes), "--friend", c_pk,
            "--no-udp", "--tcp-relay", relay, "--message", MESSAGE,
        )  # fmt: skip
        lean.wait_for(f"FRIEND_ONLINE {c_pk}", 40)
        c.wait_for("FRIEND_CONNECTION 0 TOX_CONNECTION_TCP", 10)
        c.wait_for(f"MESSAGE 0 {MESSAGE}", 10)
        lean.wait_for(f"MESSAGE {c_pk} {MESSAGE}", 10)
        dht_node.wait_for_match(".*relay clients: 2", 10)


if __name__ == "__main__":
    main(*sys.argv[1:])
