#!/usr/bin/env bash
# Run the Lean DHT node as a bootstrap node alongside C DHT nodes. A Lean node
# without UDP uses the TCP relay on that DHT node. A C peer (a friend) uses the
# same relay, and both connect through it. Also check that the DHT node returns
# its version and MOTD on a bootstrap info request.
set -eu

C_PEER="$1"
NODE="$2"
DHT_NODE="$3"
WORK="${TEST_TMPDIR:-$(mktemp -d)}"
SEED=42
MESSAGE="hello from lean"
MOTD="a Lean node"

C_NODES_PID=
C_PID=
NODE_PID=
DHT_PID=
cleanup() {
  kill $C_NODES_PID $C_PID $NODE_PID $DHT_PID 2>/dev/null || true
  wait 2>/dev/null || true
}
trap cleanup EXIT

# wait_for FILE PATTERN SECONDS
wait_for() {
  for _ in $(seq $(($3 * 10))); do
    if grep -q "$2" "$1"; then
      return 0
    fi
    sleep 0.1
  done
  return 1
}

fail() {
  echo "FAIL: $1"
  for log in "$WORK"/*.log; do
    echo "=== $log"
    tail -n 50 "$log"
  done
  exit 1
}

PK=$("$NODE" --seed "$SEED" --print-id | sed -n 's/^PUBLIC_KEY //p')
PORT=$((20000 + RANDOM % 20000))

"$C_PEER" --dht-nodes 8 >"$WORK/c-nodes.log" 2>"$WORK/c-nodes-stderr.log" &
C_NODES_PID=$!
wait_for "$WORK/c-nodes.log" '^TOX_ID ' 10 || fail "C DHT nodes did not start"
C_NODES=()
BOOTSTRAP=()
for node in $(sed -n 's/^DHT_NODE //p' "$WORK/c-nodes.log"); do
  C_NODES+=(${node//:/ })
  BOOTSTRAP+=(--bootstrap "$node")
done

"$DHT_NODE" 120 --port "$PORT" --lan --message "$MOTD" "${C_NODES[@]}" >"$WORK/dht-node.log" 2>&1 &
DHT_PID=$!
wait_for "$WORK/dht-node.log" '^Node ID: ' 10 || fail "DHT node did not start"
KEY=$(sed -n 's/^Node ID: //p' "$WORK/dht-node.log")

# A bootstrap info request is a 78-byte datagram starting with 0xf0. The
# response contains a 4-byte version followed by the MOTD.
exec 3<>"/dev/udp/127.0.0.1/$PORT"
printf '\360%077d' 0 >&3
INFO=$(timeout 5 head -c $((5 + ${#MOTD})) <&3 | od -An -c | tr -d ' \n')
exec 3>&-
[ "$INFO" = "360\\0\\0\\0001${MOTD// /}" ] || fail "unexpected DHT node info response: $INFO"

# toxcore doesn't connect to a loopback relay that a peer sent, so the C peer
# adds the relay itself.
"$C_PEER" "${BOOTSTRAP[@]:0:2}" --friend "$PK" --tcp-relay "127.0.0.1:$PORT:$KEY" \
  >"$WORK/c-peer.log" 2>"$WORK/c-peer-stderr.log" &
C_PID=$!
wait_for "$WORK/c-peer.log" '^TOX_ID ' 10 || fail "C peer did not start"
C_PK=$(sed -n 's/^PUBLIC_KEY //p' "$WORK/c-peer.log")

"$NODE" --seed "$SEED" --status "${BOOTSTRAP[@]}" --friend "$C_PK" --no-udp --tcp-relay "127.0.0.1:$PORT:$KEY" \
  --message "$MESSAGE" >"$WORK/node.log" 2>"$WORK/node-status.log" &
NODE_PID=$!

wait_for "$WORK/node.log" "^FRIEND_ONLINE $C_PK\$" 40 || fail "Lean node did not see the C peer online"
wait_for "$WORK/c-peer.log" '^FRIEND_CONNECTION 0 TOX_CONNECTION_TCP$' 10 || fail "C peer is not connected over TCP relay"
wait_for "$WORK/c-peer.log" "^MESSAGE 0 $MESSAGE\$" 10 || fail "C peer did not receive the message"
wait_for "$WORK/node.log" "^MESSAGE $C_PK $MESSAGE\$" 10 || fail "Lean node did not receive the echo"
wait_for "$WORK/dht-node.log" 'relay clients: 2$' 10 || fail "relay does not have both clients connected"

echo PASS
