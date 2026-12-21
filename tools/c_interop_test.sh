#!/usr/bin/env bash
# Run the Lean node against a c-toxcore peer on localhost. The C peer starts a
# small network of C DHT nodes. Both peers find each other through the onion
# network, and the C peer echoes messages back.
#
# MODE: "direct" adds both peers without a friend request. "lean-request" and
# "c-request" send a friend request from the Lean or C side. "file" runs
# "direct" and sends a file to the C peer, which echoes it back.
#
# The TCP modes run "direct" with UDP disabled. In "tcp", the Lean node has no
# UDP and uses a C relay. In "tcp-c", the C peer has no UDP and uses the Lean
# node as a relay. In "tcp-both", neither peer has UDP and both connect through
# a second Lean node acting as a relay. "tcp-file" runs "tcp" plus the file
# transfer from "file".
#
# In "conference", the C peer creates a conference and invites the Lean node
# ("conference-lean" reverses the roles). The Lean node sends a message and the
# C peer echoes it back.
#
# In "group", the C peer creates a group and invites the Lean node
# ("group-lean" reverses the roles). The Lean node sends a message and the C
# peer echoes it back. "group-tcp" and "group-tcp-lean" do the same with UDP
# disabled on the Lean node, so both members connect through a relay.
#
# In "group-public", the C peer creates a public group and the Lean node joins
# using only the chat ID (the two are not friends). The Lean node restarts before
# it has a network. In "group-public-lean", the Lean node creates the public group
# and a second C peer joins using only the chat ID.
#
# In "group-moderate", the C peer creates a group. Once the Lean node joins,
# the C peer changes the group settings, assigns each role in turn, and kicks
# the Lean node. "group-moderate-lean" reverses the roles.
#
# "group-tcp-save" runs "group-tcp" while the Lean node writes a save file.
# The Lean node then restarts on a different relay and rejoins the group using
# the saved relay for the C peer.
#
# "group-tcp-late" is "group-tcp-save" with a longer wait, until the C peer
# times out the Lean node and is alone in the group.
#
# "group-save" runs "group" while both peers write save files. They then swap
# save files, restart, and reconnect in the group.
#
# "save" runs "direct" while both peers write save files. They then swap save
# files and restart.
set -eu

C_PEER="$1"
NODE="$2"
MODE="$3"
WORK="${TEST_TMPDIR:-$(mktemp -d)}"
SEED=42
MESSAGE="hello from lean"

C_PID=
NODE_PID=
RELAY_PID=
cleanup() {
  kill $C_PID $NODE_PID $RELAY_PID 2>/dev/null || true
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

"$NODE" --seed "$SEED" --print-id >"$WORK/id.log"
PK=$(sed -n 's/^PUBLIC_KEY //p' "$WORK/id.log")
ID=$(sed -n 's/^TOX_ID //p' "$WORK/id.log")
DHT=$(sed -n 's/^DHT_ID //p' "$WORK/id.log")
RELAY_PORT=$((20000 + RANDOM % 20000))
# Seed and DHT key for the second Lean node (used as a relay).
RELAY_SEED=7
RELAY_DHT=$("$NODE" --seed "$RELAY_SEED" --print-id | sed -n 's/^DHT_ID //p')

case "$MODE" in
  direct) C_FRIEND=(--friend "$PK") ;;
  save) C_FRIEND=(--friend "$PK" --save "$WORK/c.tox") ;;
  conference) C_FRIEND=(--friend "$PK" --conference-new "C room" --save "$WORK/c.tox") ;;
  conference-lean) C_FRIEND=(--friend "$PK") ;;
  group) C_FRIEND=(--friend "$PK" --group-new "C group") ;;
  group-save) C_FRIEND=(--friend "$PK" --group-new "C group" --save "$WORK/c.tox") ;;
  group-moderate) C_FRIEND=(--friend "$PK" --group-new "C group" --group-moderate) ;;
  group-moderate-lean) C_FRIEND=(--friend "$PK") ;;
  group-lean) C_FRIEND=(--friend "$PK") ;;
  group-public) C_FRIEND=(--group-public "C open group") ;;
  group-public-lean) C_FRIEND=() ;;
  group-tcp | group-tcp-save | group-tcp-late) C_FRIEND=(--friend "$PK" --tcp-relay-port "$RELAY_PORT" --tcp-relay-self --group-new "C group") ;;
  group-tcp-lean) C_FRIEND=(--friend "$PK" --tcp-relay-port "$RELAY_PORT" --tcp-relay-self) ;;
  file | tcp-file)
    mkdir -p "$WORK/c-files" "$WORK/files"
    head -c 300000 /dev/urandom >"$WORK/data.bin"
    C_FRIEND=(--friend "$PK" --file-dir "$WORK/c-files")
    if [ "$MODE" = tcp-file ]; then
      C_FRIEND+=(--tcp-relay-port "$RELAY_PORT" --tcp-relay-self)
    fi
    ;;
  lean-request) C_FRIEND=(--accept-requests) ;;
  c-request) C_FRIEND=(--add "$ID") ;;
  tcp) C_FRIEND=(--friend "$PK" --tcp-relay-port "$RELAY_PORT" --tcp-relay-self) ;;
  tcp-c) C_FRIEND=(--friend "$PK" --no-udp --tcp-relay "127.0.0.1:$RELAY_PORT:$DHT") ;;
  tcp-both) C_FRIEND=(--friend "$PK" --no-udp --tcp-relay "127.0.0.1:$RELAY_PORT:$RELAY_DHT") ;;
  *) fail "unknown mode $MODE" ;;
esac

"$C_PEER" --dht-nodes 8 "${C_FRIEND[@]}" >"$WORK/c-peer.log" 2>"$WORK/c-peer-stderr.log" &
C_PID=$!
wait_for "$WORK/c-peer.log" '^TOX_ID ' 10 || fail "C peer did not start"

C_DHT=$(sed -n 's/^DHT_ID //p' "$WORK/c-peer.log")
C_PORT=$(sed -n 's/^UDP_PORT //p' "$WORK/c-peer.log")
C_PK=$(sed -n 's/^PUBLIC_KEY //p' "$WORK/c-peer.log")
C_ID=$(sed -n 's/^TOX_ID //p' "$WORK/c-peer.log")
C_NODE="127.0.0.1:$C_PORT:$C_DHT"
C_RELAY=$(sed -n 's/^TCP_RELAY //p' "$WORK/c-peer.log")
# A peer without UDP cannot be used as a bootstrap node, so use the C DHT nodes.
C_NODES=()
for node in $(sed -n 's/^DHT_NODE //p' "$WORK/c-peer.log"); do
  C_NODES+=(--bootstrap "$node")
done

BOOTSTRAP=(--bootstrap "$C_NODE")
case "$MODE" in
  tcp)
    FRIEND=(--friend "$C_PK" --no-udp --tcp-relay "$C_RELAY")
    BOOTSTRAP=("${C_NODES[@]}")
    ;;
  tcp-file)
    FRIEND=(--friend "$C_PK" --no-udp --tcp-relay "$C_RELAY" --send-file "$WORK/data.bin" --receive-dir "$WORK/files")
    BOOTSTRAP=("${C_NODES[@]}")
    ;;
  tcp-c)
    FRIEND=(--friend "$C_PK" --tcp-port "$RELAY_PORT" --local-discovery)
    BOOTSTRAP=("${C_NODES[@]}")
    ;;
  tcp-both)
    "$NODE" --seed "$RELAY_SEED" --tcp-port "$RELAY_PORT" --local-discovery "${C_NODES[@]}" >"$WORK/relay.log" 2>&1 &
    RELAY_PID=$!
    wait_for "$WORK/relay.log" '^TOX_ID ' 10 || fail "Lean relay did not start"
    FRIEND=(--friend "$C_PK" --no-udp --tcp-relay "127.0.0.1:$RELAY_PORT:$RELAY_DHT")
    BOOTSTRAP=("${C_NODES[@]}")
    ;;
  direct) FRIEND=(--friend "$C_PK") ;;
  save) FRIEND=(--friend "$C_PK" --save "$WORK/lean.tox") ;;
  conference) FRIEND=(--friend "$C_PK" --conference-message "hi all" --save "$WORK/lean.tox") ;;
  conference-lean) FRIEND=(--friend "$C_PK" --conference-new "Lean room" --conference-message "hi all") ;;
  group-tcp)
    FRIEND=(--friend "$C_PK" --no-udp --tcp-relay "$C_RELAY" --group-message "hi group")
    BOOTSTRAP=("${C_NODES[@]}")
    ;;
  group-tcp-save | group-tcp-late)
    FRIEND=(--friend "$C_PK" --no-udp --tcp-relay "$C_RELAY" --group-message "hi group" --save "$WORK/lean.tox")
    BOOTSTRAP=("${C_NODES[@]}")
    ;;
  group-tcp-lean)
    FRIEND=(--friend "$C_PK" --no-udp --tcp-relay "$C_RELAY" --group-new "Lean group" --group-message "hi group")
    BOOTSTRAP=("${C_NODES[@]}")
    ;;
  group) FRIEND=(--friend "$C_PK" --group-message "hi group") ;;
  group-save) FRIEND=(--friend "$C_PK" --group-message "hi group" --save "$WORK/lean.tox") ;;
  group-moderate) FRIEND=(--friend "$C_PK") ;;
  group-moderate-lean) FRIEND=(--friend "$C_PK" --group-new "Lean group" --group-moderate) ;;
  group-public)
    C_CHAT=$(sed -n 's/^GROUP_CHAT_ID //p' "$WORK/c-peer.log")
    "$NODE" --seed "$SEED" --group-join "$C_CHAT" --save "$WORK/lean.tox" >"$WORK/early.log" 2>&1 &
    NODE_PID=$!
    sleep 2
    kill -9 $NODE_PID
    wait $NODE_PID 2>/dev/null || true
    "$C_PEER" --load "$WORK/lean.tox" --print-id >"$WORK/c-loaded.log" 2>&1 || fail "C peer can't read the Lean save file"
    grep -q "^PUBLIC_KEY $PK\$" "$WORK/c-loaded.log" || fail "C peer read another key from the Lean save file"
    FRIEND=(--load "$WORK/lean.tox" --group-message "hi group")
    ;;
  group-public-lean) FRIEND=(--group-public "Lean open group") ;;
  group-lean) FRIEND=(--friend "$C_PK" --group-new "Lean group" --group-message "hi group") ;;
  file) FRIEND=(--friend "$C_PK" --send-file "$WORK/data.bin" --receive-dir "$WORK/files") ;;
  lean-request) FRIEND=(--friend "$C_ID") ;;
  c-request) FRIEND=(--accept-requests) ;;
esac

"$NODE" --seed "$SEED" --status "${BOOTSTRAP[@]}" "${FRIEND[@]}" --message "$MESSAGE" >"$WORK/node.log" 2>"$WORK/node-status.log" &
NODE_PID=$!

if [ "$MODE" = group-public-lean ]; then
  # Start a second C peer with no friends that only knows the group chat ID.
  wait_for "$WORK/node.log" '^GROUP_CHAT_ID ' 20 || fail "Lean node failed to create group"
  CHAT=$(sed -n 's/^GROUP_CHAT_ID //p' "$WORK/node.log")
  "$C_PEER" --bootstrap "$C_NODE" --group-join "$CHAT" >"$WORK/c-joiner.log" 2>"$WORK/c-joiner-stderr.log" &
  RELAY_PID=$!
  wait_for "$WORK/c-joiner.log" '^GROUP_SELF_JOIN 0$' 45 || fail "C peer failed to join Lean public group"
  wait_for "$WORK/node.log" '^GROUP_PEER_JOINED 0 C peer$' 30 || fail "Lean node did not see C peer join group"
  echo PASS
  exit 0
fi

if [ "$MODE" = lean-request ]; then
  wait_for "$WORK/c-peer.log" "^FRIEND_REQUEST $PK\$" 20 || fail "C peer did not receive the friend request"
  grep -q '^FRIEND_REQUEST_MESSAGE Hello from Lean$' "$WORK/c-peer.log" || fail "wrong friend request message"
fi
if [ "$MODE" = c-request ]; then
  wait_for "$WORK/node.log" "^FRIEND_REQUEST $C_PK Hello from C\$" 20 || fail "Lean node did not receive the friend request"
fi

if [ "$MODE" != group-public ]; then
  wait_for "$WORK/node.log" "^FRIEND_ONLINE $C_PK\$" 40 || fail "Lean node did not see the C peer online"
  case "$MODE" in
    tcp*) wait_for "$WORK/c-peer.log" '^FRIEND_CONNECTION 0 TOX_CONNECTION_TCP$' 10 || fail "C peer is not connected over TCP relay" ;;
  esac
  wait_for "$WORK/c-peer.log" "^MESSAGE 0 $MESSAGE\$" 10 || fail "C peer did not receive the message"
  wait_for "$WORK/node.log" "^MESSAGE $C_PK $MESSAGE\$" 10 || fail "Lean node did not receive the echo"
  wait_for "$WORK/node.log" "^RECEIPT $C_PK 1\$" 10 || fail "Lean node got no read receipt"
  wait_for "$WORK/node.log" "^FRIEND_NAME $C_PK C peer\$" 10 || fail "Lean node did not receive C peer name"
  wait_for "$WORK/c-peer.log" "^FRIEND_NAME 0 Lean peer\$" 10 || fail "C peer did not receive Lean node name"
fi

if [ "$MODE" = file ] || [ "$MODE" = tcp-file ]; then
  wait_for "$WORK/c-peer.log" "^FILE_RECEIVED data.bin 300000\$" 30 || fail "C peer did not receive the file"
  cmp "$WORK/data.bin" "$WORK/c-files/data.bin" || fail "C peer received a different file"
  wait_for "$WORK/node.log" "^FILE_SENT data.bin\$" 10 || fail "Lean node did not see the file arrive"
  wait_for "$WORK/node.log" "^FILE_RECEIVED echo-data.bin 300000\$" 30 || fail "Lean node did not receive the file back"
  cmp "$WORK/data.bin" "$WORK/files/echo-data.bin" || fail "Lean node received a different file"
fi

if [ "$MODE" = conference ]; then
  wait_for "$WORK/node.log" "^CONFERENCE_INVITE $C_PK\$" 10 || fail "Lean node got no conference invite"
  wait_for "$WORK/node.log" '^CONFERENCE_CONNECTED 0$' 10 || fail "Lean node did not join conference"
  wait_for "$WORK/node.log" '^CONFERENCE_TITLE 0 C room$' 10 || fail "Lean node did not get the title"
fi
if [ "$MODE" = conference-lean ]; then
  wait_for "$WORK/c-peer.log" '^CONFERENCE_JOINED 0$' 10 || fail "C peer did not join the conference"
  wait_for "$WORK/c-peer.log" '^CONFERENCE_TITLE 0 Lean room$' 10 || fail "C peer did not get the title"
fi
case "$MODE" in
  conference*)
    wait_for "$WORK/c-peer.log" '^CONFERENCE_MESSAGE 0 hi all$' 15 || fail "C peer got no conference message"
    wait_for "$WORK/node.log" "^CONFERENCE_MESSAGE 0 $C_PK echo: hi all\$" 10 || fail "Lean node got no answer in the conference"
    wait_for "$WORK/node.log" "^CONFERENCE_PEER_NAME 0 $C_PK C peer\$" 10 || fail "Lean node did not receive C peer name in conference"
    ;;
esac

if [ "$MODE" = group ] || [ "$MODE" = group-tcp ] || [ "$MODE" = group-tcp-save ] || [ "$MODE" = group-tcp-late ] || [ "$MODE" = group-save ]; then
  wait_for "$WORK/node.log" "^GROUP_INVITE $C_PK C group\$" 10 || fail "Lean node got no group invite"
  wait_for "$WORK/node.log" '^GROUP_JOINED 0 C group$' 20 || fail "Lean node did not join group"
  wait_for "$WORK/node.log" '^GROUP_TOPIC 0 C topic$' 10 || fail "Lean node did not receive group topic"
  wait_for "$WORK/c-peer.log" '^GROUP_PEER_JOIN 0 Lean peer$' 10 || fail "C peer did not receive Lean node name in group"
fi
if [ "$MODE" = group-public ]; then
  wait_for "$WORK/node.log" '^GROUP_JOINED 0 C open group$' 60 || fail "Lean node did not join public group"
fi
if [ "$MODE" = group-lean ] || [ "$MODE" = group-tcp-lean ]; then
  wait_for "$WORK/c-peer.log" '^GROUP_INVITE Lean group TOX_ERR_GROUP_INVITE_ACCEPT_OK 0$' 10 || fail "C peer got no group invite"
  wait_for "$WORK/c-peer.log" '^GROUP_SELF_JOIN 0$' 20 || fail "C peer did not join group"
fi
if [ "$MODE" = group-moderate ]; then
  wait_for "$WORK/node.log" '^GROUP_JOINED 0 C group$' 20 || fail "Lean node did not join group"
  wait_for "$WORK/c-peer.log" '^GROUP_KICK TOX_ERR_GROUP_KICK_PEER_OK$' 20 || fail "C peer did not moderate"
  for line in 'GROUP_PEER_LIMIT 0 50' 'GROUP_VOICE 0 1' 'GROUP_TOPIC_LOCK 0 false' 'GROUP_PASSWORD 0 secret' \
    'GROUP_MODERATION 0 MOD' 'GROUP_MODERATION 0 OBSERVER' 'GROUP_MODERATION 0 USER' 'GROUP_MODERATION 0 KICK'; do
    wait_for "$WORK/node.log" "^$line\$" 10 || fail "Lean node did not see: $line"
  done
  echo PASS
  exit 0
fi
if [ "$MODE" = group-moderate-lean ]; then
  wait_for "$WORK/c-peer.log" '^GROUP_SELF_JOIN 0$' 20 || fail "C peer did not join group"
  wait_for "$WORK/node.log" '^GROUP_DID kick true$' 20 || fail "Lean node did not moderate"
  for line in 'GROUP_PEER_LIMIT 0 50' 'GROUP_VOICE 0 MODERATOR' 'GROUP_TOPIC_LOCK 0 DISABLED' 'GROUP_PASSWORD 0 secret' \
    'GROUP_MODERATION 0 MODERATOR' 'GROUP_MODERATION 0 OBSERVER' 'GROUP_MODERATION 0 USER' 'GROUP_MODERATION 0 KICK'; do
    wait_for "$WORK/c-peer.log" "^$line\$" 10 || fail "C peer did not see: $line"
  done
  grep -q '^GROUP_DID .* false$' "$WORK/node.log" && fail "Lean node moderation step failed"
  echo PASS
  exit 0
fi
case "$MODE" in
  group*)
    wait_for "$WORK/node.log" '^GROUP_PEER_JOINED 0 C peer$' 20 || fail "Lean node did not see the C peer in the group"
    wait_for "$WORK/c-peer.log" '^GROUP_MESSAGE 0 hi group$' 15 || fail "C peer got no group message"
    wait_for "$WORK/node.log" '^GROUP_MESSAGE 0 C peer echo: hi group$' 10 || fail "Lean node got no answer in the group"
    ;;
esac

if [ "$MODE" = group-tcp-save ] || [ "$MODE" = group-tcp-late ]; then
  # Restart the Lean node without UDP on a different relay. It should reconnect
  # to the C peer in the group using the saved relay. Wait first because a
  # member rate-limits repeated group state requests.
  kill $NODE_PID
  wait $NODE_PID 2>/dev/null || true
  OTHER_PORT=$((RELAY_PORT + 1))
  "$NODE" --seed "$RELAY_SEED" --tcp-port "$OTHER_PORT" --local-discovery "${C_NODES[@]}" >"$WORK/relay.log" 2>&1 &
  RELAY_PID=$!
  if [ "$MODE" = group-tcp-late ]; then
    # Wait long enough for the C peer to time out the Lean node (so the group
    # is empty when the Lean node rejoins).
    sleep 75
  else
    sleep 13
  fi
  "$NODE" --load "$WORK/lean.tox" --no-udp --local-discovery --tcp-relay "127.0.0.1:$OTHER_PORT:$RELAY_DHT" >"$WORK/node2.log" 2>"$WORK/node2-status.log" &
  NODE_PID=$!
  wait_for "$WORK/node2.log" '^GROUP_PEER_JOINED 0 C peer$' 60 || fail "Lean node did not find the C peer in the group again"
  wait_for "$WORK/node2.log" '^GROUP_JOINED 0 C group$' 30 || fail "Lean node did not rejoin group"
fi

if [ "$MODE" = group-save ]; then
  # Both save files should contain the group and be readable by the other peer.
  sleep 2
  kill $C_PID $NODE_PID
  wait 2>/dev/null || true
  CHAT=$(sed -n 's/^GROUP_CHAT_ID //p' "$WORK/c-peer.log")
  "$NODE" --load "$WORK/c.tox" --print-id >"$WORK/lean-loaded.log" 2>&1 || fail "Lean node can't read the C save file"
  grep -q "^GROUP $CHAT C group C peer C topic\$" "$WORK/lean-loaded.log" || fail "Lean node didn't find the group in the C save file"
  "$NODE" --load "$WORK/lean.tox" --print-id >"$WORK/lean-reloaded.log" 2>&1 || fail "Lean node failed to reload Lean save file"
  grep -q "^GROUP $CHAT C group Lean peer C topic\$" "$WORK/lean-reloaded.log" || fail "Lean node didn't save the group"
  "$C_PEER" --load "$WORK/lean.tox" --print-id >"$WORK/c-loaded.log" 2>&1 || fail "C peer can't read the Lean save file with a group"
  grep -q "^GROUP $CHAT\$" "$WORK/c-loaded.log" || fail "C peer didn't find the group in the Lean save file"

  # Restart with swapped profiles. Both peers should rejoin the group and
  # reconnect through the friend connection.
  "$C_PEER" --dht-nodes 8 --load "$WORK/lean.tox" >"$WORK/c-peer2.log" 2>"$WORK/c-peer2-stderr.log" &
  C_PID=$!
  wait_for "$WORK/c-peer2.log" '^TOX_ID ' 10 || fail "C peer did not start from the Lean save file"
  C_NODE="127.0.0.1:$(sed -n 's/^UDP_PORT //p' "$WORK/c-peer2.log"):$(sed -n 's/^DHT_ID //p' "$WORK/c-peer2.log")"
  "$NODE" --load "$WORK/c.tox" --status --bootstrap "$C_NODE" --group-message "back again" >"$WORK/node2.log" 2>"$WORK/node2-status.log" &
  NODE_PID=$!
  wait_for "$WORK/node2.log" '^GROUP_PEER_JOINED 0 Lean peer$' 60 || fail "swapped profiles did not reconnect in group"
  wait_for "$WORK/c-peer2.log" '^GROUP_MESSAGE 0 back again$' 15 || fail "C peer with the Lean profile got no group message"
fi

if [ "$MODE" = conference ]; then
  # Both save files should contain the conference and be readable by the other peer.
  sleep 2
  kill $C_PID $NODE_PID
  wait 2>/dev/null || true
  "$NODE" --load "$WORK/c.tox" --print-id >"$WORK/lean-loaded.log" 2>&1 || fail "Lean node can't read the C save file"
  grep -q '^CONFERENCE 0 C room$' "$WORK/lean-loaded.log" || fail "Lean node didn't find the conference in the C save file"
  "$NODE" --load "$WORK/lean.tox" --print-id >"$WORK/lean-reloaded.log" 2>&1 || fail "Lean node failed to reload Lean save file"
  grep -q '^CONFERENCE 0 C room$' "$WORK/lean-reloaded.log" || fail "Lean node didn't save the conference"
  "$C_PEER" --load "$WORK/lean.tox" --print-id >"$WORK/c-loaded.log" 2>&1 || fail "C peer can't read the Lean save file with a conference"
  grep -q "^PUBLIC_KEY $PK\$" "$WORK/c-loaded.log" || fail "C peer read another key from the Lean save file"
fi

if [ "$MODE" = save ]; then
  # Wait briefly so both peers save the updated friend name.
  sleep 2
  [ -s "$WORK/lean.tox" ] || fail "Lean node wrote no save file"
  LEAN_MODE=$(stat -c %a "$WORK/lean.tox" 2>/dev/null || stat -f %Lp "$WORK/lean.tox")
  [ "$LEAN_MODE" = 600 ] || fail "Lean save file mode is $LEAN_MODE, expected 600"
  [ -s "$WORK/c.tox" ] || fail "C peer wrote no save file"
  kill $C_PID $NODE_PID
  wait 2>/dev/null || true

  "$C_PEER" --load "$WORK/lean.tox" --print-id >"$WORK/c-loaded.log" 2>&1 || fail "C peer can't read the Lean save file"
  grep -q "^PUBLIC_KEY $PK\$" "$WORK/c-loaded.log" || fail "C peer read another key from the Lean save file"
  grep -q '^NAME Lean peer$' "$WORK/c-loaded.log" || fail "C peer read another name from the Lean save file"
  grep -q "^FRIEND $C_PK\$" "$WORK/c-loaded.log" || fail "C peer didn't find the friend in the Lean save file"

  "$NODE" --load "$WORK/c.tox" --print-id >"$WORK/lean-loaded.log" 2>&1 || fail "Lean node can't read the C save file"
  grep -q "^PUBLIC_KEY $C_PK\$" "$WORK/lean-loaded.log" || fail "Lean node read another key from the C save file"
  grep -q '^NAME C peer$' "$WORK/lean-loaded.log" || fail "Lean node read another name from the C save file"
  grep -q "^FRIEND $PK\$" "$WORK/lean-loaded.log" || fail "Lean node didn't find the friend in the C save file"

  # Restart with swapped profiles (the friend list is loaded from each save file).
  "$C_PEER" --dht-nodes 8 --load "$WORK/lean.tox" >"$WORK/c-peer2.log" 2>"$WORK/c-peer2-stderr.log" &
  C_PID=$!
  wait_for "$WORK/c-peer2.log" '^TOX_ID ' 10 || fail "C peer did not start from the Lean save file"
  C_NODE="127.0.0.1:$(sed -n 's/^UDP_PORT //p' "$WORK/c-peer2.log"):$(sed -n 's/^DHT_ID //p' "$WORK/c-peer2.log")"
  "$NODE" --load "$WORK/c.tox" --status --bootstrap "$C_NODE" --message again >"$WORK/node2.log" 2>"$WORK/node2-status.log" &
  NODE_PID=$!
  wait_for "$WORK/node2.log" "^FRIEND_ONLINE $PK\$" 40 || fail "swapped profiles failed to connect"
  wait_for "$WORK/c-peer2.log" '^MESSAGE 0 again$' 10 || fail "C peer with the Lean profile got no message"
  wait_for "$WORK/node2.log" "^MESSAGE $PK again\$" 10 || fail "Lean node with the C profile got no echo"
fi

echo PASS
