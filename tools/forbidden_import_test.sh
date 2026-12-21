#!/usr/bin/env bash
# Check that lean_compile rejects transitive-only and undeclared imports when
# --strict-imports is passed, while accepting a direct dependency. Also check
# that it rejects partial functions when --no-partial is passed.
set -euo pipefail

COMPILE=$1
LEAN=$2
WORK="${TEST_TMPDIR:-$(mktemp -d)}/forbidden_import"
mkdir -p "$WORK/src/Pkg" "$WORK/out_base" "$WORK/out_mid" "$WORK/out_ok" "$WORK/out_bad" "$WORK/out_missing"

# Use prelude on the four compiled files to skip loading Init under parallel
# test load. Keep the Bad* files without prelude to test plain headers; they
# stop in Python without running lean.
printf 'prelude\ninductive T | mk\ndef secret : T := T.mk\n' >"$WORK/src/Pkg/Base.lean"
printf 'prelude\nimport Pkg.Base\ndef shown : T := secret\n' >"$WORK/src/Pkg/Mid.lean"
printf 'prelude\n/- outer /- inner -/\nimport Pkg.Base\n--/\nimport Pkg.Mid\ndef ok : T := shown\n' >"$WORK/src/Pkg/Ok.lean"
printf 'import Pkg.Base\ndef bad : T := secret\n' >"$WORK/src/Pkg/Bad.lean"
printf '/- outer /- inner -/ still comment -/\nimport Pkg.Base\n' >"$WORK/src/Pkg/BadNested.lean"
printf -- '-- /-\nimport Pkg.Base\n/- -/\n' >"$WORK/src/Pkg/BadLineComment.lean"
printf 'prelude\nimport Pkg.Missing\n' >"$WORK/src/Pkg/MissingUser.lean"

"$COMPILE" "$LEAN" "$WORK/out_base" --strict-imports \
  "Pkg.Base=$WORK/src/Pkg/Base.lean"

"$COMPILE" "$LEAN" "$WORK/out_mid" --strict-imports \
  --path "$WORK/out_base" \
  --direct Pkg.Base --known Pkg.Base \
  "Pkg.Mid=$WORK/src/Pkg/Mid.lean"

# Direct import of Pkg.Mid succeeds.
"$COMPILE" "$LEAN" "$WORK/out_ok" --strict-imports \
  --path "$WORK/out_base" --path "$WORK/out_mid" \
  --direct Pkg.Mid --known Pkg.Base --known Pkg.Mid \
  "Pkg.Ok=$WORK/src/Pkg/Ok.lean"

# Transitive-only import of Pkg.Base must fail even though its .olean is on --path.
expect_forbidden() {
  local name=$1
  set +e
  err=$("$COMPILE" false "$WORK/out_bad" --strict-imports \
    --path "$WORK/out_base" --path "$WORK/out_mid" \
    --direct Pkg.Mid --known Pkg.Base --known Pkg.Mid \
    "Pkg.$name=$WORK/src/Pkg/$name.lean" 2>&1)
  rc=$?
  set -e
  if [ "$rc" -eq 0 ]; then
    echo "expected $name transitive-only import to fail, but it succeeded" >&2
    exit 1
  fi
  case "$err" in
    *"imports Pkg.Base, which is not a direct dependency"*) ;;
    *)
      echo "unexpected error for $name transitive-only import: $err" >&2
      exit 1
      ;;
  esac
}

expect_forbidden Bad
expect_forbidden BadNested
expect_forbidden BadLineComment

# Import of a module absent from --path must also fail.
set +e
"$COMPILE" "$LEAN" "$WORK/out_missing" --strict-imports \
  --path "$WORK/out_base" --path "$WORK/out_mid" \
  --direct Pkg.Mid --known Pkg.Base --known Pkg.Mid \
  "Pkg.MissingUser=$WORK/src/Pkg/MissingUser.lean" >/dev/null 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ]; then
  echo "expected missing import to fail, but it succeeded" >&2
  exit 1
fi

# A partial function must fail with --no-partial. A comment that names one is
# fine.
printf 'prelude\n-- partial def shown\n/-\npartial def shown\n-/\ninductive T | mk\n' >"$WORK/src/Pkg/NoPartial.lean"
printf 'private partial def loop : IO Unit := loop\n' >"$WORK/src/Pkg/Partial.lean"
"$COMPILE" "$LEAN" "$WORK/out_ok" --no-partial "Pkg.NoPartial=$WORK/src/Pkg/NoPartial.lean"
if err=$("$COMPILE" false "$WORK/out_bad" --no-partial "Pkg.Partial=$WORK/src/Pkg/Partial.lean" 2>&1); then
  echo "expected a partial function to fail, but it succeeded" >&2
  exit 1
fi
case "$err" in
  *"loop is partial"*) ;;
  *)
    echo "unexpected error for a partial function: $err" >&2
    exit 1
    ;;
esac

echo "forbidden_import_test: ok"
