#!/usr/bin/env bash
# Prerequisite: build C0 via verification/C0/replay.sh build, then pass its replay directory here.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
c0=$(realpath "$here/..")
root=$(realpath "$c0/../..")
if [ "$#" -ne 1 ]; then
  echo "Usage: bash verification/C0/resilience/replay.sh <c0-replay-dir>" >&2
  exit 2
fi
staged=$(realpath "$1")
(cd "$staged" && sha256sum --quiet -c "$c0/formal.sha256")
mkdir -p "$root/.cache"
out=$(mktemp -d "$root/.cache/c0-edit-replay-XXXXXXXX")
echo "Replay directory $out"
cd "$staged/formal"
lake env bash "$here/compile.sh" "$out"
rc=0
lake comparator --config "$here/negative.json" --challenge-from-export "$out/resilience.ndjson" \
  --solution-from-export "$out/negative.ndjson" > "$out/negative.txt" 2>&1 || rc=$?
cat "$out/negative.txt"
test "$rc" -eq 1
grep -Fxq "error: Challenge and solution theorem statement do not match: 'BinaryRamsey.Paper.resilience'" "$out/negative.txt"
echo 'Rejected an additional hypothesis.'
lake check --from-export "$out/resilience.ndjson" --paranoid
(cd "$staged" && sha256sum --quiet -c "$c0/formal.sha256")
echo 'Resilience replay passed.'
