#!/usr/bin/env bash
# After two clean builds, their inspections and export checks.
set -euo pipefail
cd "$(dirname "$0")/.."
v="$PWD/verification"
profile=$1
a=$(realpath "$2")
b=$(realpath "$3")
test "$a" != "$b"
python3 -IBS "$v/stage.py" "$profile"
for d in "$a" "$b"; do
  python3 -IBS "$v/audit.py" "$profile" "$d" --inspect
  (cd "$d/formal" && sha256sum --quiet -c source.sha256)
done
date -u
for f in formal/source.sha256 Audit.lean pairs.tsv positive.json negative.json types.txt \
    inventory.tsv signatures.jsonl axioms.txt inspection.txt export-check.txt complete.ndjson; do
  cmp "$a/$f" "$b/$f"
  sha256sum "$a/$f"
done
/usr/bin/time -f 'Exit %x. Seconds %e. Max RSS %M KiB.' python3 -IBS "$v/run.py" "$a/formal" \
  comparator --config "$a/positive.json" --challenge-from-export "$a/complete.ndjson" \
  --solution-from-export "$b/complete.ndjson" --paranoid
for d in "$a" "$b"; do
  (cd "$d/formal" && sha256sum --quiet -c source.sha256)
done
date -u
echo 'Both builds agree.'
