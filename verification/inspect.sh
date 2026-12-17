#!/usr/bin/env bash
# Inspect one finished build. Usage is inspect.sh PROFILE DIR.
set -euo pipefail
cd "$(dirname "$0")/.."
v="$PWD/verification"
profile=$1
d=$(realpath "$2")
grep -Fxq 'Build completed with sources unchanged.' "$d/build.txt"
python3 -IBS "$v/stage.py" "$profile"
(cd "$d/formal" && sha256sum --quiet -c source.sha256)
python3 -IBS "$v/audit.py" "$profile" "$d"
read_lean() {
  local src=$1 out=$2
  printf 'Inspect %s at ' "$src"
  date -u
  if ! python3 -IBS "$v/run.py" "$d/formal" env lean -DwarningAsError=true --stdin <"$src" >"$d/$out"; then
    tail -12 "$d/$out"
    exit 1
  fi
  sha256sum "$d/$out"
}
read_lean "$v/Types.lean" types.txt
read_lean "$d/Audit.lean" axioms.txt
read_lean "$v/Inventory.lean" inventory.tsv
read_lean "$v/Signatures.lean" signatures.jsonl
python3 -IBS "$v/audit.py" "$profile" "$d" --inspect | tee "$d/inspection.txt"
(cd "$d/formal" && sha256sum --quiet -c source.sha256)
date -u
