#!/usr/bin/env bash
# Explicit export and kernel checks on a finished and inspected build.
# Usage is replay.sh PROFILE DIR [all|negative|export|kernels|default]
set -euo pipefail
cd "$(dirname "$0")/.."
v="$PWD/verification"
profile=$1
d=$(realpath "$2")
python3 -IBS "$v/stage.py" "$profile"
python3 -IBS "$v/audit.py" "$profile" "$d" --inspect
(cd "$d/formal" && sha256sum --quiet -c source.sha256)
tool() {
  /usr/bin/time -f 'Exit %x. Seconds %e. Max RSS %M KiB.' python3 -IBS "$v/run.py" "$d/formal" "$@"
}
output="$d/complete.ndjson"
export_all() {
  local -a names
  mapfile -t names < <(awk -F'\t' '$1=="D" {print $2}' "$d/inventory.tsv")
  printf 'Exporting all %d distinct local names and dependencies.\n' "${#names[@]}"
  tool env leanexport Ramsey -- \
    Quot Quot.mk Quot.lift Quot.ind "${names[@]}" propext Quot.sound Classical.choice \
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor \
    Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char \
    optParam autoParam semiOutParam outParam > "$output"
  sha256sum "$output"
  wc -lc "$output"
  python3 -IBS "$v/exports.py" "$output" "$d/inventory.tsv" | tee "$d/export-check.txt"
}
negative() {
  local theorem rc=0
  theorem=$(head -1 "$d/pairs.tsv" | cut -f1)
  tool env leanexport Negative -- Quot Quot.mk Quot.lift Quot.ind "$theorem" \
    propext Quot.sound Classical.choice > "$d/negative.ndjson"
  sha256sum "$d/negative.ndjson"
  tool comparator --config "$d/negative.json" --challenge-from-export "$output" \
    --solution-from-export "$d/negative.ndjson" >"$d/negative.txt" 2>&1 || rc=$?
  cat "$d/negative.txt"
  test "$rc" -eq 1
  grep -Fxq "error: Challenge and solution theorem statement do not match: '$theorem'" "$d/negative.txt"
  echo 'The comparator rejected the extra hypothesis.'
}
kernels() {
  test "$(sha256sum "$output"|cut -f1 -d' ')" = "$(head -1 "$d/export-check.txt"|cut -f1 -d' ')"
  tool check --from-export "$output" --paranoid
}
# With no explicit export the comparator launches Lake from a separately
# isolated copy of the project. Put the locked dependencies inside that tree.
local_packages() {
  local p="$d/formal/.lake/packages" src="$(realpath "$PWD/formal/.lake/packages")" temp
  if test -L "$p"; then
    test "$(readlink -f "$p")" = "$src"
    temp=$(mktemp -d "$d/formal/.lake/copy-XXXXXXXX")
    cp -a --reflink=auto "$src" "$temp/"
    test ! -L "$temp/packages"
    mv "$p" "$d/initial-packages-link"
    mv "$temp/packages" "$p"
    rmdir "$temp"
    echo 'Local copy of the pinned dependencies ready.'
  fi
  test -d "$p"
  test ! -L "$p"
}
date -u
case "${3:-all}" in
  export)   export_all ;;
  negative) negative ;;
  kernels)  kernels ;;
  default)  local_packages; tool check ;;
  all)      export_all; negative; kernels ;;
  *)        exit 2 ;;
esac
(cd "$d/formal" && sha256sum --quiet -c source.sha256)
date -u
echo "Completed ${3:-all} without modifying the sources."
