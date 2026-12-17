#!/usr/bin/env bash
# Local run on the pinned Linux toolchain. Arguments are PROFILE and a fresh directory.
set -euo pipefail
cd "$(dirname "$0")/.."
v="$PWD/verification"
profile=$1
dest=$(realpath -m "$2")
mkdir "$dest"
exec > >(tee "$dest/build.txt") 2>&1
date -u
python3 -IBS "$v/stage.py" "$profile" --stage "$dest/formal" --packages
(cd "$dest/formal" && sha256sum --quiet -c source.sha256)
run_lake() {
  python3 -IBS "$v/run.py" "$dest/formal" "$@"
}
(cd "$dest/formal" && lake --version)
run_lake env lean --version
# Test the kernel on a correct and an incorrect statement separately.
printf '%s\n' 'import Mathlib' 'example (x : ZMod 2) : x + 0 = x := add_zero x' | run_lake env lean --stdin
rc=0
printf '%s\n' 'example : (0 : Nat) = 1 := by rfl' | run_lake env lean --stdin >"$dest/control.txt" 2>&1 || rc=$?
test "$rc" = 1
grep -F 'is not definitionally equal' "$dest/control.txt"
echo "Rejected the incorrect statement as expected."
/usr/bin/time -v python3 -IBS "$v/run.py" "$dest/formal" build Ramsey Negative
(cd "$dest/formal" && sha256sum --quiet -c source.sha256)
cmp "$v/$profile/source.sha256" "$dest/formal/source.sha256"
date -u
echo "Build completed with sources unchanged."
