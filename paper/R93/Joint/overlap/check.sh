#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?First run replay.py in the parent directory}"
: "${LEAN_PATH:?Set LEAN_PATH to include upstream modules}"
[[ "$BUILD" = /* && -s "$BUILD/Close93.olean" ]] || exit 2
cd "$(dirname "$0")"
dest="$BUILD/overlap"
mkdir "$dest"
export LEAN_PATH="$dest:$BUILD:$LEAN_PATH" LEAN_NUM_THREADS=2
lean -j2 --tstack=1048576 -DautoImplicit=false -DrelaxedAutoImplicit=false -R . \
  -o "$dest/Overlap93.olean" Overlap93.lean >"$dest/Overlap93.log"
cmp "$dest/Overlap93.log" axioms.txt
(cd "$dest"; ulimit -s 65536; leanchecker -v Overlap93 >Overlap93.check 2>&1; grep 'replaying Overlap93' Overlap93.check)
lean -j2 --tstack=1048576 TraceOverlap.lean >"$dest/trace.txt"
cmp "$dest/trace.txt" trace.txt
if lean -j2 --tstack=1048576 --stdin >"$dest/type-test.txt" 2>&1 <<'LEAN'
import Overlap93
open Article169
#check Overlap93.article
#check Overlap93.merged
example : Statement312 := Overlap93.article
LEAN
then
  echo 'Unexpected success without a bound on the Euler mass'
  exit 1
fi
test "$(grep -c 'error:' "$dest/type-test.txt")" = 1
grep 'Type mismatch' "$dest/type-test.txt"
grep 'Overlap93.limit N' "$dest/type-test.txt"
