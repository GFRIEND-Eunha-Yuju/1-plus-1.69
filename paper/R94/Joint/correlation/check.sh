#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?First run replay.py in the parent directory}"
: "${LEAN_PATH:?Set LEAN_PATH to include upstream modules}"
[[ "$BUILD" = /* && -s "$BUILD/Close94.olean" ]] || exit 2
cd "$(dirname "$0")"
dest="$BUILD/correlation"
mkdir "$dest"
export LEAN_PATH="$dest:$BUILD:$LEAN_PATH" LEAN_NUM_THREADS=2
ulimit -s 65536
pids=()
for m in Composite94 Distinct94 Ceiling94 Square94 AuditExtra; do
  if grep -E '\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b' "$m.lean"; then exit 3; fi
  lean -j2 --tstack=1048576 -DautoImplicit=false -DrelaxedAutoImplicit=false -R . \
    -o "$dest/$m.olean" "$m.lean" >"$dest/$m.log"
  (cd "$dest"; leanchecker -v "$m" >"$m.check" 2>&1; grep "replaying $m" "$m.check") &
  pids+=($!)
done
cmp "$dest/AuditExtra.log" axioms.txt
if lean -j2 --tstack=1048576 --stdin >"$dest/type-test.txt" 2>&1 <<'LEAN'
import Square94
open Article169
#check Square94.explicit
#check Square94.article
example : Statement312 := Square94.article
LEAN
then
  echo 'Unexpected success without a composite bound'
  exit 1
fi
test "$(grep -c 'error:' "$dest/type-test.txt")" = 1
grep 'Type mismatch' "$dest/type-test.txt"
grep 'Square94.limit' "$dest/type-test.txt"
cmp "$dest/type-test.txt" type-test.txt
lean -j2 --tstack=1048576 TraceExtra.lean >"$dest/trace.txt"
cmp "$dest/trace.txt" trace.txt
for pid in "${pids[@]}";do wait "$pid";done
