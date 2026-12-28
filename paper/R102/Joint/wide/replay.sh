#!/usr/bin/env bash
# Run from the parent after its replay. BUILD is the absolute main build path.
set -euo pipefail
: "${BUILD:?Set BUILD to the verified main build}"
: "${LEAN_PATH:?Set LEAN_PATH to the upstream build paths}"
[[ "$BUILD" = /* && -s "$BUILD/Gap102.olean" && -s "$BUILD/Count102.olean" ]]
sha256sum -c SHA256SUMS > /dev/null
cd wide
export OUT="${WIDE_BUILD:-$BUILD/wide}"
[[ "$OUT" = /* ]]
mkdir "$OUT"
export LEAN_PATH="$OUT:$BUILD:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 524288
compile_wide() {
  local m="$1"
  lean -j2 -M96000 --tstack=262144 -R . -o "$OUT/$m.olean" "$m.lean" > "$OUT/$m.log" 2>&1 || {
    tail -20 "$OUT/$m.log"
    return 1
  }
  if grep -E 'sorryAx|error:' "$OUT/$m.log";then return 1;fi
  echo "built $m"
}
export -f compile_wide
compile_wide WideDefs
compile_wide WideCover
printf '%s\n' Wide{6,7}B{0..11} | xargs -P "${WIDE_JOBS:-1}" -n1 bash -ec 'compile_wide "$1"' compile
compile_wide WideJoin
compile_wide WideUse
compile_wide WideAudit
cmp "$OUT/WideAudit.log" declarations.txt
(
  cd "$OUT"
  printf '%s\n' WideDefs WideCover Wide{6,7}B{0..11} WideJoin WideUse WideAudit |
    xargs -P "${WIDE_JOBS:-1}" -n1 bash -ec '
      leanchecker -v "$1" >"$1.check" 2>&1
      grep -F "replaying $1" "$1.check"
    ' verify
)
lean -j2 --tstack=262144 TraceWide.lean >"$OUT/trace.txt"
test "$(grep -Fc 'flagged=#[] unresolved=#[]' "$OUT/trace.txt")" = 7
if lean -j2 --tstack=262144 --stdin >"$OUT/type-test.txt" 2>&1 <<'LEAN'
import WideUse
open Article169
#check Wide102.net_margin
#check Wide102.sufficient
#check Wide102.existence
example : Statement312 := Wide102.sufficient
example (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := Wide102.existence N he hn
LEAN
then exit 2;fi
test "$(grep -c 'error: Type mismatch' "$OUT/type-test.txt")" = 2
cmp "$OUT/type-test.txt" type-test.txt

