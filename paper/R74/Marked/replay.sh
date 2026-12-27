#!/usr/bin/env bash
# Run from this directory with Lean 4.36.0 and the upstream project on LEAN_PATH.
set -euo pipefail
: "${BUILD:?choose an empty external build directory}"
: "${LEAN_PATH:?provide the upstream object directories}"
mkdir -p "$BUILD"
test -z "$(ls -A "$BUILD")"
export LEAN_PATH="$BUILD:$LEAN_PATH"
lean --version
for m in R74Marked R74Quartic R74RefundCredit R74RefundPooled R74MarkedGrid AuditMarked74
do
  lean -j2 -M22000 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    --tstack=1048576 -o "$BUILD/$m.olean" "$m.lean" > "$BUILD/$m.log" 2>&1 ||
    { tail -40 "$BUILD/$m.log"; exit 1; }
  if grep -Eq 'sorryAx|declaration uses .*sorry|error:' "$BUILD/$m.log"; then exit 1; fi
  echo "PASS $m"
done
grep "^'Article169\." "$BUILD/AuditMarked74.log" > "$BUILD/checked.txt"
diff -u declarations.txt "$BUILD/checked.txt"
echo "PASS declarations"
