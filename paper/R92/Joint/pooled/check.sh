#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?Set BUILD to the absolute path of the core build}"
: "${LEAN_PATH:?Provide the upstream modules}"
[[ "$BUILD" = /* && -f "$BUILD/Margin92.olean" ]]
cd "$(dirname "$0")"
out="$BUILD/pooled"
mkdir -p "$out"
export LEAN_PATH="$out:$BUILD:$LEAN_PATH" LEAN_NUM_THREADS=2
lean -j2 --tstack=1048576 -R . -o "$out/Pooled92.olean" Pooled92.lean > "$out/Pooled92.log" 2>&1
cmp axioms.txt "$out/Pooled92.log"
cd "$out"
ulimit -s 65536
leanchecker -v Pooled92 > Pooled92.check 2>&1
grep -F 'replaying Pooled92' Pooled92.check
if lean -j2 --tstack=1048576 --stdin > type-test.txt 2>&1 <<'LEAN'
import Pooled92
open Article169
#check Pooled92.rows
#check Pooled92.margin
#check Pooled92.statement
#print axioms Pooled92.statement
example : Statement312 := Pooled92.statement
LEAN
then exit 1;fi
grep 'Type mismatch' type-test.txt;grep -F 'Top.total N ≤ Pooled92.cap N) → Statement312' type-test.txt;test "$(grep -c 'error:' type-test.txt)" = 1
cmp "$OLDPWD/type-test.txt" type-test.txt
