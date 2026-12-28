#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?Set BUILD to the absolute path of the core build}"
: "${LEAN_PATH:?Set LEAN_PATH to the prepared upstream modules}"
export LEAN_PATH="$BUILD:$LEAN_PATH"
[[ "$BUILD" = /* && -s "$BUILD/Gap102.olean" ]]
if lean -j2 --tstack=1048576 --stdin >"$BUILD/type-test.txt" 2>&1 <<'LEAN'
import Gap102
import Count102
open Article169
#check Gap102.article
#check Gap102.forced
#check Count102.one_plus_1p908592755139187022
#check Gap102.combined
#print axioms Gap102.article
example : Statement312 := Gap102.article
example : ∀ N : ℕ, Even N → GoldbachBelowTwo.E 7 14000 ≤ N → GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := Count102.one_plus_1p908592755139187022
LEAN
then
  echo 'The article statement was accepted without an input. Review the interface.'
  exit 1
fi
grep -F 'Type mismatch' "$BUILD/type-test.txt"
grep -F 'Gap102.deficit' "$BUILD/type-test.txt"
test "$(grep -c 'error:' "$BUILD/type-test.txt")" = 2
