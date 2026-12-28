#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?Set BUILD to the absolute path of the core build}"
: "${LEAN_PATH:?Set LEAN_PATH to the prepared upstream modules}"
export LEAN_PATH="$BUILD:$LEAN_PATH"
[[ "$BUILD" = /* && -s "$BUILD/Narrow96.olean" ]]
if lean -j2 --tstack=1048576 --stdin >"$BUILD/type-test.txt" 2>&1 <<'LEAN'
import Narrow96
import Count96
open Article169
#check Risk96.article
#check Narrow96.paper
#check Count96.one_plus_1p908596702442094580
#check Narrow96.small
#print axioms Risk96.article
example : Statement312 := Risk96.article
example : ∀ N : ℕ, Even N → GoldbachBelowTwo.E 7 14000 ≤ N → GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := Count96.one_plus_1p908596702442094580
LEAN
then
  echo 'The article statement was accepted without an input. Review the interface.'
  exit 1
fi
grep -F 'Type mismatch' "$BUILD/type-test.txt"
grep -F 'Risk96.limit' "$BUILD/type-test.txt"
test "$(grep -c 'error:' "$BUILD/type-test.txt")" = 2
