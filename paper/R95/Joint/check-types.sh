#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?Set BUILD to the absolute path of the core build}"
: "${LEAN_PATH:?Set LEAN_PATH to the prepared upstream modules}"
export LEAN_PATH="$BUILD:$LEAN_PATH"
[[ "$BUILD" = /* && -s "$BUILD/Pair95.olean" ]]
if lean -j2 --tstack=1048576 --stdin >"$BUILD/type-test.txt" 2>&1 <<'LEAN'
import Refined95
open Article169
#check Pair95.article
#check Pair95.explicit
#check Refined95.sufficient
#check Refined95.explicit
#print axioms Pair95.article
example : Statement312 := Pair95.article
example : Statement312 := Refined95.sufficient
LEAN
then
  echo 'The article statement was accepted without an input. Review the interface.'
  exit 1
fi
grep -F 'Type mismatch' "$BUILD/type-test.txt"
grep -F 'Pair95.quadLimit' "$BUILD/type-test.txt"
test "$(grep -c 'error:' "$BUILD/type-test.txt")" = 2
