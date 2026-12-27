#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?Set BUILD to the absolute path of the core build}"
: "${LEAN_PATH:?Provide the upstream modules}"
[[ "$BUILD" = /* && -f "$BUILD/Close91.olean" ]]
cd "$(dirname "$0")"
out="$BUILD/integer"
mkdir -p "$out"
export LEAN_PATH="$out:$BUILD:$LEAN_PATH" LEAN_NUM_THREADS=2
lean -j2 --tstack=1048576 -R . -o "$out/Integer91.olean" Integer91.lean > "$out/Integer91.log" 2>&1
cmp axioms.txt "$out/Integer91.log"
cd "$out"
ulimit -s 65536
leanchecker -v Integer91 > Integer91.check 2>&1
grep -F 'replaying Integer91' Integer91.check
