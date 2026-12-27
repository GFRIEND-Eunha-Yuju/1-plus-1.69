#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?Set BUILD to the absolute path of the core build}"
: "${LEAN_PATH:?Provide the upstream modules}"
[[ "$BUILD" = /* && -f "$BUILD/Close91.olean" ]]
cd "$(dirname "$0")"
out="$BUILD/projection"
mkdir -p "$out"
export LEAN_PATH="$out:$BUILD:$LEAN_PATH" LEAN_NUM_THREADS=2
lean -j2 --tstack=1048576 -R . -o "$out/Projection91.olean" Projection91.lean > "$out/Projection91.log" 2>&1
cmp axioms.txt "$out/Projection91.log"
cd "$out"
ulimit -s 65536
leanchecker -v Projection91 > Projection91.check 2>&1
grep -F 'replaying Projection91' Projection91.check
