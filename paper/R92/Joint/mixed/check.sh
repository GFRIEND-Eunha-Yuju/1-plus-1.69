#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?Set BUILD to the absolute path of the core build}"
: "${LEAN_PATH:?Provide the upstream modules}"
[[ "$BUILD" = /* && -f "$BUILD/Margin92.olean" ]]
cd "$(dirname "$0")"
out="$BUILD/mixed"
mkdir -p "$out"
export LEAN_PATH="$out:$BUILD:$LEAN_PATH" LEAN_NUM_THREADS=2
lean -j2 --tstack=1048576 -R . -o "$out/Mixed92.olean" Mixed92.lean > "$out/Mixed92.log" 2>&1
cmp axioms.txt "$out/Mixed92.log"
cd "$out"
ulimit -s 65536
leanchecker -v Mixed92 > Mixed92.check 2>&1
grep -F 'replaying Mixed92' Mixed92.check
