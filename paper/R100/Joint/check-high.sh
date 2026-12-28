#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?Set BUILD to the output folder of replay.py}"
: "${LEAN_PATH:?Set LEAN_PATH to the upstream object directories}"
[[ "$BUILD" = /* && -f "$BUILD/Rank100.olean" ]] || exit 2
out="$BUILD/high"
mkdir "$out"
export LEAN_PATH="$BUILD:$LEAN_PATH" LEAN_NUM_THREADS=2
ulimit -s 65536
lean -j2 --tstack=1048576 -R high -o "$out/High100.olean" high/High100.lean > "$out/high.txt"
export LEAN_PATH="$out:$LEAN_PATH"
(cd "$out" && leanchecker -v High100 > high.check 2>&1 && grep -F 'replaying High100' high.check)
lean -j2 --tstack=1048576 high/TraceHigh100.lean > "$out/trace.txt"
grep -c 'flagged=#\[\] unresolved=#\[\]' "$out/trace.txt"
