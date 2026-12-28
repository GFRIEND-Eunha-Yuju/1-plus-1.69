#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?Point BUILD at the core build}"
: "${LEAN_PATH:?Set LEAN_PATH to the upstream dependencies}"
[[ "$BUILD" = /* && -f "$BUILD/Gap99.olean" ]]
cd "$(dirname "$0")/transfer"
export LEAN_PATH="$BUILD/transfer:$BUILD:$LEAN_PATH" LEAN_NUM_THREADS=2
mkdir "$BUILD/transfer"
ulimit -s 65536
lean -j2 --tstack=1048576 -DautoImplicit=false -DrelaxedAutoImplicit=false -R . -o "$BUILD/transfer/Local99.olean" Local99.lean > "$BUILD/transfer/local.txt" 2>&1
grep -c "'Article169.Local99.*depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$BUILD/transfer/local.txt" | grep -x 6
leanchecker -v Local99 >"$BUILD/transfer/local.check" 2>&1 &
p=$!
lean -j2 --tstack=1048576 TraceLocal99.lean >"$BUILD/transfer/trace.txt" 2>&1
wait "$p"
grep -F 'replaying Local99' "$BUILD/transfer/local.check"
