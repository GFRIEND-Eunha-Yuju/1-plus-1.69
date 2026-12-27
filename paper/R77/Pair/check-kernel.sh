#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?Set BUILD to the folder produced by replay.py}"
: "${LEAN_PATH:?Set LEAN_PATH to the prepared upstream modules}"
[[ "$BUILD" = /* && -f "$BUILD/AuditPair77.olean" ]] || exit 2
export LEAN_PATH="$BUILD:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 65536
cd "$BUILD"
printf '%s\n' *.olean | xargs -n1 -P "${JOBS:-3}" bash -c '
  set -eu
  m="${1%.olean}"
  leanchecker -v "$m" > "$m.check" 2>&1
  grep -F "replaying $m" "$m.check"
' verify
