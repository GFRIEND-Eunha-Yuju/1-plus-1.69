#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${BUILD:?Set BUILD to a new absolute directory for the replay}"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled project and Mathlib dependencies}"
[[ "$BUILD" = /* ]] || exit 2
mkdir "$BUILD"
sha256sum -c SHA256SUMS
lean --version | tee "$BUILD/lean-version.txt" | grep -F '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
export LEAN_PATH="$BUILD:$LEAN_PATH"
export LEAN_NUM_THREADS=2
ulimit -s 65536
for m in MarkedRank74 PooledProbe74 MarkedReduction74 JointRank74 JointRankAudit74 Retained74 RetainedAudit74; do
  lean -j2 -M22000 --tstack=1048576 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -o "$BUILD/$m.olean" "$m.lean" >"$BUILD/$m.log" 2>&1
  LEAN_NUM_THREADS=1 leanchecker -v "$m" >"$BUILD/$m.check" 2>&1
  grep -F "replaying $m" "$BUILD/$m.check"
done
cat "$BUILD"/{PooledProbe74,JointRankAudit74,RetainedAudit74}.log |
  grep 'depends on axioms:' > "$BUILD/axioms.txt"
diff -u axioms.txt "$BUILD/axioms.txt"
