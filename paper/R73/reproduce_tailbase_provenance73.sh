#!/usr/bin/env bash
set -euo pipefail

PAPER_ROOT="${PAPER_ROOT:-${1:-$(pwd)}}"
OUT_DIR="${OUT_DIR:-$PAPER_ROOT/R73}"
AUDIT_FILE="${AUDIT_FILE:-$OUT_DIR/TailBaseProvenance73.lean}"
mkdir -p "$OUT_DIR"

printf 'Lean version\n'
lean --version

printf '\nExact source locations\n'
for value in 4.9861635 5.4753144 10.6415096 0.5660375 0.9666669; do
  printf '\n=== %s ===\n' "$value"
  grep -RIn --exclude-dir=.lake --exclude='*.olean' --exclude='*.ilean' \
    --include='*.lean' --include='*.py' --include='*.md' \
    "$value" "$PAPER_ROOT/R64" "$PAPER_ROOT/R66" "$PAPER_ROOT/R71" 2>/dev/null || true
done

printf '\nLean rational audit\n'
if [[ -n "${LEAN_PATH:-}" ]]; then
  lean "$AUDIT_FILE" | tee "$OUT_DIR/TailBaseProvenance73.build.log"
else
  (cd "$PAPER_ROOT" && lake env lean "$AUDIT_FILE") | tee "$OUT_DIR/TailBaseProvenance73.build.log"
fi

printf '\nSHA256\n'
sha256sum "$AUDIT_FILE" "$OUT_DIR/TailBaseProvenance73.build.log"
