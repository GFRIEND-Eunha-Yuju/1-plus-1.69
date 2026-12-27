#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?Set BUILD to the compiled Joint module directory}"
: "${LEAN_PATH:?Set LEAN_PATH to the upstream object directories}"
[[ "$BUILD" = /* && -f "$BUILD/Close87.olean" ]] || exit 2
cd "$(dirname "$0")"
P="$BUILD/Article"
mkdir -p "$P"
export LEAN_PATH="$P:$BUILD:$LEAN_PATH" LEAN_NUM_THREADS=2
lean -j2 -M26000 -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=1048576 -R . -o "$P/Price87.olean" Price87.lean >"$P/Price87.log" 2>&1
[[ "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$P/Price87.log")" = 6 ]]
cmp declarations.txt "$P/Price87.log"
cd "$P"
ulimit -s 65536
leanchecker -v Price87 >Price87.check 2>&1
grep -F 'replaying Price87' Price87.check

