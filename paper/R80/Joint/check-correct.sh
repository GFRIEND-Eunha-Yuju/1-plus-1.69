#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?Specify the absolute path to the core build}"
: "${LEAN_PATH:?Provide the prepared upstream objects}"
cd "$(dirname "$0")"
[[ "$BUILD" = /* && -f "$BUILD/Single80.olean" ]]
folder="$BUILD/corrected"
mkdir "$folder"
export LEAN_PATH="$folder:$BUILD:$LEAN_PATH" LEAN_NUM_THREADS=2
lean -j2 --tstack=1048576 -M32768 -DautoImplicit=false -DrelaxedAutoImplicit=false -R . -o "$folder/Correct80.olean" Correct80.lean >"$folder/Correct80.log" 2>&1
diff -u correct.txt "$folder/Correct80.log"
( cd "$folder"; leanchecker -v Correct80 >Correct80.check 2>&1; grep -F 'replaying Correct80' Correct80.check )
lean -j2 --tstack=1048576 TraceCorrect80.lean >"$folder/trace-correct.txt" 2>&1
if test -f trace-correct.txt;then diff -u trace-correct.txt "$folder/trace-correct.txt";fi
