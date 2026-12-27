#!/usr/bin/env bash
set -euo pipefail
ROOT=/data1/home/zhuty/results/proof_remote/lab3/gb170_01a2683d_r52/work66
R71=${ROOT}/release/paper/R71
OUT=${ROOT}/release/paper/R72
LEAN=/data1/home/zhuty/results/kr59_gfriend_20261204_2303/cache/toolchain/bin/lean
printf "Lean version: "; ${LEAN} --version | head -1
printf "Mathlib pin: fc4f59e577feb1a4956671bc04ac18aaaf8cd842\n"
printf "Source hashes\n"
sha256sum ${R71}/Tail70Base.lean ${R71}/Tail70.lean ${R71}/Reserve70.lean ${R71}/RationalLedger71.lean ${OUT}/TailConstantAudit72.lean
printf "Relevant source grep\n"
grep -n -E "21712685|2\.1712685|0\.21712685|11384540|12798297|39622642|1\.1384540|1\.2798297|3\.9622642|reserve N|correctMixedCharge|copiedMixedCharge|tailNetCorrect|finalCorrect" ${R71}/Tail70Base.lean ${R71}/Tail70.lean ${R71}/Reserve70.lean ${R71}/RationalLedger71.lean
printf "Lean rational replay\n"
cd ${ROOT}/release/paper
source /data1/home/zhuty/results/proof_remote/lab3/gb170_01a2683d_r44/scripts/env
export TMPDIR=${ROOT}/tmp
export PATH=/data1/home/zhuty/results/kr59_gfriend_20261204_2303/cache/toolchain/bin:$PATH
lake env lean ${OUT}/TailConstantAudit72.lean
printf "PASS TailConstantAudit72\n"
