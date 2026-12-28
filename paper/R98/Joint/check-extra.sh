#!/usr/bin/env bash
set -euo pipefail
: "${BUILD:?Set BUILD to the output of replay.py}"
: "${LEAN_PATH:?Provide upstream Lean objects}"
export LEAN_PATH="$BUILD:$LEAN_PATH"
lean -j2 -DautoImplicit=false --tstack=1048576 --stdin <<'LEAN'
import Gap98
open Article169 Finset Real
set_option maxRecDepth 65536

theorem rest_floor {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    8.99e-99 * H N ≤ Gap98.rest N := by
  have h0 : 0 ≤ A96N17.clip N := by
    unfold A96N17.clip
    exact add_nonneg (A96N17.kept_nn _ _ _)
      (div_nonneg (add_nonneg (A96N17.kept_nn _ _ _)
        (A96N17.kept_nn _ _ _)) (by norm_num))
  have h1 := h0.trans (A97N12.clip_le N)
  have h2 := A96N11.supplement_nn N
  unfold Gap98.rest A95N19.exclusions
  exact (A97N11.gain_floor hn he).trans (le_add_of_nonneg_left (by positivity))

#print axioms rest_floor

theorem five_ranks {N : ℕ} (hn : threshold ≤ N) (he : Even N)
    (h : Rows93.ranks N ≤ 14.13363107984548818 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have sum (S : Finset ℕ) : 0 ≤ ∑ q ∈ S, A94N13.slack N q :=
    sum_nonneg fun _ _ => A94N13.slack_nn hn he _
  have h₁ : 0 ≤ A94N13.prices N (A94N13.slack N) := by
    unfold A94N13.prices
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sum _))
      (mul_nonneg (by norm_num) (sum _))) (mul_nonneg (by norm_num) (sum _))
  have h₂ : 0 ≤ A94N13.negative N :=
    sum_nonneg fun _ _ => sub_nonneg.mpr (le_abs_self _)
  have h₃ : 0 ≤ A94N13.lastErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 ≤ A98N14.credit N := by
    unfold A98N14.credit A98N14.returned
    linarith only [h₁,h₂,h₃,A78N17.plus_nonneg N,Rows94.retained_nn hn,
      J07a.credit_nonneg N,V17.saving_nonneg N,R70A11.refund_nonneg N,
      div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
      Nat.cast_nonneg (α:=ℝ) (A95N02.far N).card,B95N09.refund_nn hn he]
  have hm := A98N14.margin hn he
  unfold A98N14.gap at hm
  linarith only [hm,h,hc]

#print axioms five_ranks
LEAN
