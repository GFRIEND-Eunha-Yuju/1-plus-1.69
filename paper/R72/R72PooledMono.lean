import Strong66

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical

namespace Article169.R72PooledMono
open Finset Filter Sift Charge55
open Article169

variable {N : ℕ}

/-- Joint.Pooled is monotone in its error parameter in the increasing direction. -/
theorem pooled_mono {e_lo e_hi : ℝ} (horder : e_lo ≤ e_hi)
    (hH : 0 ≤ H N) (h : Joint.Pooled N e_lo) :
    Joint.Pooled N e_hi := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  calc
    (R - 18 * e_hi) * H N ≤ (R - 18 * e_lo) * H N := by
      apply mul_le_mul_of_nonneg_right _ hH
      linarith
    _ ≤ Bonferroni.lower N ordinary k (Joint.combined N) := hk

/-- A target proof implies the presently proved pooled statement. -/
theorem target_implies_current {N : ℕ} (hH : 0 ≤ H N)
    (h : Joint.Pooled N 1.699998) :
    Joint.Pooled N 1.710929119554 :=
  pooled_mono (by norm_num) hH h

/-- The present statement cannot be weakened to the target by monotonicity. -/
theorem current_is_smaller_parameter :
    (1.699998 : ℝ) < 1.710929119554 := by norm_num

/-- The coefficient required by the target is strictly above the current rounded lower
coefficient. -/
theorem target_coefficient_gt_current :
    (R - 18 * (1.699998 : ℝ)) > (63.549675117915 : ℝ) := by
  norm_num [R]

/-- The coefficient in the existing Strong66 lower estimate is below the target
coefficient. -/
theorem current_coefficient_lt_target :
    (R - 18 * (1.710929119554 : ℝ)) < (R - 18 * (1.699998 : ℝ)) := by
  norm_num

/-- The exact scalar increment between the two pooled thresholds. -/
theorem coefficient_gap :
    (R - 18 * (1.699998 : ℝ)) -
      (R - 18 * (1.710929119554 : ℝ)) =
        (196760151972 : ℝ) / 10^12 := by
  norm_num

/-- The rounded target budget is sufficient for the exact target coefficient. -/
theorem rounded_target_budget :
    R - 18 * (1.699998 : ℝ) ≤ (63.746435269887 : ℝ) := by
  norm_num [R]

/-- A direct lower-sum estimate at the rounded target budget closes
Joint.Pooled N 1.699998. -/
theorem pooled_of_target_sum {N : ℕ} (hn : threshold ≤ N)
    (h : (63.746435269887 : ℝ) * H N ≤
      sumAP N (small N ordinary) (Joint.combined N)) :
    Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  change (R - 18 * (1.699998 : ℝ)) * H N ≤
    sumAP N (small N ordinary) (Joint.combined N)
  have hH : 0 < H N := P13.hpos (above hn)
  nlinarith [h, rounded_target_budget]

/-- The threshold quantifier is preserved when the target sum estimate is
available uniformly above the same explicit threshold. -/
theorem pooled_eventually_of_target_sum
    (h : ∀ N : ℕ, Even N → threshold ≤ N →
      (63.746435269887 : ℝ) * H N ≤
        sumAP N (small N ordinary) (Joint.combined N)) :
    ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.699998 := by
  filter_upwards [eventually_ge_atTop threshold] with N hN he
  exact pooled_of_target_sum hN (h N he hN)

/-- The current Strong66 theorem has the same threshold shape, but its lower
coefficient is insufficient for the target. -/
theorem current_strong66_shape {N : ℕ} (hn : threshold ≤ N)
    (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.710929119554 :=
  Strong66.pooled hn he hb

#print axioms pooled_mono
#print axioms target_implies_current
#print axioms pooled_of_target_sum
#print axioms pooled_eventually_of_target_sum
end Article169.R72PooledMono


namespace Article169.R72PooledMono
open Article169
theorem explicit_threshold : threshold = E 7 14000 := rfl
#print axioms explicit_threshold
end Article169.R72PooledMono
