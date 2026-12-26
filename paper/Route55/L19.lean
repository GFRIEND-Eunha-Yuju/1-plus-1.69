import GoldbachBelowTwo.Sieve.BuchstabFunctions.Monotonicity
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit upper bounds for the upper linear sieve function. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

namespace Article169.BL19
open Real GoldbachBelowTwo.Sieve MeasureTheory intervalIntegral

variable {s a : ℝ}

/-- The decreasing harmonic approximation at a power of two bounds Euler's constant. -/
theorem gamma_upper : eulerMascheroniConstant < 0.57734 := by
  have hh : harmonic 4096 ≤ (8895104 / 1000000 : ℚ) := by decide +kernel
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at hh'
  have hg := eulerMascheroniConstant_lt_eulerMascheroniSeq' 4096
  rw [eulerMascheroniSeq', ite_eq_right (by decide : (4096 : ℕ) ≠ 0),
    show (↑(4096 : ℕ) : ℝ) = 2^12 by norm_num, log_pow, Nat.cast_ofNat] at hg
  linarith only [hg, hh', log_two_gt_d9]

/-- Normalization for both linear sieve functions. -/
theorem cBuchstab_upper : cBuchstab ≤ 3.563 := by
  have h := (exp_le_exp.mpr gamma_upper.le).trans
    (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 8))
  unfold cBuchstab
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- A reciprocal bound at any positive starting point up to three. -/
theorem F_le_reciprocal (ha : 0 < a) (ha3 : a ≤ 3) (hs : a ≤ s) :
    buchstabF cBuchstab s ≤ 3.563 / a := by
  refine (buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr ha)
    (Set.mem_Ioi.mpr (ha.trans_le hs)) hs).trans ?_
  rw [buchstabF_on_zero_three _ ha ha3]
  exact div_le_div_of_nonneg_right cBuchstab_upper ha.le

theorem F_le_152 (hs : 2.359 ≤ s) : buchstabF cBuchstab s ≤ 1.52 :=
  (F_le_reciprocal (by norm_num) (by norm_num) hs).trans (by norm_num)

theorem F_le_120 (hs : 3 ≤ s) : buchstabF cBuchstab s ≤ 1.2 :=
  (F_le_reciprocal (by norm_num) le_rfl hs).trans (by norm_num)

/-- The tangent to the logarithm at 4/3 gives an integrable upper bound
for the first delayed contribution. -/
private theorem tangent {t : ℝ} (ht : 2 ≤ t) :
    log (t - 1) / t ≤ 0.75 - 1.462 * (1 / t) := by
  have ht0 : 0 < t := by linarith
  have hx : 0 < t - 1 := by linarith
  have h := log_le_sub_one_of_pos (div_pos hx (by norm_num : (0 : ℝ) < 4 / 3))
  rw [log_div hx.ne' (by norm_num), show (4 : ℝ) = 2^2 by norm_num,
    log_div (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat] at h
  rw [div_le_iff₀ ht0, sub_mul, mul_assoc, one_div, inv_mul_cancel₀ ht0.ne', mul_one]
  linarith only [h, log_two_lt_d9, log_three_gt_d9]

/-- A closed upper bound for the integral, valid at any upper endpoint above two. -/
theorem integral_upper (ha : 2 ≤ a) :
    (∫ t in (2 : ℝ)..a, log (t - 1) / t) ≤ 0.75 * (a - 2) - 1.462 * log (a / 2) := by
  have hi : IntervalIntegrable (fun t : ℝ => log (t - 1) / t) volume 2 a := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ha]
    refine ContinuousOn.div ?_ continuousOn_id fun t ht => by linarith [ht.1]
    exact ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun t ht => by
      linarith [ht.1]
  have hr : IntervalIntegrable (fun t : ℝ => 1 / t) volume 2 a := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ha]
    exact continuousOn_const.div continuousOn_id fun t ht => by linarith [ht.1]
  have hd : ∀ t ∈ Set.uIcc (2 : ℝ) a, HasDerivAt log (1 / t) t := by
    intro t ht
    rw [Set.uIcc_of_le ha] at ht
    simpa only [one_div] using Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)
  calc
    _ ≤ ∫ t in (2 : ℝ)..a, 0.75 - 1.462 * (1 / t) :=
      integral_mono_on ha hi (intervalIntegrable_const.sub (hr.const_mul _))
        fun _ ht => tangent ht.1
    _ = _ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hr.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_eq_sub_of_hasDerivAt hd hr, log_div (by linarith) (by norm_num), smul_eq_mul]
      ring

/-- One recursion at any anchor in [3,5], followed by monotonicity on the full tail. -/
theorem F_le_recursion (h3 : 3 ≤ a) (h5 : a ≤ 5) (hs : a ≤ s) :
    buchstabF cBuchstab s ≤
      3.563 / a * (1 + 0.75 * (a - 3) - 1.462 * log ((a - 1) / 2)) := by
  have ha : 0 < a := by linarith
  refine (buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr ha)
    (Set.mem_Ioi.mpr (ha.trans_le hs)) hs).trans ?_
  rw [buchstabF_eq_on_3_5 _ h3 h5]
  have h2 : 2 ≤ a - 1 := by linarith
  have hi : 0 ≤ ∫ t in (2 : ℝ)..(a - 1), log (t - 1) / t := by
    refine intervalIntegral.integral_nonneg h2 fun t ht => ?_
    exact div_nonneg (log_nonneg (by linarith [ht.1])) (by linarith [ht.1])
  exact mul_le_mul (div_le_div_of_nonneg_right cBuchstab_upper ha.le)
    (by linarith only [integral_upper h2]) (by linarith only [hi]) (by positivity)

/-- Two positive logarithm series terms suffice at the anchor 3.7. -/
theorem F_le_10461 (hs : 3.7 ≤ s) : buchstabF cBuchstab s ≤ 1.0461 := by
  have h := Real.sum_range_le_log_div (by norm_num : (0 : ℝ) ≤ 7/47) (by norm_num) 2
  rw [show (1 + (7 : ℝ)/47) / (1 - 7/47) = (3.7 - 1) / 2 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  refine (F_le_recursion (by norm_num) (by norm_num) hs).trans ?_
  norm_num
  linarith only [h]

theorem F_le_106 (hs : 3.7 ≤ s) : buchstabF cBuchstab s ≤ 1.06 :=
  (F_le_10461 hs).trans (by norm_num)

end Article169.BL19
