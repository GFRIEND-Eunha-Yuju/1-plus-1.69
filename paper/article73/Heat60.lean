import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
/-! Estimates uniform over the whole shift circle for the heat kernels used in
    the residue-class theta expansion. In particular the shift can depend on
    the summation index and on time, without a regularity condition. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open HurwitzZeta Real Asymptotics Filter
open scoped Topology
namespace GoldbachBelowTwo.Hydra051.Heat60

/-- The nonconstant part is majorized by its value at zero shift. -/
theorem abs_cosKernel_sub_one_le (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    |cosKernel a t - 1| ≤ cosKernel 0 t - 1 := by
  induction a using QuotientAddGroup.induction_on with | H a =>
  have h0 : HasSum (fun n : ℕ => 2 * Real.exp (-π * ((n : ℝ) + 1) ^ 2 * t))
      (cosKernel 0 t - 1) := by
    simpa using hasSum_nat_cosKernel₀ 0 ht
  rw [← Real.norm_eq_abs, ← (hasSum_nat_cosKernel₀ a ht).tsum_eq]
  apply tsum_of_norm_bounded h0
  intro n
  rw [norm_mul, norm_mul, norm_two, mul_assoc, mul_le_mul_iff_of_pos_left two_pos,
    norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- One exponential rate, one constant and one threshold for all shifts. -/
theorem cosKernel_exp_uniform :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ a : UnitAddCircle,
      |cosKernel a t - 1| ≤ C * Real.exp (-p * t) := by
  obtain ⟨p,hp,h⟩ := isBigO_atTop_cosKernel_sub 0
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨p,max C 1,hp,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), hC] with t ht hb a
  rw [Real.norm_eq_abs, norm_of_nonneg (Real.exp_pos _).le] at hb
  exact (abs_cosKernel_sub_one_le a ht).trans ((le_abs_self _).trans
    (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)))

/-- Arbitrary real powers at infinity, with no dependence on the shift. -/
theorem cosKernel_rpow_uniform (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ a : UnitAddCircle,
      |cosKernel a t - 1| ≤ C * t ^ r := by
  obtain ⟨p,C,hp,hC,h⟩ := cosKernel_exp_uniform
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_gt_atTop (0:ℝ),
    (isLittleO_exp_neg_mul_rpow_atTop hp r).def zero_lt_one] with t he ht hb a
  rw [one_mul, norm_of_nonneg (Real.exp_pos _).le,
    norm_of_nonneg (Real.rpow_pos_of_pos ht r).le] at hb
  exact (he a).trans (mul_le_mul_of_nonneg_left hb hC.le)

/-- Form suitable for an arbitrary moving shift inside another sum. -/
theorem cosKernel_sub_isBigO (a : ℝ → UnitAddCircle) (r : ℝ) :
    (fun t => cosKernel (a t) t - 1) =O[atTop] (fun t : ℝ => t ^ r) := by
  obtain ⟨C,hC,h⟩ := cosKernel_rpow_uniform r
  apply IsBigO.of_bound C
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with t he ht
  rw [Real.norm_eq_abs, norm_of_nonneg (Real.rpow_pos_of_pos ht r).le]
  exact he (a t)

/-- Small-time error after cancelling the leading heat coefficient. -/
theorem evenKernel_scaled_error (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    |t ^ (1/2 : ℝ) * evenKernel a t - 1| ≤ cosKernel 0 (1/t) - 1 := by
  rw [evenKernel_functional_equation, ← mul_assoc,
    mul_one_div_cancel (Real.rpow_pos_of_pos ht _).ne', one_mul]
  exact abs_cosKernel_sub_one_le a (one_div_pos.mpr ht)

#print axioms abs_cosKernel_sub_one_le
#print axioms cosKernel_exp_uniform
#print axioms cosKernel_rpow_uniform
#print axioms cosKernel_sub_isBigO
#print axioms evenKernel_scaled_error
end GoldbachBelowTwo.Hydra051.Heat60
