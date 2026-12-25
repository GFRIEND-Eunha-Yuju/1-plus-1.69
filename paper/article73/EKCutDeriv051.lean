import EKLimit051

/-! Logarithmic derivatives of the actual EK cutoff.  The fixed bump is compactly
supported in log coordinates; the rescaled cutoff is used only for positive x. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open Filter Topology
namespace GoldbachBelowTwo.Hydra051.EKLimit

/-- Euler differentiation of a complex-valued function of a real variable. -/
def cutE (f : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * deriv f x

/-- The real chain rule, followed by complexification. -/
private theorem cutE_profile (k j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ ((iteratedDeriv j EKTest.χ (Real.log y / ((k : ℝ) + 1)) /
      ((k : ℝ) + 1) ^ j : ℝ) : ℂ))
      ((iteratedDeriv (j+1) EKTest.χ (Real.log x / ((k : ℝ) + 1)) /
        ((k : ℝ) + 1) ^ (j+1) / x : ℝ) : ℂ) x := by
  have shift (a v : ℝ) : v / a ^ (j+1) / x = v * (x⁻¹ / a) / a ^ j := by
    simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]
    ring
  have hlog := (Real.hasDerivAt_log hx.ne').div_const ((k : ℝ) + 1)
  have hχ := EKTest.χ_smooth.differentiable_iteratedDeriv j
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
    (Real.log x / ((k : ℝ) + 1))
  rw [iteratedDeriv_succ, shift]
  exact ((hχ.hasDerivAt.comp x hlog).div_const (((k : ℝ) + 1) ^ j)).ofReal_comp

/-- Exact formula at every order, including the unscaled cutoff `k = 0`. -/
theorem cutE_iterate_cut (k j : ℕ) {x : ℝ} (hx : 0 < x) :
    cutE^[j] (fun y : ℝ ↦ (EKTest.cut k y : ℂ)) x =
      ((iteratedDeriv j EKTest.χ (Real.log x / ((k : ℝ) + 1)) /
        ((k : ℝ) + 1) ^ j : ℝ) : ℂ) := by
  induction j generalizing x with
  | zero => simp only [Function.iterate_zero_apply, EKTest.cut, iteratedDeriv_zero, pow_zero, div_one]
  | succ j ih =>
    have hd := (cutE_profile k j hx).congr_of_eventuallyEq
      (f₁ := cutE^[j] (fun y : ℝ ↦ (EKTest.cut k y : ℂ))) (by
        filter_upwards [Ioi_mem_nhds hx] with y hy using ih hy)
    rw [Function.iterate_succ_apply', cutE, hd.deriv, ← Complex.ofReal_mul, mul_div_cancel₀ _ hx.ne']

/-- The iterates really are differentiable on the ray; no assertion at zero. -/
theorem cutE_hasDerivAt (k j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cutE^[j] (fun y : ℝ ↦ (EKTest.cut k y : ℂ)))
      (cutE^[j+1] (fun y : ℝ ↦ (EKTest.cut k y : ℂ)) x / (x : ℂ)) x := by
  rw [cutE_iterate_cut k (j+1) hx, ← Complex.ofReal_div]
  apply (cutE_profile k j hx).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy using cutE_iterate_cut k j hy

/-- One constant from the fixed bump for all orders through `m`, retaining the scale gain. -/
theorem cutE_scaled_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k j : ℕ, j ≤ m → ∀ x : ℝ, 0 < x →
      ‖cutE^[j] (fun y : ℝ ↦ (EKTest.cut k y : ℂ)) x‖ ≤ C / ((k : ℝ) + 1) ^ j := by
  obtain ⟨C, hC, h⟩ := EKTest.χ_compact.exists_bound_iteratedFDeriv EKTest.χ_smooth m
  refine ⟨C, hC, fun k j hj x hx ↦ ?_⟩
  have hb := h j hj (Real.log x / ((k : ℝ) + 1))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hb
  rw [cutE_iterate_cut k j hx, Complex.norm_real, norm_div,
    Real.norm_of_nonneg (show 0 ≤ ((k : ℝ) + 1) ^ j by positivity)]
  exact div_le_div_of_nonneg_right hb (by positivity)

/-- A single bound for the five iterates needed at the EK cutoff. -/
theorem cutE_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k j : ℕ, j ≤ 4 → ∀ x : ℝ, 0 < x →
      ‖cutE^[j] (fun y : ℝ ↦ (EKTest.cut k y : ℂ)) x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := cutE_scaled_bound 4
  refine ⟨C, hC, fun k j hj x hx ↦ (h k j hj x hx).trans ?_⟩
  exact div_le_self hC (one_le_pow₀ (by simp))

end GoldbachBelowTwo.Hydra051.EKLimit
