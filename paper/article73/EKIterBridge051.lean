import EKCutDeriv051
import EKPolynomial051

/-! Transfer the Euler bounds for the complex cutoff to any smooth real function
agreeing with it on the positive ray. No value of the cutoff at zero is used. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff
open Filter Topology
namespace GoldbachBelowTwo.Hydra051.EKLimit

private theorem iter_polyE_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (j : ℕ) :
    ContDiff ℝ ∞ ((polyE (F := ℝ))^[j] χ) := by
  induction j with
  | zero => exact hχ
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact polyE_smooth ih

/-- At every positive point the complex cutoff iterates are precisely the
complexifications of the real Euler iterates of the chosen representative. -/
theorem cutE_iterate_eq_polyE (k : ℕ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (heq : ∀ x : ℝ, 0 < x → χ x = EKTest.cut k x) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    cutE^[j] (fun y : ℝ ↦ (EKTest.cut k y : ℂ)) x =
      ((((polyE (F := ℝ))^[j] χ) x : ℝ) : ℂ) := by
  induction j generalizing x with
  | zero => simp only [Function.iterate_zero_apply, heq x hx]
  | succ j ih =>
    have hd := ((contDiff_infty_iff_deriv.mp (iter_polyE_smooth hχ j)).1 x).hasDerivAt.ofReal_comp
    have h := hd.congr_of_eventuallyEq
      (f₁ := cutE^[j] (fun y : ℝ ↦ (EKTest.cut k y : ℂ))) (by
        filter_upwards [Ioi_mem_nhds hx] with y hy using ih hy)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', cutE, h.deriv,
      polyE_real, Complex.ofReal_mul]

/-- One constant for every scale, every smooth representative, and all five orders. -/
theorem iter_uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (∀ x : ℝ, 0 < x → χ x = EKTest.cut k x) → ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, 0 < x →
      |((polyE (F := ℝ))^[j] χ) x| ≤ C := by
  obtain ⟨C, hC, hb⟩ := cutE_bound
  refine ⟨C, hC, fun k χ hχ heq j hj x hx ↦ ?_⟩
  have h := hb k j hj x hx
  rw [cutE_iterate_eq_polyE k hχ heq j hx, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

#check iter_uniform
#print axioms cutE_iterate_eq_polyE
#print axioms iter_uniform

end GoldbachBelowTwo.Hydra051.EKLimit
