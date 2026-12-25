import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! Mellin transform of the heat sum of any countable positive family.
The only convergence hypothesis is the real power sum at `s.re`. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open Real Set MeasureTheory
namespace GoldbachBelowTwo.Hydra051.HeatMellin60

variable {ι : Type*} {q : ι → ℝ}

/-- For each fixed positive time, compare the heat series with the power sum
using `log u ≤ u` at `u = π * t * q i / σ`. -/
theorem summable_heat (hq : ∀ i, 0 < q i) {σ : ℝ} (hσ : 0 < σ)
    (h : Summable fun i => q i ^ (-σ)) {t : ℝ} (ht : 0 < t) :
    Summable fun i => Real.exp (-π * t * q i) := by
  let a := π * t / σ
  have ha : 0 < a := div_pos (mul_pos Real.pi_pos ht) hσ
  refine (h.mul_left (a ^ (-σ))).of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.mul_rpow ha.le (hq i).le,
    Real.rpow_def_of_pos (mul_pos ha (hq i)), Real.exp_le_exp]
  calc
    -π * t * q i = a * q i * (-σ) := by
      dsimp [a]
      field_simp
    _ ≤ Real.log (a * q i) * (-σ) :=
      mul_le_mul_of_nonpos_right (Real.log_le_self (mul_pos ha (hq i)).le) (neg_nonpos.mpr hσ.le)

variable [Countable ι] {s : ℂ}

/-- The Mellin identity already holds for `0 < re s` if the given power
sum converges. The countable family may be empty or have repeated values. -/
theorem heat_mellin_of_pos (hq : ∀ i, 0 < q i) (hs : 0 < s.re)
    (h : Summable fun i => q i ^ (-s.re)) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) *
      ((∑' i, Real.exp (-π * t * q i) : ℝ) : ℂ)) =
      Complex.Gamma s / (π : ℂ) ^ s * ∑' i, (q i : ℂ) ^ (-s) := by
  let F : ℝ → ℂ := fun t => ((∑' i, Real.exp (-π * t * q i) : ℝ) : ℂ)
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum
      (fun i => (1 : ℂ) * Real.exp (-π * q i * t)) (F t) := by
    intro t ht
    refine (Complex.hasSum_ofReal.mpr (summable_heat hq hs h ht).hasSum).congr_fun fun i => ?_
    rw [one_mul, mul_right_comm]
  have hp : Summable fun i => ‖(1 : ℂ)‖ / q i ^ s.re := by
    refine h.congr fun i => ?_
    rw [norm_one, one_div, Real.rpow_neg (hq i).le]
  have H := hasSum_mellin_pi_mul (a := fun _ : ι => (1 : ℂ)) (q := q)
    (fun i => Or.inr (hq i)) hs hF hp
  change mellin F s = _
  rw [← H.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [mul_one, Complex.cpow_neg, Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Heat-to-Dirichlet integral at the requested half-plane. -/
theorem heat_mellin (hq : ∀ i, 0 < q i) (hs : 1 < s.re)
    (h : Summable fun i => q i ^ (-s.re)) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) *
      ((∑' i, Real.exp (-π * t * q i) : ℝ) : ℂ)) =
      Complex.Gamma s / (π : ℂ) ^ s * ∑' i, (q i : ℂ) ^ (-s) :=
  heat_mellin_of_pos hq (zero_lt_one.trans hs) h

#print axioms summable_heat
#print axioms heat_mellin_of_pos
#print axioms heat_mellin
end GoldbachBelowTwo.Hydra051.HeatMellin60
