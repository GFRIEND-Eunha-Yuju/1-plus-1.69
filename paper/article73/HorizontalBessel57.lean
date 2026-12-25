import GoldbachBelowTwo.External.V7Port.Spectral.Statements
import Mathlib.Analysis.Fourier.AddCircle

/-! R57. Finite horizontal Bessel inequality for the project's additive character.
Parseval on `(0,1]` needs no agreement of the two endpoint values. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open MeasureTheory GoldbachBelowTwo.V7Port.Spectral

namespace GoldbachBelowTwo.Hydra051.HorizontalBessel57

private theorem coeff_nat (f : ℝ → ℂ) (n : ℕ) :
    fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one) f (n : ℤ) =
      ∫ x in (0 : ℝ)..1, f x * eAdd (-(n : ℝ) * x) := by
  rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [fourier_coe_apply, smul_eq_mul, mul_comm (f x)]
  simp [eAdd, mul_assoc]

/-- Any finite set of natural frequencies, including zero, costs at most the
square integral on the horizontal unit interval. -/
theorem horizontal_bessel {f : ℝ → ℂ} (hf : Continuous f) (s : Finset ℕ) :
    (∑ n ∈ s, ‖∫ x in (0 : ℝ)..1, f x * eAdd (-(n : ℝ) * x)‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
  have hL2 : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      (hf.norm.pow 2).integrableOn_Ioc
  have hsum := hasSum_sq_fourierCoeffOn zero_lt_one hL2
  have hs := sum_le_hasSum (s.image fun n : ℕ ↦ (n : ℤ)) (fun _ _ ↦ sq_nonneg _) hsum
  have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ)) := Nat.cast_injective
  rw [Finset.sum_image hinj.injOn] at hs
  simpa only [coeff_nat, sub_zero, inv_one, one_smul] using hs

#print axioms horizontal_bessel

end GoldbachBelowTwo.Hydra051.HorizontalBessel57
