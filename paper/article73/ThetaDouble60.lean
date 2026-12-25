import ThetaBase60

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open HurwitzZeta Real
namespace GoldbachBelowTwo.Hydra051.ThetaSmall60

/-- Sum the second coordinate of a Gaussian with a separate real shift in each row.
The supplied product sum suffices; no sign condition on the first coefficient is needed. -/
theorem double {A B t : ℝ} (ht : 0 < t) (hB : 0 < B) (a : ℝ) (b : ℤ → ℝ)
    {S : ℝ} (h : HasSum (fun v : ℤ × ℤ ↦ Real.exp (-π * (1 / t) *
      (((v.1 : ℝ) + a) ^ 2 * A + ((v.2 : ℝ) + b v.1) ^ 2 * B))) S) :
    S = theta A B a (fun n ↦ (b n : UnitAddCircle)) t := by
  unfold theta
  symm
  apply HasSum.tsum_eq
  apply h.prod_fiberwise
  intro n
  refine ((hasSum_int_evenKernel (b n) (div_pos hB ht)).mul_left
    (Real.exp (-π * ((n : ℝ) + a) ^ 2 * A / t))).congr_fun ?_
  intro m
  rw [← Real.exp_add]
  congr 1
  ring

end GoldbachBelowTwo.Hydra051.ThetaSmall60
