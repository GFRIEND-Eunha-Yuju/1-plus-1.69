import Projection57
import KLower57
import SliceSum57

/-! The moving-height projection for one positive frequency, in the order
used by `SliceSum57.slice_sum` and `Vertical57.vertical_one`. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane
open MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Scalar216 (theta)

namespace GoldbachBelowTwo.Hydra051.ProjectK57
variable {B : Book} {q n : ℕ} {X y : ℝ}

/-- The real integral on the right of `KLower57.H_complex_eq`. -/
def H (θ X : ℝ) : ℝ := ∫ v in (1 : ℝ)..2, (besselK θ (v / X)).re / v

/-- The explicit `if` is the right-cusp slice of the finite combination.
No assumption on the extension to nonpositive heights is used. -/
theorem hor_rows (hb : B.BasisAt q) (s : Finset ℕ) (b : ℕ → ℂ)
    (hr : ∀ i ∈ s, Audit236.MSeries B i (sigmaCusp q 1))
    (he : ∀ i ∈ s, B.ev i < 1/4) (hn : 0 < n) (hy : 0 < y) :
    SliceSum57.hor (fun y x => if hy : 0 < y then
      ∑ i ∈ s, b i * B.form i (sigmaCusp q 1 • hpt x y hy) else 0) n y =
      ∑ i ∈ s, b i * (B.rho i (sigmaCusp q 1) (n : ℤ) *
        ((Real.sqrt y : ℂ) * besselK (theta (B.ev i)) (2 * Real.pi * n * y))) := by
  simpa only [SliceSum57.hor, dite_eq_left hy] using
    Projection57.horizontal_rows hb s b hr hy hn he

/-- At `t n = 2π n X`, every row has a radial factor independent of `n`.
No lower strip cutoff is required for this identity. -/
theorem project_k (hb : B.BasisAt q) (s : Finset ℕ) (b : ℕ → ℂ)
    (hr : ∀ i ∈ s, Audit236.MSeries B i (sigmaCusp q 1))
    (he : ∀ i ∈ s, B.ev i < 1/4) (hn : 0 < n) (hX : 1 ≤ X) :
    (∫ v in (1 : ℝ)..2,
      (SliceSum57.hor (fun y x => if hy : 0 < y then
        ∑ i ∈ s, b i * B.form i (sigmaCusp q 1 • hpt x y hy) else 0)
        n (v / (2 * Real.pi * n * X)) /
        (Real.sqrt (v / (2 * Real.pi * n * X)) : ℂ)) / (v : ℂ)) =
      ∑ i ∈ s, b i * (H (theta (B.ev i)) X : ℂ) * B.rho i (sigmaCusp q 1) (n : ℤ) := by
  let t : ℝ := 2 * Real.pi * n * X
  have hx : 0 < X := zero_lt_one.trans_le hX
  have ht : 0 < t := by unfold t; positivity
  let c (i : ℕ) := b i * B.rho i (sigmaCusp q 1) (n : ℤ)
  have hint (i : ℕ) (_ : i ∈ s) : IntervalIntegrable (fun v : ℝ =>
      c i * (besselK (theta (B.ev i)) (v / X) / (v : ℂ))) volume 1 2 :=
    (KLower57.H_complex_integrable hX (show 0 ≤ theta (B.ev i) from
      Real.sqrt_nonneg _)).const_mul (c i)
  refine Eq.trans ?_ ((intervalIntegral.integral_finsetSum hint).trans ?_)
  · apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le one_le_two] at hv
    have hy : 0 < v / t := div_pos (zero_lt_one.trans_le hv.1) ht
    have hs : (Real.sqrt (v / t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
    have harg : 2 * Real.pi * n * (v / t) = v / X := by
      have ha : 0 < 2 * Real.pi * (n : ℝ) := by positivity
      unfold t
      rw [mul_comm (2 * Real.pi * (n : ℝ)) X, ← div_div, mul_div_cancel₀ _ ha.ne']
    dsimp only
    rw [hor_rows hb s b hr he hn hy, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [harg]
    have cancel (a r k d w : ℂ) (hd : d ≠ 0) :
        a * (r * (d * k)) / d / w = a * r * (k / w) := by
      rw [← mul_assoc, mul_comm d k, ← mul_assoc, mul_div_cancel_right₀ _ hd, mul_div_assoc]
    exact cancel _ _ _ _ _ hs
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, KLower57.H_complex_eq]
    unfold H c
    exact mul_right_comm _ _ _

#check project_k
#print axioms project_k
end GoldbachBelowTwo.Hydra051.ProjectK57
