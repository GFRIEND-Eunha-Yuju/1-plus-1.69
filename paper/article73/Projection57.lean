import Read236
import JournalTile207

/-! R57, §3: horizontal projection at arbitrary positive height. The coefficient
is the DI entry of the book; no change of cusp or vertical integration occurs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane
open Finset MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Scalar216 (theta)
open Z216.Fold.Print.T17 (mode lineAt radial)

namespace GoldbachBelowTwo.Hydra051.Projection57
variable {B : Book} {z i n : ℕ} {y : ℝ}

/-- A single convergent row suffices, at any chart, including on a zero line. -/
theorem project_row {σ : SL2R} (hr : Audit236.MSeries B i σ)
    (hy : 0 < y) (hn : 0 < n) (hi : B.ev i < 1/4) :
    (∫ x in (0 : ℝ)..1, B.form i (σ • hpt x y hy) * eAdd (-(n : ℝ) * x)) =
      B.rho i σ (n : ℤ) *
        ((Real.sqrt y : ℂ) * besselK (theta (B.ev i)) (2 * Real.pi * n * y)) := by
  simpa [mode, lineAt, radial, hpt, hn.ne', spec_imag _ hi,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hr.project (hpt 0 y hy) (n : ℤ)

/-- The right chart in the basis interface. Basis regularity is only needed
below to commute the finite sums with the integral. -/
theorem horizontal (B : Book) (_hb : B.BasisAt z)
    (hr : ∀ j, Audit236.MSeries B j (sigmaCusp z 1))
    (hy : 0 < y) (hn : 0 < n) (hi : B.ev i < 1/4) :
    (∫ x in (0 : ℝ)..1,
      B.form i (sigmaCusp z 1 • hpt x y hy) * eAdd (-(n : ℝ) * x)) =
      B.rho i (sigmaCusp z 1) (n : ℤ) *
        ((Real.sqrt y : ℂ) * besselK (theta (B.ev i)) (2 * Real.pi * n * y)) :=
  project_row (hr i) hy hn hi

lemma horizontal_continuous (hb : B.BasisAt z) (i n : ℕ) (hy : 0 < y) :
    Continuous (fun x : ℝ => B.form i (sigmaCusp z 1 • hpt x y hy) *
      eAdd (-(n : ℝ) * x)) := by
  have hc : Continuous (fun x : ℝ => hpt x y hy) := by unfold hpt; fun_prop
  have hm : Continuous (fun x : ℝ => sigmaCusp z 1 • hpt x y hy) := hc.const_smul _
  exact ((nice (hb.cusp i)).cont.comp hm).mul
    (show Continuous (fun x : ℝ => eAdd (-(n : ℝ) * x)) by unfold eAdd; fun_prop)

/-- A finite test at fixed height. The labels need not be distinct, and the
complex weights may include the cutoffs evaluated at that height. -/
theorem horizontal_sum {ι : Type*} (hb : B.BasisAt z)
    (hr : Audit236.MSeries B i (sigmaCusp z 1)) (hy : 0 < y) (hi : B.ev i < 1/4)
    (s : Finset ι) (p : ι → ℕ) (a : ι → ℂ) (hp : ∀ j ∈ s, 0 < p j) :
    (∫ x in (0 : ℝ)..1, B.form i (sigmaCusp z 1 • hpt x y hy) *
      (∑ j ∈ s, a j * eAdd (-(p j : ℝ) * x))) =
      ∑ j ∈ s, a j * (B.rho i (sigmaCusp z 1) (p j : ℤ) *
        ((Real.sqrt y : ℂ) * besselK (theta (B.ev i)) (2 * Real.pi * p j * y))) := by
  have hf (j : ι) (_ : j ∈ s) : IntervalIntegrable (fun x : ℝ => a j *
      (B.form i (sigmaCusp z 1 • hpt x y hy) * eAdd (-(p j : ℝ) * x))) volume 0 1 :=
    (continuous_const.mul (horizontal_continuous hb i (p j) hy)).intervalIntegrable _ _
  refine Eq.trans ?_ ((intervalIntegral.integral_finsetSum hf).trans ?_)
  · apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · refine sum_congr rfl fun j hj => ?_
    rw [intervalIntegral.integral_const_mul, project_row hr hy (hp j hj) hi]

/-- Finite combinations of exceptional rows retain their own Bessel orders. -/
theorem horizontal_rows (hb : B.BasisAt z) (s : Finset ℕ) (c : ℕ → ℂ)
    (hr : ∀ j ∈ s, Audit236.MSeries B j (sigmaCusp z 1))
    (hy : 0 < y) (hn : 0 < n) (he : ∀ j ∈ s, B.ev j < 1/4) :
    (∫ x in (0 : ℝ)..1, (∑ j ∈ s, c j * B.form j (sigmaCusp z 1 • hpt x y hy)) *
      eAdd (-(n : ℝ) * x)) =
      ∑ j ∈ s, c j * (B.rho j (sigmaCusp z 1) (n : ℤ) *
        ((Real.sqrt y : ℂ) * besselK (theta (B.ev j)) (2 * Real.pi * n * y))) := by
  have hf (j : ℕ) (_ : j ∈ s) : IntervalIntegrable (fun x : ℝ => c j *
      (B.form j (sigmaCusp z 1 • hpt x y hy) * eAdd (-(n : ℝ) * x))) volume 0 1 :=
    (continuous_const.mul (horizontal_continuous hb j n hy)).intervalIntegrable _ _
  refine Eq.trans ?_ ((intervalIntegral.integral_finsetSum hf).trans ?_)
  · apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  · refine sum_congr rfl fun j hj => ?_
    rw [intervalIntegral.integral_const_mul, project_row (hr j hj) hy hn (he j hj)]

#print axioms project_row
#print axioms horizontal
#print axioms horizontal_sum
#print axioms horizontal_rows
end GoldbachBelowTwo.Hydra051.Projection57
