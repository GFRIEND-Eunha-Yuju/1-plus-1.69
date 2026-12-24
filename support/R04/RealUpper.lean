import RealRadial
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge

namespace RealUpper

/-- On the whole order strip the constant depends only on the positive
lower bound for the half-argument. -/
theorem besselK_upper {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ), |z.re| ≤ 1 → ∀ (x : ℝ), a ≤ x →
      ‖besselK z (2 * x)‖ ≤ C * Real.exp (-x) := by
  let g : ℝ → ℝ := fun u => Fixed.weight a u * (Real.exp u * Real.exp u)
  have hg : Integrable g (volume.restrict (Ioi 0)) :=
    (RealRadial.major_integrable ha).integrable
  let B : ℝ := ∫ u in Ioi (0 : ℝ), g u
  have hB : 0 ≤ B := by
    apply integral_nonneg
    intro u
    exact mul_nonneg (Real.exp_pos _).le (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  refine ⟨B + 1, add_pos_of_nonneg_of_pos hB zero_lt_one, ?_⟩
  intro z hz x hx
  calc
    ‖besselK z (2 * x)‖ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-x) * g u := by
      change ‖∫ u in Ioi (0 : ℝ), Fixed.Kord (2 * x) z u‖ ≤ _
      refine norm_integral_le_of_norm_le (hg.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      refine (RealRadial.Kord_bound (2 * x) hz (le_of_lt hu)).trans ?_
      -- Save one factor exp(-x), keeping a fixed integrable weight.
      have hw : Fixed.weight (2 * x) u ≤ Real.exp (-x) * Fixed.weight a u := by
        rw [Fixed.weight, Fixed.weight, ← Real.exp_add, Real.exp_le_exp]
        have h₁ := mul_le_mul_of_nonneg_right hx (Real.cosh_pos u).le
        have h₂ := le_mul_of_one_le_right (ha.le.trans hx) (Real.one_le_cosh u)
        linarith only [h₁, h₂]
      dsimp only [g]
      rw [← mul_assoc (Real.exp (-x))]
      exact mul_le_mul_of_nonneg_right hw (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    _ = B * Real.exp (-x) := by rw [integral_const_mul, mul_comm]
    _ ≤ (B + 1) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

/-- At every positive real height the Whittaker factor decays exponentially
in the positive frequency, in the normalization of Review208.Wzero. -/
theorem Wzero_upper (t y : ℝ) (hy : 0 < y) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m →
      ‖Wzero t y m‖ ≤ C * Real.sqrt m * Real.exp (-(Real.pi * y) * m) := by
  have ha := mul_pos Real.pi_pos hy
  obtain ⟨C, hC, hK⟩ := besselK_upper ha
  refine ⟨2 * Real.sqrt y * C, by positivity, ?_⟩
  intro m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hz : |(Complex.I * (t : ℂ)).re| ≤ 1 := by simp
  have h := hK (Complex.I * (t : ℂ)) hz (Real.pi * y * m)
    (le_mul_of_one_le_right ha.le hm')
  rw [Wzero, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    show 2 * Real.pi * (m : ℝ) * y = 2 * (Real.pi * y * m) by ring, neg_mul]
  exact (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ 2 * (Real.sqrt m * Real.sqrt y))).trans_eq (by ring)

#print axioms besselK_upper
#print axioms Wzero_upper
end RealUpper
end GoldbachBelowTwo.Hydra051.Independent
