import SignedReal
import RealUpper
import RealDecay
import A20Bessel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.Independent
open Projective59 FoldPairs FoldPairs.ReadLine
variable {q : ℕ} [NeZero q] {k : ℝ}
open RealProjection

/-- The radial profile on the lower line dominates the requested one
exponentially. No arithmetic estimate of the coefficients occurs here. -/
theorem radial_ratio (t y : ℝ) (hy : 0 < y) :
    ∃ B : ℝ, 0 < B ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop,
      ‖Wzero t y m‖ ≤ B * Real.exp (-a * (m : ℝ)) * ‖Wzero t (y / 8) m‖ := by
  obtain ⟨C,hC,hU⟩ := RealUpper.Wzero_upper t y hy
  obtain ⟨R,hL⟩ := A20.bessel_exp_lower t (C:=2) (by norm_num)
  have hs : 0 < Real.sqrt (y / 8) := by positivity
  refine ⟨C/(2*Real.sqrt (y/8)),by positivity,Real.pi*y/2,by positivity,?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (R / (2 * Real.pi * (y/8)))
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with m hm hm'
  let X := 2*Real.pi*(m:ℝ)*(y/8)
  have hx : R < X := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi * (y/8))).mp
      (hM.trans_le (Nat.cast_le.mpr hm))
    unfold X
    convert hh using 1
    ring
  have hl : Real.exp (-2*X) ≤ ‖besselK (Complex.I*t) X‖ :=
    (hL _ hx).trans (Complex.re_le_norm _)
  have hw : 2 * (Real.sqrt m * Real.sqrt (y/8)) * Real.exp (-2*X) ≤ ‖Wzero t (y/8) m‖ := by
    rw [Wzero, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  refine (hU m hm').trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw (by positivity)))
  rw [show -(Real.pi*y)*(m:ℝ) = -(Real.pi*y/2)*m + -2*X by unfold X; ring, Real.exp_add]
  field_simp
  <;> ring

theorem coefficients_summable (i : IndexB q) (t : ℝ) (y : ℝ) (hy : 0 < y) :
    Summable (fun d => RealProjection.coeff (Regular60.E i) d hy (spectral t)) :=
  summable_of_Wzero_decay_pos (t:=t) (ρ:=infinityW q t i)
    (A:=fun _ h d => RealProjection.coeff (Regular60.E i) d h (spectral t))
    (fun _ h => real_coeff_bounded i h (spectral t))
    (fun _ h => RealProjection.signed i h t) (radial_ratio t) y hy

theorem spatial_of_constant (h : ∀ i : IndexB q, OrdinaryConstant i) :
    SpatialRows (infinityW q) (frickeRows (infinityW q)) := by
  apply (fricke_spatial_iff _).2
  filter_upwards [RealConstant.ae_det] with t ht i
  exact infinity_expansion i t ht (h i) (coefficients_summable i t)

#print axioms radial_ratio
#print axioms coefficients_summable
#print axioms spatial_of_constant
end GoldbachBelowTwo.Hydra051.Independent
