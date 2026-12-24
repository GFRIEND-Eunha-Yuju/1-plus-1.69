import T24RealBridge
import Printed235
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

namespace T24Projection
open BesselPort214.Ord.T17Paper
open Audit235
variable {X Y : ℝ} {g : ℝ → ℝ} {b : Bool}

/-- Restriction of the complex test condition to real inputs on (0,∞).
No condition on the extension across 0 is used. -/
theorem lift_deriv (hg : RealTest X Y g) (n : ℕ) :
    EqOn (iteratedDerivWithin n (Complex.ofRealCLM ∘ g) (Ioi 0))
      (Complex.ofRealCLM ∘ iteratedDerivWithin n g (Ioi 0)) (Ioi 0) := by
  induction n with
  | zero => simp [Set.EqOn]
  | succ n ih =>
    intro x hx
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_succ,derivWithin_congr ih (ih hx)]
    have hd := hg.smooth.differentiableOn_iteratedDerivWithin
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) isOpen_Ioi.uniqueDiffOn x hx
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x
      hd.hasDerivWithinAt).derivWithin (isOpen_Ioi.uniqueDiffOn x hx)

theorem lift_test (hg : RealTest X Y g) :
    Test X Y (Complex.ofRealCLM ∘ g) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hg.smooth,?_,?_⟩
  · apply Set.Subset.trans _ hg.support
    apply closure_mono
    exact fun x hx => ⟨fun he => hx.1 (by simp [Function.comp_apply, show g x = 0 from he]),hx.2⟩
  · intro n hn x hx
    rw [lift_deriv hg n (mem_Ioi.mpr hx)]
    change ‖(↑(iteratedDerivWithin n g (Ioi 0) x) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact hg.derivs n hn x hx

/-- The real signed integral is precisely the printed weight-zero transform. -/
theorem printed_scalar (b : Bool) (g : ℝ → ℝ) (t : ℝ) :
    BesselPort214.Ord.T17Paper.formula 0 b (Complex.ofRealCLM ∘ g) t = (scalar b g t : ℂ) := by
  unfold scalar
  rw [← integral_complex_ofReal]
  cases b
  · simp only [BesselPort214.Ord.T17Paper.formula, Bool.false_eq_true, ite_false, pow_zero,
      mul_one, one_mul, Function.comp_apply, Complex.ofRealCLM_apply]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [J_density (mem_Ioi.mp hx), Complex.real_smul, Complex.ofReal_mul]
  · simp only [BesselPort214.Ord.T17Paper.formula, ite_true, pow_zero, inv_one, mul_one,
      Function.comp_apply, Complex.ofRealCLM_apply]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [K_density, Complex.real_smul, Complex.ofReal_mul]

theorem signed_le (b : Bool) (g : ℝ → ℝ) (t : ℝ) :
    scalar b g t ≤ ‖BesselPort214.Ord.T17Paper.formula 0 b (Complex.ofRealCLM ∘ g) t‖ := by
  rw [printed_scalar, Complex.norm_real, Real.norm_eq_abs]
  exact le_abs_self _

theorem ordinary_printed (p : Printed2 b) : ∃ C L, 0 ≤ L ∧ Ordinary b C L := by
  obtain ⟨C,L,u⟩ := p
  refine ⟨C,max L 0, le_max_right _ _, ?_⟩
  intro X hx n hn g hg t ht
  have hy : 0 < X/2^n := by positivity
  have hc : C*(X/2^n) < X :=
    (mul_lt_mul_of_pos_right hn hy).trans_eq (by field_simp)
  exact (signed_le b g t).trans ((u X _ hx hy hc _ (lift_test hg) t ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))

theorem far_printed (p : Printed3 b) : ∃ S G H, 0 < S ∧ Far b S G H := by
  obtain ⟨C,G,H,u⟩ := p
  obtain ⟨S,hs,hu⟩ := Audit235.pick_ratio C
  refine ⟨S,G,H,zero_lt_one.trans_le hs,?_⟩
  intro X hx g hg t ht hgt
  exact (signed_le b g t).trans (u X _ hx (hu X hx).1 (hu X hx).2 _ (lift_test hg) t ht hgt)

/-- Acta Arith. 181 (2017), pp. 151–152, Lemma 2.4, real rows 2 and 3.
Each of the four printed estimates chooses its own implicit constants. -/
theorem expected_of_printed (j₂ : Printed2 false) (k₂ : Printed2 true)
    (j₃ : Printed3 false) (k₃ : Printed3 true) : LockTrace60.expectedT := by
  refine expected_of_signed ?_ ?_
  · rintro (_|_)
    · exact ordinary_printed j₂
    · exact ordinary_printed k₂
  · rintro (_|_)
    · exact far_printed j₃
    · exact far_printed k₃

#print axioms lift_deriv
#print axioms lift_test
#print axioms printed_scalar
#print axioms signed_le
#print axioms ordinary_printed
#print axioms far_printed
#print axioms expected_of_printed
#check expected_of_printed
end T24Projection
end GoldbachBelowTwo.Hydra051.Independent
