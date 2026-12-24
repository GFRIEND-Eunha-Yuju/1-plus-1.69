import Printed13
import I14
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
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

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace K05

/-- The even real weight defining the K integral is integrable on the full line. -/
theorem decays {y : ℝ} (hy : 0 < y) :
    Integrable (fun u : ℝ ↦ Real.exp (-y * Real.cosh u)) := by
  have hp := EKLimit.inner_integrable hy
  have hm : IntegrableOn (fun u : ℝ ↦ Real.exp (-y * Real.cosh u)) (Ioi (-(0 : ℝ))) := by
    simpa only [neg_zero] using hp
  have hn : IntegrableOn (fun u : ℝ ↦ Real.exp (-y * Real.cosh u)) (Iio (0 : ℝ)) := by
    simpa only [Real.cosh_neg] using hm.comp_neg_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Iic_iff_integrableOn_Iio]
  exact ⟨hn, hp⟩

/-- At real frequency the unshifted exponential kernel has the real K weight as its
norm. Reflection across zero recovers twice the defining half-line integral. -/
theorem unshifted_full_line (x t : ℝ) (hx : 0 < x) :
    Integrable (fun u : ℝ ↦ Complex.exp
      (2 * Complex.I * (t : ℂ) * (u : ℂ) - (x : ℂ) * Complex.cosh (u : ℂ))) ∧
    (∫ u : ℝ, Complex.exp
      (2 * Complex.I * (t : ℂ) * (u : ℂ) - (x : ℂ) * Complex.cosh (u : ℂ))) =
      2 * besselK (2 * Complex.I * t) x := by
  let f (u : ℝ) := Complex.exp (2 * Complex.I * (t : ℂ) * u - (x : ℂ) * Complex.cosh u)
  have hf : Integrable f := by
    refine (decays hx).mono' (Continuous.aestronglyMeasurable (by unfold f; fun_prop)) ?_
    filter_upwards with u
    simp [f, Complex.norm_exp, Complex.mul_re, Complex.mul_im, neg_mul]
  refine ⟨hf, ?_⟩
  have href : (∫ u in Iic (0 : ℝ), f u) = ∫ u in Ioi (0 : ℝ), f (-u) := by
    simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
  have hp : IntegrableOn f (Ioi 0) := hf.integrableOn
  have hn : IntegrableOn (fun u ↦ f (-u)) (Ioi 0) := hf.comp_neg.integrableOn
  have factor (u : ℝ) : f u =
      Complex.exp (2 * Complex.I * (t : ℂ) * u) * (Real.exp (-x * Real.cosh u) : ℂ) := by
    simp only [f, sub_eq_add_neg, Complex.exp_add, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_cosh, neg_mul]
  calc
    _ = (∫ u in Ioi (0 : ℝ), f u) + ∫ u in Iic (0 : ℝ), f u := by
      simpa only [compl_Ioi] using
        (integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hf).symm
    _ = ∫ u in Ioi (0 : ℝ), f u + f (-u) := by rw [href, integral_add hp hn]
    _ = _ := by
      rw [besselK, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      simp only [factor, Real.cosh_neg, Complex.ofReal_neg, mul_neg, Complex.cosh]
      ring

#print axioms decays
#print axioms unshifted_full_line

end K05
end R14
end GoldbachBelowTwo.Hydra051.Independent
