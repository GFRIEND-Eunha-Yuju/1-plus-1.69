import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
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
namespace R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

namespace R21

private lemma norm_cosh_mul_le {ν : ℂ} (hν : |ν.re| ≤ 1) (x : ℝ) :
    ‖Complex.cosh (ν * x)‖ ≤ Real.cosh x := by
  have hc (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
    rw [Complex.cosh, norm_div, Complex.norm_two, Real.cosh_eq]
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [Complex.norm_exp, Complex.neg_re] using
      norm_add_le (Complex.exp z) (Complex.exp (-z))
  apply (hc (ν * x)).trans
  rw [Real.cosh_le_cosh, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hν (abs_nonneg x)

/-- Uniform half-line bound on the closed strip, for every positive argument. -/
theorem norm_besselK_le {ν : ℂ} {y : ℝ} (hν : |ν.re| ≤ 1) (hy : 0 < y) :
    ‖GoldbachBelowTwo.V7Port.Spectral.besselK ν y‖ ≤ (2 / y) * Real.exp (-y / 2) := by
  -- The primitive implements the substitution u = sinh x, including the Jacobian.
  let G : ℝ → ℝ := fun x =>
    (-(2 / y) * Real.exp (-y / 2)) * Real.exp ((-y / 2) * Real.sinh x)
  let g : ℝ → ℝ := fun x =>
    Real.exp (-y / 2) * Real.exp ((-y / 2) * Real.sinh x) * Real.cosh x
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt G (g x) x := by
    intro x _
    dsimp only [G, g]
    convert (((Real.hasDerivAt_sinh x).const_mul (-y / 2)).exp.const_mul
      (-(2 / y) * Real.exp (-y / 2))) using 1
    field_simp
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x := by
    intro x _
    dsimp only [g]
    positivity
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hs : Tendsto Real.sinh atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact Real.self_le_sinh_iff.mpr hx
    have he : Tendsto (fun x => Real.exp ((-y / 2) * Real.sinh x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (by linarith : -y / 2 < 0))
    simpa only [G, mul_zero] using he.const_mul (-(2 / y) * Real.exp (-y / 2))
  have hi : IntegrableOn g (Ioi 0) := integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim
  unfold GoldbachBelowTwo.V7Port.Spectral.besselK
  calc
    _ ≤ ∫ x in Ioi (0 : ℝ), g x := by
      refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun x => ?_)
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul ?_ (norm_cosh_mul_le hν x) (norm_nonneg _) (by positivity)
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (Real.one_le_cosh x) hy.le,
        mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh x).le hy.le]
    _ = (2 / y) * Real.exp (-y / 2) := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
      simp [G]

#print axioms norm_besselK_le

end R21
end R20
end GoldbachBelowTwo.Hydra051.Independent
