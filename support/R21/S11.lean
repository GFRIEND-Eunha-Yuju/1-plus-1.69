import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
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
namespace R21
open R20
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

namespace Cell11

/-- Continuity of the angular slice when the positive-quadrant support in the
second variable lies in a fixed compact interval bounded away from zero. -/
theorem continuous_slice {b : ℝ → ℝ → ℂ}
    (hb : Continuous (fun z : ℝ × ℝ ↦ b z.1 z.2))
    {a b' : ℝ} (ha : 0 < a)
    (hsupp : ∀ u w : ℝ, 0 < u → 0 < w → b u w ≠ 0 → a ≤ w ∧ w ≤ b')
    {x : ℝ} (hx : 0 < x) :
    Continuous (fun s : ℝ ↦ R19.Heights19.slice b (x / Real.sqrt (1 + s^2)) s) := by
  let r := fun s : ℝ ↦ x / Real.sqrt (1 + s^2)
  let f := fun s w : ℝ ↦
    b (R19.Jacobian19.lower (r s) w) w *
      R19.Heights19.phase (R19.Jacobian19.lower (r s) w) w s / (w : ℂ)
  -- Extend the integrand off the interval without introducing a pole at zero.
  let F := fun s w : ℝ ↦ f s (max a w)
  have hF : Continuous F.uncurry := by
    have hr : Continuous (fun z : ℝ × ℝ ↦ r z.1) := by
      unfold r
      exact continuous_const.div (continuous_const.add (continuous_fst.pow 2)).sqrt
        (fun z ↦ by positivity)
    have hw : Continuous (fun z : ℝ × ℝ ↦ max a z.2) := continuous_const.max continuous_snd
    have hp (z : ℝ × ℝ) : 0 < max a z.2 := ha.trans_le (le_max_left _ _)
    have hu : Continuous (fun z : ℝ × ℝ ↦ R19.Jacobian19.lower (r z.1) (max a z.2)) := by
      unfold R19.Jacobian19.lower
      exact (hr.pow 2).div (continuous_const.mul hw)
        (fun z ↦ mul_ne_zero (by norm_num) (hp z).ne')
    have hphase : Continuous (fun z : ℝ × ℝ ↦
        R19.Heights19.phase (R19.Jacobian19.lower (r z.1) (max a z.2)) (max a z.2) z.1) := by
      unfold R19.Heights19.phase
      exact ((Complex.continuous_ofReal.comp ((hw.sub hu).mul continuous_fst)).mul
        continuous_const).cexp
    exact ((hb.comp (hu.prodMk hw)).mul hphase).div (Complex.continuous_ofReal.comp hw)
      (fun z ↦ Complex.ofReal_ne_zero.mpr (hp z).ne')
  have heq (s : ℝ) :
      R19.Heights19.slice b (r s) s = ∫ w in Icc a b', F s w := by
    change (∫ w in Ioi (0 : ℝ), f s w) = _
    have hsub : Icc a b' ⊆ Ioi (0 : ℝ) := fun _ hw ↦ ha.trans_le hw.1
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub ?_).trans ?_
    · intro w hw
      have hw₀ : 0 < w := hw.1
      have hu : 0 < R19.Jacobian19.lower (r s) w := by
        unfold R19.Jacobian19.lower r
        positivity
      have hzero : b (R19.Jacobian19.lower (r s) w) w = 0 := by
        by_contra hn
        exact hw.2 (hsupp _ _ hu hw₀ hn)
      simp only [f, hzero, zero_mul, zero_div]
    · apply setIntegral_congr_fun measurableSet_Icc
      intro w hw
      simp only [F, max_eq_right hw.1]
  exact (continuous_parametric_integral_of_continuous (μ := volume) hF
    (isCompact_Icc (a := a) (b := b'))).congr (fun s ↦ (heq s).symm)

#print axioms continuous_slice

end Cell11
end R21
end GoldbachBelowTwo.Hydra051.Independent
