import FloorR29
import Z29U23
import SeparationR29
import Z29U24
import Z29U22
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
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
namespace R29
open R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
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
namespace Lemma36

/-- Exponential substitution for the vertical integral with density `dy / y²`. -/
lemma vertical (g : ℝ → ℂ) (w A B : ℝ) (hw : 0 < w) (ha : 0 ≤ A) (hab : A ≤ B)
    (hg : ContinuousOn g (Set.Ici 1)) (hw1 : 1 ≤ w) :
    (∫ y in w * Real.exp (2 * Real.pi * A)..w * Real.exp (2 * Real.pi * B),
      g y / (y : ℂ) ^ 2) =
    ∫ u in A..B, ((2 * (Real.pi : ℂ)) * (Real.exp (-2 * Real.pi * u) : ℂ)) *
      (g (w * Real.exp (2 * Real.pi * u)) / (w : ℂ)) := by
  let f (u : ℝ) := w * Real.exp (2 * Real.pi * u)
  let d (u : ℝ) := w * (Real.exp (2 * Real.pi * u) * (2 * Real.pi))
  have hf : Continuous f := by unfold f; fun_prop
  have hd : Continuous d := by unfold d; fun_prop
  have hder : ∀ u ∈ Set.uIcc A B, HasDerivAt f (d u) u := by
    intro u _
    simpa only [mul_one] using
      (((hasDerivAt_id' u).const_mul (2 * Real.pi)).exp.const_mul w)
  have hge (u : ℝ) (hu : 0 ≤ u) : 1 ≤ f u :=
    one_le_mul_of_one_le_of_one_le hw1 (Real.one_le_exp (by positivity))
  -- Extend from [1, ∞) so the real substitution theorem applies to either component.
  let H (y : ℝ) := g (max 1 y) / ((max 1 y : ℝ) : ℂ) ^ 2
  have hH : Continuous H := by
    have hm : Continuous (fun y : ℝ ↦ max 1 y) := continuous_const.max continuous_id
    exact (hg.comp_continuous hm (fun y ↦ Set.mem_Ici.mpr (le_max_left 1 y))).div
      ((Complex.continuous_ofReal.comp hm).pow 2) (fun y ↦
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one
          (le_max_left (1 : ℝ) y)))))
  have hcomp : Continuous (fun u ↦ d u • H (f u)) := hd.smul (hH.comp hf)
  have proj (L : ℂ →L[ℝ] ℝ) :
      L (∫ y in f A..f B, H y) = L (∫ u in A..B, d u • H (f u)) := by
    rw [← L.intervalIntegral_comp_comm (hH.intervalIntegrable _ _),
        ← L.intervalIntegral_comp_comm (hcomp.intervalIntegrable _ _)]
    simpa only [Function.comp_apply, map_smul, smul_eq_mul, mul_comm] using
      (intervalIntegral.integral_comp_mul_deriv hder hd.continuousOn
        (L.continuous.comp hH)).symm
  calc
    _ = ∫ y in f A..f B, H y := by
      apply intervalIntegral.integral_congr
      intro y hy
      have hy1 : 1 ≤ y := (le_inf (hge A ha) (hge B (ha.trans hab))).trans hy.1
      simp only [H, max_eq_right hy1]
    _ = ∫ u in A..B, d u • H (f u) := Complex.ext (proj Complex.reCLM) (proj Complex.imCLM)
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      have hu1 := hge u (ha.trans hu.1)
      have hw0 : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
      have he0 : (Real.exp (2 * Real.pi * u) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      simp only [H, max_eq_right hu1, Complex.real_smul, d, f, neg_mul, Real.exp_neg,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_inv]
      field_simp

#print axioms vertical

end Lemma36
end R29
end GoldbachBelowTwo.Hydra051.Independent
