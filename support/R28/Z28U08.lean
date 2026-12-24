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
namespace R28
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
namespace Lemma08

/-- Differentiate the first energy variation using the complex integral rule. -/
theorem energy_second (F V A : ℝ → ℝ → ℂ)
    (hF : Continuous (Function.uncurry F)) (hV : Continuous (Function.uncurry V))
    (hA : Continuous (Function.uncurry A))
    (dF : ∀ u x, HasDerivAt (fun y ↦ F y x) (V u x) u)
    (dV : ∀ u x, HasDerivAt (fun y ↦ V y x) (A u x) u)
    (hInt : ∀ (G W : ℝ → ℝ → ℂ), Continuous (Function.uncurry G) →
      Continuous (Function.uncurry W) →
      (∀ u x, HasDerivAt (fun y ↦ G y x) (W u x) u) →
      ∀ u, HasDerivAt (fun y ↦ ∫ x, G y x ∂R26.CollarR26.dx)
        (∫ x, W u x ∂R26.CollarR26.dx) u)
    (u : ℝ) :
    HasDerivAt (fun y ↦ ∫ x, 2 * (V y x * conj (F y x)).re ∂R26.CollarR26.dx)
      (∫ x, (2 * ‖V u x‖ ^ 2 + 2 * (A u x * conj (F u x)).re) ∂R26.CollarR26.dx) u := by
  let g (t x : ℝ) := 2 * (V t x * conj (F t x)).re
  let w (t x : ℝ) := 2 * ‖V t x‖ ^ 2 + 2 * (A t x * conj (F t x)).re
  have hg : Continuous (Function.uncurry g) :=
    continuous_const.mul (Complex.continuous_re.comp (hV.mul hF.star))
  have hw : Continuous (Function.uncurry w) :=
    (continuous_const.mul (hV.norm.pow 2)).add
      (continuous_const.mul (Complex.continuous_re.comp (hA.mul hF.star)))
  have dg (t x : ℝ) : HasDerivAt (fun y ↦ g y x) (w t x) t := by
    have dc : HasDerivAt (fun y ↦ conj (F y x)) (conj (V t x)) t := (dF t x).star
    have dp : HasDerivAt (fun y ↦ V y x * conj (F y x))
        (A t x * conj (F t x) + V t x * conj (V t x)) t := (dV t x).mul dc
    have dr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t dp
    rw [Complex.reCLM_apply, Complex.add_re, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re, add_comm] at dr
    unfold w
    rw [← mul_add]
    exact dr.const_mul 2
  -- Real-valued integrands commute with the isometric inclusion into ℂ.
  have di := hInt (fun t x ↦ (g t x : ℂ)) (fun t x ↦ (w t x : ℂ))
    (Complex.continuous_ofReal.comp hg) (Complex.continuous_ofReal.comp hw)
    (fun t x ↦ (dg t x).ofReal_comp) u
  simp only [integral_complex_ofReal] at di
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u di

#print axioms energy_second

end Lemma08
end R28
end GoldbachBelowTwo.Hydra051.Independent
