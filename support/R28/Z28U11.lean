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
namespace Lemma11

/-- Split the collar integral into two squared norms and a real cross term. -/
theorem combine (V A F : ℝ → ℂ) (α β : ℝ)
    (hV : Continuous V) (hA : Continuous A) (hF : Continuous F) :
    (∫ x, 2 * ‖V x‖ ^ 2 + 2 * ((-(α : ℂ) * A x - (β : ℂ) * F x) * conj (F x)).re
      ∂R26.CollarR26.dx) =
      2 * (∫ x, ‖V x‖ ^ 2 ∂R26.CollarR26.dx) -
      2 * α * (∫ x, (A x * conj (F x)).re ∂R26.CollarR26.dx) -
      2 * β * (∫ x, ‖F x‖ ^ 2 ∂R26.CollarR26.dx) := by
  have on_dx {g : ℝ → ℝ} (hg : Continuous g) : Integrable g R26.CollarR26.dx := by
    change IntegrableOn g (Ioc 0 1) volume
    exact hg.integrableOn_Ioc
  have iV : Integrable (fun x ↦ ‖V x‖ ^ 2) R26.CollarR26.dx := on_dx (by fun_prop)
  have iAF : Integrable (fun x ↦ (A x * conj (F x)).re) R26.CollarR26.dx :=
    on_dx (Complex.continuous_re.comp (hA.mul (Complex.continuous_conj.comp hF)))
  have iF : Integrable (fun x ↦ ‖F x‖ ^ 2) R26.CollarR26.dx := on_dx (by fun_prop)
  calc
    _ = ∫ x, 2 * ‖V x‖ ^ 2 - 2 * α * (A x * conj (F x)).re - 2 * β * ‖F x‖ ^ 2
          ∂R26.CollarR26.dx := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [sub_mul, neg_mul, mul_assoc, Complex.mul_conj, Complex.sub_re, Complex.neg_re,
        Complex.re_ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      ring
    _ = _ := by
      rw [integral_sub ((iV.const_mul 2).sub' (iAF.const_mul (2 * α))) (iF.const_mul (2 * β)),
        integral_sub (iV.const_mul 2) (iAF.const_mul (2 * α)),
        integral_const_mul, integral_const_mul, integral_const_mul]

#print axioms combine

end Lemma11
end R28
end GoldbachBelowTwo.Hydra051.Independent
