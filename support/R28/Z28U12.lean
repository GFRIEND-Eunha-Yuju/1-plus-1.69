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
namespace Lemma12

/-- Split the collar integral into two squared norms and two real cross terms. -/
theorem combine (W A V T : ℝ → ℂ) (α β : ℝ)
    (hW : Continuous W) (hA : Continuous A) (hV : Continuous V) (hT : Continuous T) :
    (∫ x, (2 * ‖W x‖ ^ 2 + 2 * ((-(α : ℂ) * T x - (β : ℂ) * V x -
      2 * (α : ℂ) * A x) * conj (V x)).re) ∂R26.CollarR26.dx) =
      2 * (∫ x, ‖W x‖ ^ 2 ∂R26.CollarR26.dx) -
      2 * α * (∫ x, (T x * conj (V x)).re ∂R26.CollarR26.dx) -
      2 * β * (∫ x, ‖V x‖ ^ 2 ∂R26.CollarR26.dx) -
      4 * α * (∫ x, (A x * conj (V x)).re ∂R26.CollarR26.dx) := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : Integrable f R26.CollarR26.dx := by
    exact hf.integrableOn_Ioc (a := 0) (b := 1) (μ := volume)
  have hc : Continuous (fun x ↦ conj (V x)) := Complex.continuous_conj.comp hV
  have iW : Integrable (fun x ↦ 2 * ‖W x‖ ^ 2) R26.CollarR26.dx :=
    (hi (hW.norm.pow 2)).const_mul (2 : ℝ)
  have iT : Integrable (fun x ↦ 2 * α * (T x * conj (V x)).re) R26.CollarR26.dx :=
    (hi (Complex.continuous_re.comp (hT.mul hc))).const_mul (2 * α)
  have iV : Integrable (fun x ↦ 2 * β * ‖V x‖ ^ 2) R26.CollarR26.dx :=
    (hi (hV.norm.pow 2)).const_mul (2 * β)
  have iA : Integrable (fun x ↦ 4 * α * (A x * conj (V x)).re) R26.CollarR26.dx :=
    (hi (Complex.continuous_re.comp (hA.mul hc))).const_mul (4 * α)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub iW iT, ← integral_sub (iW.sub' iT) iV,
    ← integral_sub ((iW.sub' iT).sub' iV) iA]
  apply integral_congr_ae
  filter_upwards with x
  rw [two_mul (α : ℂ)]
  simp only [sub_mul, mul_assoc, neg_mul, add_mul,
    Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  ring

#print axioms combine

end Lemma12
end R28
end GoldbachBelowTwo.Hydra051.Independent
