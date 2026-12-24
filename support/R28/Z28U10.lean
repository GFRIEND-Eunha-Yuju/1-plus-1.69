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
namespace Lemma10

open R26.CollarR26 (dx)

/-- Expansion of the squared norm of a sum over the horizontal collar interval. -/
theorem integral_norm_add_sq (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    (∫ x, ‖f x + g x‖ ^ 2 ∂dx) =
      (∫ x, ‖f x‖ ^ 2 ∂dx) + (∫ x, ‖g x‖ ^ 2 ∂dx) +
        2 * (∫ x, (f x * conj (g x)).re ∂dx) := by
  have on_dx {h : ℝ → ℝ} (hh : Continuous h) : Integrable h dx := by
    unfold R26.CollarR26.dx
    exact hh.integrableOn_Ioc
  have fi : Integrable (fun x ↦ ‖f x‖ ^ 2) dx := on_dx (hf.norm.pow 2)
  have gi : Integrable (fun x ↦ ‖g x‖ ^ 2) dx := on_dx (hg.norm.pow 2)
  have fgi : Integrable (fun x ↦ ‖f x‖ ^ 2 + ‖g x‖ ^ 2) dx := fi.add gi
  have ci : Integrable (fun x ↦ (f x * conj (g x)).re) dx :=
    on_dx (Complex.continuous_re.comp (hf.mul (Complex.continuous_conj.comp hg)))
  rw [← integral_add fi gi, ← integral_const_mul, ← integral_add fgi (ci.const_mul 2)]
  simp only [Complex.sq_norm, Complex.normSq_add]

#print axioms integral_norm_add_sq

/-- Nonnegativity of the expanded horizontal integral for two continuous functions. -/
theorem integral_norm_add_sq_nonneg (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    0 ≤ (∫ x, ‖f x‖ ^ 2 ∂dx) + (∫ x, ‖g x‖ ^ 2 ∂dx) +
      2 * (∫ x, (f x * conj (g x)).re ∂dx) := by
  rw [← integral_norm_add_sq f g hf hg]
  exact integral_nonneg fun x ↦ sq_nonneg ‖f x + g x‖

#print axioms integral_norm_add_sq_nonneg

end Lemma10
end R28
end GoldbachBelowTwo.Hydra051.Independent
