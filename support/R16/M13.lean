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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace M13

/-- Additivity and complex scaling extend a property of white tests to every complex test. -/
theorem complex_of_white (P : (ℝ → ℂ) → Prop)
    (add : ∀ {f g}, FoldPairs.test f → FoldPairs.test g → P f → P g → P (f + g))
    (scale : ∀ (a : ℂ) {f}, FoldPairs.test f → P f → P (a • f))
    (white : ∀ {f}, FoldPairs.test f → R11.Sampling.White f → P f)
    {f} (hf : FoldPairs.test f) : P f := by
  refine R14.K10.annulus_induction P ?_ (fun _ _ h k ↦ add h k) hf
  intro X _ g hg
  refine B17.test_induction_on isOpen_Ioo P ?_ ?_ ?_ hg
  · exact fun _ h ↦ white h.1.1 h.2
  · exact fun _ _ h k ↦ add h.1 k.1
  · exact fun a _ h ↦ scale a h.1

#print axioms complex_of_white

end M13
end R16
end GoldbachBelowTwo.Hydra051.Independent
