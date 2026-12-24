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

namespace M14

/-- Split a white test at distinct samples while preserving all its sampled zeros. -/
theorem partition {ι : Type*} {x : ι → ℝ} (hx : Function.Injective x)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) (hw : R11.Sampling.White f)
    {i j : ι} (_hi : f (x i) ≠ 0) (_hj : f (x j) ≠ 0) (hij : i ≠ j) :
    ∃ g h : ℝ → ℂ, FoldPairs.test g ∧ R11.Sampling.White g ∧
      FoldPairs.test h ∧ R11.Sampling.White h ∧ f = g + h ∧
      g (x i) = 0 ∧ h (x j) = 0 ∧
      ∀ d, f (x d) = 0 → g (x d) = 0 ∧ h (x d) = 0 := by
  have e : x i ≠ x j := fun he ↦ hij (hx he)
  refine ⟨R11.Sampling.part (x i) (x j) f, R11.Sampling.part (x j) (x i) f,
    R11.Sampling.smooth e hf, R11.Sampling.white _ _ hw,
    R11.Sampling.smooth e.symm hf, R11.Sampling.white _ _ hw,
    (R11.Sampling.partition (f := f) e).symm, ?_, ?_, ?_⟩
  · simp [R11.Sampling.part, R11.Sampling.tooth]
  · simp [R11.Sampling.part, R11.Sampling.tooth]
  · intro d hd
    simp [R11.Sampling.part, hd]

#print axioms partition
end M14
end R16
end GoldbachBelowTwo.Hydra051.Independent
