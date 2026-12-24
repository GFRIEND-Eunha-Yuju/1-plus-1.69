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
namespace R19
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

namespace Q07

/-- A multiplier smooth on the positive ray preserves tests and cannot enlarge their support. -/
theorem test_mul_of_pos {u f : ℝ → ℂ}
    (hu : ∀ x : ℝ, 0 < x → ContDiffAt ℝ (⊤ : ℕ∞) u x) (hf : FoldPairs.test f) :
    FoldPairs.test (u * f) ∧ tsupport (u * f) ⊆ tsupport f := by
  have hsub : tsupport (u * f) ⊆ tsupport f := tsupport_mul_subset_right
  refine ⟨⟨contDiff_iff_contDiffAt.mpr ?_, hf.2.1.mul_left, hsub.trans hf.2.2⟩, hsub⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hu x (hf.2.2 hx)).mul hf.1.contDiffAt
  · have hz : u * f =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hsub h))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hz

/-- A smooth germ at a positive node realized globally by cutting off inside the positive ray. -/
theorem exists_smooth_cutoff {u : ℝ → ℂ} {a : ℝ}
    (hu : ∀ x : ℝ, 0 < x → ContDiffAt ℝ (⊤ : ℕ∞) u x) (ha : 0 < a) :
    ∃ v : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) v ∧ v =ᶠ[𝓝 a] u := by
  let β : ContDiffBump a := ⟨a / 4, a / 2, by positivity, by linarith⟩
  let f : ℝ → ℂ := fun x ↦ (β x : ℂ)
  have hsub : tsupport f ⊆ Metric.closedBall a (a / 2) := by
    change tsupport f ⊆ Metric.closedBall a β.rOut
    rw [← β.tsupport_eq]
    apply closure_mono
    intro x
    simp [Function.mem_support, f]
  have hf : FoldPairs.test f := by
    refine ⟨R11.Sampling.real_smooth β.contDiff,
      (isCompact_closedBall a (a / 2)).of_isClosed_subset (isClosed_tsupport f) hsub, ?_⟩
    intro x hx
    have h := hsub hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at h
    exact show 0 < x by linarith only [h.1, ha]
  refine ⟨u * f, (test_mul_of_pos hu hf).1.1, ?_⟩
  filter_upwards [β.eventuallyEq_one] with x hx
  change β x = 1 at hx
  change u x * (β x : ℂ) = u x
  rw [hx, Complex.ofReal_one, mul_one]

#print axioms test_mul_of_pos
#print axioms exists_smooth_cutoff

end Q07
end R19
end GoldbachBelowTwo.Hydra051.Independent
