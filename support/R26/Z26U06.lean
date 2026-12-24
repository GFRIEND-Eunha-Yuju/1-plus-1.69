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
namespace R26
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

namespace Lemma06

/-- A vanishing bound on the squared L² tails makes the associated L² classes Cauchy. -/
theorem cauchy_of_tail {α : Type} [MeasurableSpace α] {μ : Measure α}
    (Y : ℕ → α → ℂ) (hY : ∀ n, MemLp (Y n) 2 μ)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hh : ∀ m n, m ≤ n → (∫ z, ‖Y n z - Y m z‖ ^ 2 ∂μ) ≤ r m) :
    CauchySeq (fun n ↦ (hY n).toLp (Y n)) := by
  refine Metric.cauchySeq_iff'.2 ?_
  intro ε hε
  obtain ⟨m, hm⟩ := (hr.eventually (gt_mem_nhds (pow_pos hε 2))).exists
  refine ⟨m, fun n hmn ↦ ?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [dist_eq_norm, ← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine lt_of_eq_of_lt ?_ ((hh m n hmn).trans_lt hm)
  apply integral_congr_ae
  filter_upwards [((hY n).sub (hY m)).coeFn_toLp] with z hz
  rw [real_inner_self_eq_norm_sq, hz, Pi.sub_apply]

#print axioms cauchy_of_tail

end Lemma06
end R26
end GoldbachBelowTwo.Hydra051.Independent
