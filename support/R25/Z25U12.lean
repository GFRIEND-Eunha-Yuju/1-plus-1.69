import CuspPatch24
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
namespace R25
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

private lemma integral_eq_dist_sq {α : Type} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℂ} (hf : MemLp F 2 μ) (hg : MemLp G 2 μ) :
    (∫ z, ‖F z - G z‖ ^ 2 ∂μ) = dist (hf.toLp F) (hg.toLp G) ^ 2 := by
  rw [dist_eq_norm, ← MemLp.toLp_sub,
    ← real_inner_self_eq_norm_sq ((hf.sub hg).toLp (F - G)), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hf.sub hg).coeFn_toLp] with z hz
  simp only [hz, Pi.sub_apply, real_inner_self_eq_norm_sq]

/-- Mean-square convergence preserves the squared distance to any fixed L² function. -/
theorem approx {α : Type} [MeasurableSpace α] {μ : Measure α}
    {X Y : α → ℂ} {Z : ℕ → α → ℂ}
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hz : ∀ N, MemLp (Z N) 2 μ)
    (h : Tendsto (fun N ↦ ∫ z, ‖Z N z - Y z‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ z, ‖Z N z - X z‖ ^ 2 ∂μ) atTop (𝓝 (∫ z, ‖Y z - X z‖ ^ 2 ∂μ)) := by
  have hzy : Tendsto (fun N ↦ (hz N).toLp (Z N)) atTop (𝓝 (hy.toLp Y)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hs := h.sqrt
    rw [Real.sqrt_zero] at hs
    refine hs.congr' (Eventually.of_forall fun N ↦ ?_)
    rw [integral_eq_dist_sq (hz N) hy, Real.sqrt_sq dist_nonneg]
  have hd : Tendsto (fun N ↦ dist ((hz N).toLp (Z N)) (hx.toLp X)) atTop
      (𝓝 (dist (hy.toLp Y) (hx.toLp X))) := hzy.dist tendsto_const_nhds
  rw [integral_eq_dist_sq hy hx]
  exact (hd.pow 2).congr' (Eventually.of_forall fun N ↦ (integral_eq_dist_sq (hz N) hx).symm)

#print axioms approx

end Lemma12
end R25
end GoldbachBelowTwo.Hydra051.Independent
