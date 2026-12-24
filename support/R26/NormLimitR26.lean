import Z26U05
import Z26U06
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
namespace NormLimitR26
variable {α : Type} [MeasurableSpace α] {μ : Measure α} {X : α → ℂ} {Y : ℕ → α → ℂ} {M : ℝ}

theorem norm_limit (hx : MemLp X 2 μ) (hy : ∀ n, MemLp (Y n) 2 μ)
    (hl : Tendsto (fun n => eLpNorm (Y n - X) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, ‖Y n z‖^2 ∂μ) atTop (𝓝 (∫ z, ‖X z‖^2 ∂μ)) := by
  have eq {G : α → ℂ} (hg : MemLp G 2 μ) :
      (∫ z, ‖G z‖^2 ∂μ) = ‖hg.toLp G‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with z hz
    rw [real_inner_self_eq_norm_sq, hz]
  have hLp : Tendsto (fun n => (hy n).toLp (Y n)) atTop (𝓝 (hx.toLp X)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp] using hl
  rw [eq hx]
  exact (hLp.norm.pow 2).congr' (Eventually.of_forall fun n => (eq (hy n)).symm)

theorem nested (hy : ∀ n, MemLp (Y n) 2 μ)
    (ht : Tendsto (fun n => ∫ z, ‖Y n z‖^2 ∂μ) atTop (𝓝 M))
    (he : ∀ᶠ m in atTop, ∀ n ≥ m, (∫ z, (Y n z - Y m z) * conj (Y m z) ∂μ) = 0) :
    CauchySeq (fun n => (hy n).toLp (Y n)) := by
  refine Metric.cauchySeq_iff'.2 ?_
  intro ε hε
  have e := pow_pos hε 2
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((ht.eventually (Metric.ball_mem_nhds M (half_pos e))).and he)
  have he' := (hm m le_rfl).2
  refine ⟨m, fun n hmn => ?_⟩
  have hn := (hm n hmn).1
  have h0 := (hm m le_rfl).1
  rw [Real.dist_eq, abs_lt] at hn h0
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [dist_eq_norm, ← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have herr : MemLp (fun z => Y n z - Y m z) 2 μ := (hy n).sub (hy m)
  have hadd := R25.Lemma09.mass_add herr (hy m) (he' n hmn)
  simp only [sub_add_cancel] at hadd
  refine lt_of_eq_of_lt (b := ∫ z, ‖Y n z - Y m z‖^2 ∂μ) ?_ (by linarith)
  apply integral_congr_ae
  filter_upwards [((hy n).sub (hy m)).coeFn_toLp] with z hz
  rw [real_inner_self_eq_norm_sq, hz, Pi.sub_apply]

#print axioms norm_limit
#print axioms nested
end NormLimitR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
