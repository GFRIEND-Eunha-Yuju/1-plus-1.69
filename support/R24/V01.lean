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
namespace R24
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

namespace Unit01

theorem pairing_limit {α : Type} [MeasurableSpace α] {μ : Measure α}
    {X : α → ℂ} {Y : ℕ → α → ℂ}
    (hx : MemLp X 2 μ) (hy : ∀ N, MemLp (Y N) 2 μ)
    (h : Tendsto (fun N => eLpNorm (Y N - X) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ z, Y N z * conj (X z) ∂μ) atTop
      (𝓝 (↑(∫ z, ‖X z‖ ^ 2 ∂μ) : ℂ)) := by
  have hLp : Tendsto (fun N => (hy N).toLp (Y N)) atTop (𝓝 (hx.toLp X)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp] using h
  have hc : Tendsto (fun _ : ℕ => hx.toLp X) atTop (𝓝 (hx.toLp X)) :=
    tendsto_const_nhds
  have hi := Filter.Tendsto.inner (𝕜 := ℂ) hc hLp
  have hself : inner ℂ (hx.toLp X) (hx.toLp X) =
      (↑(∫ z, ‖X z‖ ^ 2 ∂μ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp] with z hz
    rw [hz, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [hself] at hi
  refine hi.congr' (Eventually.of_forall fun N => ?_)
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp, (hy N).coeFn_toLp] with z hz hNz
  rw [hz, hNz]
  exact RCLike.inner_apply _ _

#print axioms pairing_limit

end Unit01
end R24
end GoldbachBelowTwo.Hydra051.Independent
