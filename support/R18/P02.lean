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
namespace R18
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
namespace P02

/-- For the given area-normalized holomorphic data, the first N even
weights converge to the full weight series. -/
theorem limit (s : R17.Anchor.DI) (z : Spatial.SpectralBases)
    {q : ℕ} [NeZero q] {H : HolData} (a : B2.AreaHol q H) (w b : Bool)
    {h n : ℕ} (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
      R17.N20.weightTerm q H w b h n f (2*j+2)) atTop
      (𝓝 (∑' j : ℕ, R17.N20.weightTerm q H w b h n f (2*j+2))) := by
  have sv : R7.Published.Sieve := by
    obtain ⟨D⟩ := Original.bases_iff.mpr z
    exact Rotate.sieve D ((Rotate.theorem2 D).mp (s D))
  have hs : Summable (fun k : Weights false =>
      R17.N20.weightTerm q H w b h n f k.val) := by
    cases b
    · cases w
      · exact K16.summable_I sv a hf hh hn
      · have sel := selected (classical_large (unpack sv))
        obtain ⟨o₁, o₂⟩ := B7.canonical_IW (B2.hol_of_area a)
        refine (H11.row_sum sel a false hh hn hf).congr fun k => ?_
        refine (H11.block_eq q H h n f k).symm.trans ?_
        -- The holomorphic entries of the table are independent of its Maa component.
        let F : Maa := ⟨0, 0, 0⟩
        exact Finset.sum_congr rfl fun i _ =>
          (B7.wk_eq_qTerm (B2.hol_of_area a) o₁ o₂ F k i hh hn f).symm
    · exact summable_zero
  have he := hs.comp_injective (i := ⇑R17.N20.evenWeights) R17.N20.evenWeights.injective
  exact he.hasSum.tendsto_sum_nat

#print axioms limit

end P02
end R18
end GoldbachBelowTwo.Hydra051.Independent
