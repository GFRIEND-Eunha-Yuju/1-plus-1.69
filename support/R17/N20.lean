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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace N20
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8

/-- Enumerate all admissible weights once, starting at weight two. -/
def evenWeights : ℕ ≃ Weights false where
  toFun j := ⟨2*j+2, ⟨j+1, by omega⟩, by omega, rfl⟩
  invFun k := (k.val - 2) / 2
  left_inv j := by change (2*j+2-2)/2 = j; omega
  right_inv k := by
    apply Subtype.ext
    change 2*((k.val-2)/2)+2 = k.val
    obtain ⟨r, hr⟩ := k.property.1
    have hk := k.property.2.1
    omega

/-- The original p.151 summand, including the zero branch for opposite signs. -/
def weightTerm (q : ℕ) [NeZero q] (H : HolData) (w b : Bool) (h n : ℕ)
    (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  if b then 0 else ∑ i : Fin (H.dim k),
    B7.term151 k h n f (psiQ k (H.form k i) 1 h)
      (psiQ k (H.form k i) (TwoCusps.chart q w) n)

theorem regular_eq_tsum (q : ℕ) [NeZero q] (H : HolData) (w b : Bool)
    (h n : ℕ) (f : ℝ → ℂ) :
    TwoCusps.regular q H w b h n f =
      ∑' j : ℕ, weightTerm q H w b h n f (2*j+2) := by
  refine Eq.trans ?_ (evenWeights.tsum_eq
    (fun k => weightTerm q H w b h n f k.val)).symm
  cases b
  · rfl
  · simp only [TwoCusps.regular, weightTerm, ↓reduceIte, tsum_zero]

variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

theorem summable_weights (D : Original.Bases) (s : Rotate.Infinity D) (w b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Summable (fun k : Weights false => weightTerm q (D.atQ q).H w b h n f k.val) := by
  have sv := Rotate.sieve D s
  have a := (D.atQ q).area
  cases b
  · cases w
    · exact K16.summable_I sv a hf hh hn
    · have sel := selected (classical_large (unpack sv))
      obtain ⟨o₁, o₂⟩ := B7.canonical_IW (B2.hol_of_area a)
      refine (H11.row_sum sel a false hh hn hf).congr fun k => ?_
      refine (H11.block_eq q (D.atQ q).H h n f k).symm.trans ?_
      exact Finset.sum_congr rfl fun i _ =>
        (B7.wk_eq_qTerm (B2.hol_of_area a) o₁ o₂ (D.atQ q).S.F k i hh hn f).symm
  · exact summable_zero

private theorem reindex (g : ℕ → ℂ) (hg : Summable (fun k : Weights false => g k.val)) :
    Summable (fun j : ℕ => g (2*j+2)) := by
  have hs := hg.comp_injective (i := ⇑evenWeights) evenWeights.injective
  exact hs

theorem summable_even (D : Original.Bases) (s : Rotate.Infinity D) (w b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Summable (fun j : ℕ => weightTerm q (D.atQ q).H w b h n f (2*j+2)) :=
  reindex (weightTerm q (D.atQ q).H w b h n f) (summable_weights (q := q) D s w b hh hn hf)

/-- The first N even weights are 2, 4, ..., 2N. -/
theorem tendsto_regular (D : Original.Bases) (s : Rotate.Infinity D) (w b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
      weightTerm q (D.atQ q).H w b h n f (2*j+2)) atTop
        (𝓝 (TwoCusps.regular q (D.atQ q).H w b h n f)) := by
  rw [regular_eq_tsum]
  exact (summable_even (q := q) D s w b hh hn hf).hasSum.tendsto_sum_nat

/-- Inclusive weight cutoff K, also for odd K. -/
theorem tendsto_regular_cutoff (D : Original.Bases) (s : Rotate.Infinity D) (w b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Tendsto (fun K : ℕ => ∑ j ∈ Finset.range (K / 2),
      weightTerm q (D.atQ q).H w b h n f (2*j+2)) atTop
        (𝓝 (TwoCusps.regular q (D.atQ q).H w b h n f)) := by
  have lim : Tendsto (fun K : ℕ => K / 2) atTop atTop :=
    tendsto_atTop.2 fun m => eventually_atTop.2 ⟨2*m, fun K hK => by omega⟩
  exact (tendsto_regular (q := q) D s w b hh hn hf).comp lim

#print axioms regular_eq_tsum
#print axioms summable_weights
#print axioms summable_even
#print axioms tendsto_regular
#print axioms tendsto_regular_cutoff
end N20
end R17
end GoldbachBelowTwo.Hydra051.Independent
