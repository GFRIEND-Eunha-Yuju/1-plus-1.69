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

namespace Q06

/-- Scale of the full reciprocal grid, before restricting the denominators. -/
def A (q h n : ℕ) : ℝ := 4 * Real.pi * Real.sqrt ((h : ℝ) * n) / Real.sqrt q

variable {q h n j : ℕ} {f : ℝ → ℂ}

theorem A_pos (hq : 0 < q) (hh : 0 < h) (hn : 0 < n) : 0 < A q h n := by
  unfold A
  positivity

theorem node_eq_div (q h n : ℕ) (d : AdmC q) :
    R11.Sampling.node q h n d = A q h n / (d.val : ℝ) := by
  unfold R11.Sampling.node A
  rw [div_div, mul_comm (Real.sqrt q)]

/-- A delta on all positive denominators restricts to a unit sample or to zero. -/
theorem geo_delta (b : Bool) (hj : 0 < j) (hf : FoldPairs.test f)
    (hs : ∀ i : ℕ, 0 < i → f (A q h n / (i : ℝ)) = if i = j then 1 else 0) :
    R10.Kuz.geo q b h n f =
      if hc : Nat.Coprime q j then R11.H10.geoWeight q b h n ⟨j, hj, hc.symm⟩ else 0 := by
  have sample (d : AdmC q) :
      R11.H10.cutoff q h n f d = if d.val = j then 1 else 0 := by
    change f (R11.Sampling.node q h n d) = _
    rw [node_eq_div]
    exact hs d.val d.property.1
  split
  · rename_i hc
    apply R11.Sampling.unit_geo
    intro d
    rw [sample d]
    simp only [Subtype.ext_iff]
  · rename_i hc
    rw [R11.H10.geo_eq_sum q b h n hf]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hne : d.val ≠ j := by
      intro e
      exact hc (e ▸ d.property.2.symm)
    rw [R11.H10.geoTerm, sample d, ite_eq_right hne, mul_zero]

/-- The mixed cusp pair (I, Wq) for either sign, by geometric reindexing alone. -/
theorem mixed_geo (b : Bool) (hq : 0 < q) (_hh : 0 < h) (_hn : 0 < n) (hj : 0 < j)
    (hf : FoldPairs.test f)
    (hs : ∀ i : ℕ, 0 < i → f (A q h n / (i : ℝ)) = if i = j then 1 else 0) :
    kloostermanSide q 1 (fricke q hq) h (R10.Kuz.signed b n) f =
      if hc : Nat.Coprime q j then R11.H10.geoWeight q b h n ⟨j, hj, hc.symm⟩ else 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  exact (R17.N06.side q true b h n f).trans (geo_delta b hj hf hs)

#print axioms A
#print axioms A_pos
#print axioms node_eq_div
#print axioms geo_delta
#print axioms mixed_geo

end Q06
end R19
end GoldbachBelowTwo.Hydra051.Independent
