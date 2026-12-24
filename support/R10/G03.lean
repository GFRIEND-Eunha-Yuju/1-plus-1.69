import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace G03

/-- Enumerate all indices in nondecreasing order, retaining every copy of a repeated value. -/
theorem sort {ι : Type*} [Infinite ι] (e : ι → ℝ)
    (hfin : ∀ x : ℝ, {i | e i ≤ x}.Finite) :
    ∃ p : ℕ ≃ ι, Monotone (e ∘ p) := by
  -- Refine the order on values by a tie-breaker on indices.
  let : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  let key : ι → ℝ ×ₗ ι := fun i ↦ toLex (e i, i)
  have hk : Function.Injective key := fun _ _ h ↦ congrArg (fun x ↦ (ofLex x).2) h
  have hkey (i j : ι) : key i ≤ key j → e i ≤ e j :=
    Prod.Lex.monotone_fst (key i) (key j)
  let : LinearOrder ι := LinearOrder.lift' key hk
  have he : Monotone e := fun {i j} hij ↦ hkey i j hij
  -- Strict initial segments are finite, so their cardinalities separate indices.
  have hf (j : ι) : (Set.Iio j).Finite :=
    (hfin (e j)).subset fun _ hij ↦ he (Set.mem_Iio.mp hij).le
  let rank : ι → ℕ := fun i ↦ (Set.Iio i).ncard
  have hr : StrictMono rank := fun {_ j} hij ↦
    Set.ncard_lt_ncard (Set.Iio_ssubset_Iio hij) (hf j)
  -- Enumerate the infinite range of ranks and transport back to the indices.
  have : Infinite (Set.range rank) := (Set.infinite_range_of_injective hr.injective).to_subtype
  let p : ℕ ≃o ι := (Nat.Subtype.orderIsoOfNat (Set.range rank)).trans (hr.orderIso rank).symm
  exact ⟨p.toEquiv, he.comp p.monotone⟩

#check @sort
#print axioms sort

end G03
end R10
end GoldbachBelowTwo.Hydra051.Independent
