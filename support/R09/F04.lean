import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace F04

/-- Completeness realizes the least positive cusp eigenvalue on this very list. -/
theorem level_iff {q : ℕ} [NeZero q] (L : R7.Level q) (c : ℝ) :
    c ≤ firstValue q ↔ ∀ i : ℕ, c ≤ L.S.F.ev i := by
  have b := L.S.base L.H
  have least := firstValue_least b
  constructor
  · intro h i
    exact h.trans (least.2 ⟨b.pos i, _, _, b.cusp i, b.nz i, (spec_sq _).symm⟩)
  · intro rows
    obtain ⟨i, hi⟩ := realized_at b least.1
    exact (rows i).trans_eq hi

/-- The published gap is exactly the row bound on the family fixed by the sieve. -/
theorem fixed_iff (s : R7.Published.Sieve) :
    R7.Published.P26 ↔ ∀ (q : ℕ) [NeZero q] (i : ℕ),
      (975 : ℝ) / 4096 ≤ (R7.fixed (R7.classical_large (R7.Published.unpack s)) q).S.F.ev i := by
  have nn : ∀ q : ℕ, 1 ≤ q → 0 ≤ firstValue q := by
    intro q _
    unfold firstValue
    exact Real.sInf_nonneg (fun _ ha ↦ ha.1.le)
  rw [R7.Published.P26, Review207.Paper.p26_nn (first := firstValue) nn]
  constructor
  · intro h q inst
    exact (level_iff (R7.fixed (R7.classical_large (R7.Published.unpack s)) q) _).mp
      (h q (NeZero.pos q))
  · intro h q hq
    let : NeZero q := ⟨Nat.ne_of_gt hq⟩
    exact (level_iff (R7.fixed (R7.classical_large (R7.Published.unpack s)) q) _).mpr (h q)

#check @fixed_iff
#print axioms level_iff
#print axioms fixed_iff
end F04
end R9
end GoldbachBelowTwo.Hydra051.Independent
