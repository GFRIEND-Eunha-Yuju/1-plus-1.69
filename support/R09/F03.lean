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

namespace F03

/-- The R6 holomorphic bound on the one level already fixed by the published sieve. -/
def Fixed (s : R7.Published.Sieve) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) (hq : 0 < q),
    letI : NeZero q := ⟨hq.ne'⟩
    ∀ T : ℕ, 2 ≤ T → ∀ m : ℕ, 0 < m →
      B5.qMoment (R7.fixed (R7.classical_large (R7.Published.unpack s)) q).H T m ≤
        C * ((q : ℝ) * T * m)^ε * (T : ℝ)^2

/-- Transport the original witness at each test without changing its bound. -/
theorem fixed_of_hol (s : R7.Published.Sieve) (h : R6.Sources.Hol) : Fixed s := by
  intro ε he
  obtain ⟨C, bound⟩ := h ε he
  refine ⟨C, ?_⟩
  intro q hq
  let : NeZero q := ⟨hq.ne'⟩
  let A := R7.fixed (R7.classical_large (R7.Published.unpack s)) q
  intro T hT m hm
  obtain ⟨H, area, le⟩ := bound q hq T hT m hm
  exact (B5.invariant hq (B2.hol_of_area A.area) (B2.hol_of_area area) T hm).trans_le le

/-- No separate choice of holomorphic bases is required in the numerical input. -/
theorem fixed_iff (s : R7.Published.Sieve) : R6.Sources.Hol ↔ Fixed s := by
  refine ⟨fixed_of_hol s, ?_⟩
  intro h ε he
  obtain ⟨C, bound⟩ := h ε he
  refine ⟨C, ?_⟩
  intro q hq T hT m hm
  let : NeZero q := ⟨hq.ne'⟩
  let A := R7.fixed (R7.classical_large (R7.Published.unpack s)) q
  exact ⟨A.H, A.area, bound q hq T hT m hm⟩

#print axioms fixed_of_hol
#print axioms fixed_iff
end F03
end R9
end GoldbachBelowTwo.Hydra051.Independent
