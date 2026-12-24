import Bounds6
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
namespace R6

namespace Sources
/-- Only the exceptional rows actually needed at positive levels.
The square root has no sign convention. -/
def Gap : Prop := ∀ q : ℕ, ∀ [NeZero q], ∀ S : Bare q, ∀ i,
  S.F.ev i < 1/4 → Real.sqrt (1/4-S.F.ev i) ≤ 7/64

/-- A unit test of the Maass inequality supplies a simultaneous basis.
This direction does not assume a mixed trace. -/
theorem gap_from_rows (m : Maass) (k : Gap) : B6.LaplacianKS := by
  apply B6.laplacian_iff_gap.mpr
  apply B6.gap_of_exceptional17
  intro q hq
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  obtain ⟨_,f⟩ := m 1 one_pos
  obtain ⟨S,_⟩ := f q 1 le_rfl 1 le_rfl
  obtain ⟨H,_⟩ := C20.exists_petersson hq
  exact ⟨table S.F H,fun i => spec (S.F.ev i),S.base H,
    fun i _ hi => B6.signed_root hi ((B6.ks_sqrt_iff _).mp (k q S i hi))⟩

theorem route_b170 (u : Topa24) (v : T17) (s : DI) (r : Point)
    (m : Maass) (h : Hol) (g : Audit217.StandardGRH) (k : Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  from_articles u v s (to_point r) (to_maass m) (to_hol h) g (gap_from_rows m k)

theorem route_strict (u : Topa24) (v : T17) (s : DI) (r : Point)
    (m : Maass) (h : Hol) (g : Audit217.StandardGRH) (k : Gap) : StrictPair.pairs :=
  from_articles_strict u v s (to_point r) (to_maass m) (to_hol h) g (gap_from_rows m k)

#print axioms gap_from_rows
#print axioms route_b170
#print axioms route_strict
end Sources
end R6
end GoldbachBelowTwo.Hydra051.Independent
