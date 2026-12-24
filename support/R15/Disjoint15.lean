import Cover15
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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Disjoint
open R14.Fixed14
open R8 R10.Journal Moves

theorem trace (D : Original.Bases) (s : Rotate.Infinity D)
    (v : One D ∧ Higher D) : Concrete23 :=
  R14.Fixed14.trace D ((Rotate.theorem2 D).mpr s) v

theorem trace_iff (D : Original.Bases) (s : Rotate.Infinity D) :
    Concrete23 ↔ One D ∧ Higher D :=
  R14.Fixed14.fixed_iff D ((Rotate.theorem2 D).mpr s)

theorem data (D : Original.Bases) (s : Rotate.Infinity D)
    (v : Self D ∧ Higher D) : T17Data ∧ F07Data :=
  R14.Fixed14.data D ((Rotate.theorem2 D).mpr s) v

theorem six (D : Original.Bases) (s : Rotate.Infinity D)
    (r : Ranges.Midpoint D) (m : Ranges.SmallM D) (h : Ranges.SmallH D)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64)
    (mix : Concrete23) :
    Projection.Lemma39 ∧ Projection.Lemma38 ∧ MichelRaw72 ∧ BHMRaw72 ∧ ParameterBound := by
  obtain ⟨pt,ma,ho⟩ := (Ranges.iff_all D s).mpr ⟨r,m,h⟩
  exact R10.Journal.six D ((Rotate.theorem2 D).mpr s) pt ma ho k mix

#print axioms trace
#print axioms trace_iff
#print axioms data
#print axioms six

theorem target
    (D : Original.Bases) (s : Rotate.Infinity D)
    (v : One D ∧ Higher D)
    (r : Ranges.Midpoint D)
    (m : Ranges.SmallM D)
    (h : Ranges.SmallH D) (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have mix := trace D s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := six D s r m h k mix
  exact Cut59.mixed23_b170 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (d14_grh_iff.mpr g) ks

theorem target_exact
    (D : Original.Bases) (s : Rotate.Infinity D)
    (v : One D ∧ Higher D)
    (r : Ranges.Midpoint D)
    (m : Ranges.SmallM D)
    (h : Ranges.SmallH D) (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have mix := trace D s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := six D s r m h k mix
  exact Cut59.exact_mixed23 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (d14_grh_iff.mpr g) ks

theorem target_1697
    (D : Original.Bases) (s : Rotate.Infinity D)
    (v : One D ∧ Higher D)
    (r : Ranges.Midpoint D)
    (m : Ranges.SmallM D)
    (h : Ranges.SmallH D) (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ) - 1) N := by
  obtain ⟨T,t⟩ := target_exact D s v r m h g k
  exact ⟨T, fun N e a => (t N e a).1⟩

theorem target_strict
    (D : Original.Bases) (s : Rotate.Infinity D)
    (v : One D ∧ Higher D)
    (r : Ranges.Midpoint D)
    (m : Ranges.SmallM D)
    (h : Ranges.SmallH D) (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) : StrictPair.pairs := by
  obtain ⟨T,t⟩ := target_exact D s v r m h g k
  refine ⟨T,?_⟩
  intro N e a
  obtain ⟨p,hp,lt,w⟩ := (t N e a).2
  refine ⟨p,hp,lt,?_⟩
  rcases w with sum | ⟨r,q,hr,hq,ord,eq,rq⟩
  · exact Or.inl sum
  · exact Or.inr ⟨r,q,hr,hq,ord,eq,rq,StrictPair.descend hq rq⟩


theorem combined
    (D : Original.Bases) (s : Rotate.Infinity D)
    (v : Self D ∧ Higher D)
    (r : Ranges.Midpoint D)
    (m : Ranges.SmallM D)
    (h : Ranges.SmallH D) (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    T17Data ∧ F07Data ∧ Concrete23 ∧ (∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N) := by
  obtain ⟨a,d⟩ := data D s v
  have w := And.intro (at_one D v.1) v.2
  exact ⟨a,d,trace D s w,target D s w r m h g k⟩

#print axioms combined
#print axioms target
#print axioms target_exact
#print axioms target_1697
#print axioms target_strict
end Disjoint
end R15
end GoldbachBelowTwo.Hydra051.Independent
