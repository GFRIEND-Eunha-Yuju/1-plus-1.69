import Numeric16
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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Papers
open R8 R10.Journal Moves

theorem recover (s : ∀ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : TwoCusps.Theorem23) :
    ∃ D : Original.Bases, Rotate.Infinity D ∧ Samples.Mixed D ∧ Samples.Same D := by
  obtain ⟨D⟩ := Canon.bases v
  have d := (Rotate.theorem2 D).mp (s D)
  exact ⟨D,d,(Samples.iff_two D d).mp v⟩

theorem trace (s : ∀ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : TwoCusps.Theorem23) : Concrete23 := by
  obtain ⟨D,a,b,_⟩ := recover s v
  exact Numeric.trace D a b

theorem data (s : ∀ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : TwoCusps.Theorem23) : T17Data ∧ F07Data := by
  obtain ⟨D,a,b,c⟩ := recover s v
  exact Samples.data D a b c

theorem six (s : ∀ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : TwoCusps.Theorem23)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D)
    (k : eigenvalues) (mix : Concrete23) :
    Projection.Lemma39 ∧ Projection.Lemma38 ∧ MichelRaw72 ∧ BHMRaw72 ∧ ParameterBound := by
  obtain ⟨D⟩ := Canon.bases v
  have a := (Rotate.theorem2 D).mp (s D)
  obtain ⟨e,f,u⟩ := (Ranges.iff_all D a).mp ⟨r D,m D,h D⟩
  exact Numeric.six D a e f u k mix

#print axioms recover
#print axioms data
#print axioms six

theorem target
    (s : ∀ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : TwoCusps.Theorem23)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : eigenvalues) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have mix := trace s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := six s v r m h k mix
  exact Cut59.mixed23_b170 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (d14_grh_iff.mpr g) ks

theorem target_exact
    (s : ∀ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : TwoCusps.Theorem23)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : eigenvalues) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have mix := trace s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := six s v r m h k mix
  exact Cut59.exact_mixed23 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (d14_grh_iff.mpr g) ks

theorem target_1697
    (s : ∀ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : TwoCusps.Theorem23)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : eigenvalues) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ) - 1) N := by
  obtain ⟨T,t⟩ := target_exact s v r m h g k
  exact ⟨T, fun N e a => (t N e a).1⟩

theorem target_strict
    (s : ∀ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : TwoCusps.Theorem23)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : eigenvalues) : StrictPair.pairs := by
  obtain ⟨T,t⟩ := target_exact s v r m h g k
  refine ⟨T,?_⟩
  intro N e a
  obtain ⟨p,hp,lt,w⟩ := (t N e a).2
  refine ⟨p,hp,lt,?_⟩
  rcases w with sum | ⟨r,q,hr,hq,ord,eq,rq⟩
  · exact Or.inl sum
  · exact Or.inr ⟨r,q,hr,hq,ord,eq,rq,StrictPair.descend hq rq⟩


theorem combined
    (s : ∀ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : TwoCusps.Theorem23)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : eigenvalues) :
    T17Data ∧ F07Data ∧ Concrete23 ∧ (∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N) := by
  obtain ⟨a,d⟩ := data s v
  exact ⟨a,d,trace s v,target s v r m h g k⟩

#print axioms combined
#print axioms trace
#print axioms target
#print axioms target_exact
#print axioms target_1697
#print axioms target_strict
end Papers
end R16
end GoldbachBelowTwo.Hydra051.Independent
