import Fixed9
import Sieve9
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


open R8
theorem trace (u : Topa24) (s : Spatial.LargeSieve) (v : Paper.Mixed (Spatial.restore s)) :
    Concrete23 := Paper.concrete u (Spatial.restore s) v

theorem target (u : Topa24) (s : Spatial.LargeSieve) (v : Paper.Mixed (Spatial.restore s))
    (r : F01.Fixed (Spatial.restore s)) (m : F02.Fixed (Spatial.restore s))
    (h : F03.Fixed (Spatial.restore s)) (g : R7.GRH) (k : Paper.Gap (Spatial.restore s)) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  Paper.target u (Spatial.restore s) v r m h g k

theorem target_exact (u : Topa24) (s : Spatial.LargeSieve) (v : Paper.Mixed (Spatial.restore s))
    (r : F01.Fixed (Spatial.restore s)) (m : F02.Fixed (Spatial.restore s))
    (h : F03.Fixed (Spatial.restore s)) (g : R7.GRH) (k : Paper.Gap (Spatial.restore s)) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) :=
  Paper.exact_result u (Spatial.restore s) v r m h g k

theorem target_1697 (u : Topa24) (s : Spatial.LargeSieve) (v : Paper.Mixed (Spatial.restore s))
    (r : F01.Fixed (Spatial.restore s)) (m : F02.Fixed (Spatial.restore s))
    (h : F03.Fixed (Spatial.restore s)) (g : R7.GRH) (k : Paper.Gap (Spatial.restore s)) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ) - 1) N := by
  obtain ⟨T,t⟩ := target_exact u s v r m h g k
  exact ⟨T, fun N e a => (t N e a).1⟩

theorem target_strict (u : Topa24) (s : Spatial.LargeSieve) (v : Paper.Mixed (Spatial.restore s))
    (r : F01.Fixed (Spatial.restore s)) (m : F02.Fixed (Spatial.restore s))
    (h : F03.Fixed (Spatial.restore s)) (g : R7.GRH) (k : Paper.Gap (Spatial.restore s)) : StrictPair.pairs := by
  obtain ⟨T,t⟩ := target_exact u s v r m h g k
  refine ⟨T,?_⟩
  intro N e a
  obtain ⟨p,hp,lt,w⟩ := (t N e a).2
  refine ⟨p,hp,lt,?_⟩
  rcases w with sum | ⟨r,q,hr,hq,ord,eq,rq⟩
  · exact Or.inl sum
  · exact Or.inr ⟨r,q,hr,hq,ord,eq,rq,StrictPair.descend hq rq⟩

theorem target_real (u : Topa24) (s : Spatial.LargeSieve) (v : Paper.Mixed (Spatial.restore s))
    (r : F01.Fixed (Spatial.restore s)) (m : F02.Fixed (Spatial.restore s))
    (h : F03.Fixed (Spatial.restore s)) (g : R7.GRH) (k : Paper.Gap (Spatial.restore s)) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, p.Prime ∧ p < N ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N = p + r*q ∧
          (r : ℝ) < (q : ℝ)^((69719243072854 : ℝ)/100000000000000) ∧
          (r : ℝ) < (q : ℝ)^((349999 : ℝ)/500000)) := by
  obtain ⟨T, ok⟩ := target_strict u s v r m h g k
  refine ⟨T, ?_⟩
  intro N he hN
  obtain ⟨p,hp,lt,w⟩ := ok N he hN
  refine ⟨p,hp,lt,?_⟩
  rcases w with sum | ⟨r,q,hr,hq,ord,eq,h₁,h₂⟩
  · exact Or.inl sum
  · refine Or.inr ⟨r,q,hr,hq,ord,eq,?_,?_⟩
    · simpa only [Nat.cast_ofNat] using
        (d14_power r q 69719243072854 100000000000000 (by decide)).mpr h₁
    · simpa only [Nat.cast_ofNat] using
        (d14_power r q 349999 500000 (by decide)).mpr h₂


#print axioms trace
#print axioms target
#print axioms target_exact
#print axioms target_1697
#print axioms target_strict
#print axioms target_real
#check @target
#check @trace


end R9
end GoldbachBelowTwo.Hydra051.Independent
