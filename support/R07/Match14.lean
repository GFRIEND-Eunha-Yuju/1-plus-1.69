import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo Audit217

-- Li and Liu, (1.6), without an order hypothesis on the factors.
theorem d14_source {b : ℝ} (h₀ : 0 ≤ b) (h₁ : b < 1) (N : ℕ) :
    LiLiu b N ↔ ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ (r : ℝ) ≤ (q : ℝ)^b := by
  rw [unit_iff h₀]
  constructor
  · rintro ⟨p,r,q,hp,hr,hq,_,eq,h⟩
    exact ⟨p,r,q,hp,hr,hq,eq,h⟩
  · rintro ⟨p,r,q,hp,hr,hq,eq,h⟩
    exact ⟨p,r,q,hp,hr,hq,(smaller_strict h₁ hq h).le,eq,h⟩

theorem d14_pairs_iff : StrictPair.pairs ↔
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ)-1) N := by
  have h (N : ℕ) : LiLiu ((1.69719243072854 : ℝ)-1) N ↔
      SharpIntegerLiLiu 69719243072854 100000000000000 N := by
    rw [show (1.69719243072854 : ℝ)-1 =
      ((69719243072854 : ℕ) : ℝ) / ((100000000000000 : ℕ) : ℝ) by norm_num]
    exact (integer_endpoint_rat _ _ (by decide) N).trans (sharp_integer_iff _ _ (by decide) N)
  constructor
  · rintro ⟨T,ok⟩
    refine ⟨T, fun N he hn => (h N).mpr ?_⟩
    obtain ⟨p,hp,lt,w⟩ := ok N he hn
    refine ⟨p,hp,lt,?_⟩
    rcases w with sum | ⟨r,q,hr,hq,ord,eq,h₁,_⟩
    · exact .inl sum
    · exact .inr ⟨r,q,hr,hq,ord,eq,h₁⟩
  · rintro ⟨T,ok⟩
    refine ⟨T, ?_⟩
    intro N he hn
    obtain ⟨p,hp,lt,w⟩ := (h N).mp (ok N he hn)
    refine ⟨p,hp,lt,?_⟩
    rcases w with sum | ⟨r,q,hr,hq,ord,eq,h₁⟩
    · exact .inl sum
    · exact .inr ⟨r,q,hr,hq,ord,eq,h₁,StrictPair.descend hq h₁⟩

theorem d14_two (b : ℝ) : ¬ LiLiu b 2 := by
  rintro ⟨p,hp,lt,_⟩
  exact (not_lt_of_ge hp.two_le) lt

#print axioms d14_source
#print axioms d14_pairs_iff
#print axioms d14_two
#print axioms Audit217.standard_iff_halfplane
end R7
end GoldbachBelowTwo.Hydra051.Independent
