import Primitive7
import Rotate7
import D19
import D14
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

open GoldbachBelowTwo

def GRH : Prop :=
  ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
    0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2

/-- Transfer the one-basis identity to every level with both columns
rotated together. The transfer itself does not use a zero hypothesis. -/
theorem journal_value (u : Topa24) (v : Page.One) (s : DI82) (k : First) : Value :=
  D19.one_value u (selected (classical_large s)) (gap (classical_large s) k) v

theorem journal_concrete (u : Topa24) (v : Page.One) (s : DI82) (g : GRH) (k : First) :
    Concrete23 := by
  let t := selected (classical_large s)
  have a := d14_grh_iff.mpr g
  have e := gap (classical_large s) k
  exact (paper_iff u t a e).mp (mixed_to_kuznetsov (Sources.to_mixed (one_to_source u t a e v)))

theorem journal_b170 (u : Topa24) (v : Page.One) (s : DI82) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : GRH) (k : First) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  peer_b170 u (journal_value u v s k) (classical_large s) (single_of_point r)
    (lower_of_maass (classical_large s) m) (upper_of_hol h) (d14_grh_iff.mpr g) k

theorem journal_strict (u : Topa24) (v : Page.One) (s : DI82) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : GRH) (k : First) :
    StrictPair.pairs :=
  peer_strict u (journal_value u v s k) (classical_large s) (single_of_point r)
    (lower_of_maass (classical_large s) m) (upper_of_hol h) (d14_grh_iff.mpr g) k

theorem journal_real (u : Topa24) (v : Page.One) (s : DI82) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : GRH) (k : First) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, p.Prime ∧ p < N ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N = p + r*q ∧
          (r : ℝ) < (q : ℝ)^((69719243072854 : ℝ)/100000000000000) ∧
          (r : ℝ) < (q : ℝ)^((349999 : ℝ)/500000)) := by
  obtain ⟨T, ok⟩ := journal_strict u v s r m h g k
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

#check @journal_concrete
#check @journal_b170
#check @journal_strict
#check @journal_real
#print axioms journal_value
#print axioms journal_concrete
#print axioms journal_b170
#print axioms journal_strict
#print axioms journal_real
#print Page.One
#print Topa24
#print DI82
#print Sources.Point
#print Sources.Maass
#print Sources.Hol
#print GRH
#print First
#print LiLiu
#print FactorOK
#print StrictPair.pairs

end R7
end GoldbachBelowTwo.Hydra051.Independent
