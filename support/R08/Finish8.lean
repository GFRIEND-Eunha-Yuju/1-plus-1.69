import PageII8
import E18
import Direct7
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
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

/-- The two old interfaces do not demand a single basis for different h. -/
def GivenH : Prop := ∀ (q : ℕ) [NeZero q], 1 < q → ∀ h : ℕ, 0 < h →
  ∃ (A : R7.Level q) (J : Incident q), SamePage.values A J h

theorem given_iff (u : Topa24) (g : R7.GRH) : GivenH ↔ E20.Residual := by
  constructor
  · intro w q hq _ pos h hh
    obtain ⟨A,J,p⟩ := w q pos h hh
    exact ⟨A, (SamePage.exact_at u g A J hh).mp p⟩
  · intro w q hq pos h hh
    let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
    let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
    obtain ⟨A,p⟩ := w q pos h hh
    exact ⟨A,A.J,(SamePage.exact_at u g A A.J hh).mpr p⟩

theorem data (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH) (w : GivenH) :
    T17Data ∧ F07Data :=
  E20.both u v s g ((given_iff u g).mp w)

theorem via_data (u : Topa24) (v : Page.One) (s : Sieve) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : R7.GRH) (k : P26) (w : GivenH) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨a,b⟩ := data u v s g w
  obtain ⟨l39,l38,m28,h28,_⟩ := aux_bounds s r m h k (NoGap.concrete u v s g)
  exact Cut59.journals_b170 (estimate24 u) a b l39 l38 m28 h28 (d14_grh_iff.mpr g)
    (B6.laplacian_iff_gap.mp (Sources.gap_from_rows m (R7.get_gap (specialize k))))

theorem target_1697 (u : Topa24) (v : Page.One) (s : Sieve) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : R7.GRH) (k : P26) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ) - 1) N := by
  obtain ⟨T,t⟩ := target_exact u v s r m h g k
  exact ⟨T, fun N e a => (t N e a).1⟩

theorem target_strict (u : Topa24) (v : Page.One) (s : Sieve) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : R7.GRH) (k : P26) : StrictPair.pairs := by
  obtain ⟨T,t⟩ := target_exact u v s r m h g k
  refine ⟨T,?_⟩
  intro N e a
  obtain ⟨p,hp,lt,w⟩ := (t N e a).2
  refine ⟨p,hp,lt,?_⟩
  rcases w with sum | ⟨r,q,hr,hq,ord,eq,rq⟩
  · exact Or.inl sum
  · exact Or.inr ⟨r,q,hr,hq,ord,eq,rq,StrictPair.descend hq rq⟩

theorem target_real (u : Topa24) (v : Page.One) (s : Sieve) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : R7.GRH) (k : P26) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, p.Prime ∧ p < N ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N = p + r*q ∧
          (r : ℝ) < (q : ℝ)^((69719243072854 : ℝ)/100000000000000) ∧
          (r : ℝ) < (q : ℝ)^((349999 : ℝ)/500000)) := by
  obtain ⟨T, ok⟩ := target_strict u v s r m h g k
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

#print axioms data
#print axioms via_data
#print axioms target_1697
#print axioms target_strict
#print axioms target_real
#check @data
#check @via_data


end R8
end GoldbachBelowTwo.Hydra051.Independent
