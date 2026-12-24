import Join11
import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Prime
open R8 R10.Journal

theorem trace (u : Kernels) (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Moves.Local) : Concrete23 := by
  obtain ⟨D,ds⟩ := s
  have w := Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds))
  exact F06.concrete (kernels.mp u) (Kuz.Fiber.one (kernels.mp u) w (Moves.one v)) w

theorem target (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Moves.Local)
    (r : ∃ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∃ D : Original.Bases, G15.BHM215 D)
    (h : ∃ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have mix := trace u s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := R10.Journal.Free.six s r m h k mix
  exact Cut59.mixed23_b170 (estimate24 (kernels.mp u)) (exact_residual.mpr mix)
    l39 l38 m28 h28 (d14_grh_iff.mpr g) ks

theorem target_exact (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Moves.Local)
    (r : ∃ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∃ D : Original.Bases, G15.BHM215 D)
    (h : ∃ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have mix := trace u s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := R10.Journal.Free.six s r m h k mix
  exact Cut59.exact_mixed23 (estimate24 (kernels.mp u)) (exact_residual.mpr mix)
    l39 l38 m28 h28 (d14_grh_iff.mpr g) ks

theorem target_1697 (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Moves.Local)
    (r : ∃ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∃ D : Original.Bases, G15.BHM215 D)
    (h : ∃ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ) - 1) N := by
  obtain ⟨T,t⟩ := target_exact u s v r m h g k
  exact ⟨T, fun N e a => (t N e a).1⟩

theorem target_strict (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Moves.Local)
    (r : ∃ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∃ D : Original.Bases, G15.BHM215 D)
    (h : ∃ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) : StrictPair.pairs := by
  obtain ⟨T,t⟩ := target_exact u s v r m h g k
  refine ⟨T,?_⟩
  intro N e a
  obtain ⟨p,hp,lt,w⟩ := (t N e a).2
  refine ⟨p,hp,lt,?_⟩
  rcases w with sum | ⟨r,q,hr,hq,ord,eq,rq⟩
  · exact Or.inl sum
  · exact Or.inr ⟨r,q,hr,hq,ord,eq,rq,StrictPair.descend hq rq⟩

theorem target_real (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Moves.Local)
    (r : ∃ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∃ D : Original.Bases, G15.BHM215 D)
    (h : ∃ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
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




theorem reduce (u : Kernels) (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Moves.Witness) : Moves.Local := by
  obtain ⟨D,ds⟩ := s
  have w := Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds))
  exact Moves.local_of_actions (kernels.mp u) w v

theorem first_b170 (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Moves.Witness)
    (r : ∃ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∃ D : Original.Bases, G15.BHM215 D)
    (h : ∃ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  target u s (reduce u s v) r m h g k
theorem first_power (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Moves.Witness)
    (r : ∃ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∃ D : Original.Bases, G15.BHM215 D)
    (h : ∃ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) : StrictPair.pairs :=
  target_strict u s (reduce u s v) r m h g k
#print axioms trace
#print axioms target
#print axioms target_1697
#print axioms target_exact
#print axioms target_strict
#print axioms target_real
#print axioms first_b170
#print axioms first_power
#check @target
#check @target_real
#check @first_b170
end Prime
end R11
end GoldbachBelowTwo.Hydra051.Independent
