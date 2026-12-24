import Print10
import Uniform10
import G14
import G15
import G16
import G17
import G20
import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Journal
open R8
variable (D : Original.Bases)

theorem trace (u : Kernels) (s : G17.Hol128 D ∧ G17.Maass129 D)
    (v : Kuz.Restricted D) : Concrete23 :=
  Kuz.concrete D (kernels.mp u) ((G17.diBound_iff D).mpr s) v

theorem six (s : G17.Hol128 D ∧ G17.Maass129 D)
    (r : G14.First D ∧ G14.Third D)
    (m : G15.BHM215 D) (h : G16.Hol D)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64)
    (mix : Concrete23) :
    Projection.Lemma39 ∧ Projection.Lemma38 ∧ MichelRaw72 ∧ BHMRaw72 ∧ ParameterBound :=
  R8.aux_bounds (Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr s)))
    (Original.point D ((G14.point_iff D).mp r))
    (Original.maass D ((G15.bhm215_iff D).mp m))
    (Original.hol D ((G16.hol_iff D).mp h))
    (Original.gap D ((G20.gap_iff_abs_im D).mpr k)) mix

theorem target (u : Kernels) (s : G17.Hol128 D ∧ G17.Maass129 D)
    (v : Kuz.Restricted D) (r : G14.First D ∧ G14.Third D)
    (m : G15.BHM215 D) (h : G16.Hol D) (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have mix := trace D u s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := six D s r m h k mix
  exact Cut59.mixed23_b170 (estimate24 (kernels.mp u)) (exact_residual.mpr mix)
    l39 l38 m28 h28 (d14_grh_iff.mpr g) ks

theorem target_exact (u : Kernels) (s : G17.Hol128 D ∧ G17.Maass129 D)
    (v : Kuz.Restricted D) (r : G14.First D ∧ G14.Third D)
    (m : G15.BHM215 D) (h : G16.Hol D) (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have mix := trace D u s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := six D s r m h k mix
  exact Cut59.exact_mixed23 (estimate24 (kernels.mp u)) (exact_residual.mpr mix)
    l39 l38 m28 h28 (d14_grh_iff.mpr g) ks

theorem target_1697 (u : Kernels) (s : G17.Hol128 D ∧ G17.Maass129 D)
    (v : Kuz.Restricted D) (r : G14.First D ∧ G14.Third D)
    (m : G15.BHM215 D) (h : G16.Hol D) (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ) - 1) N := by
  obtain ⟨T,t⟩ := target_exact D u s v r m h g k
  exact ⟨T, fun N e a => (t N e a).1⟩

theorem target_strict (u : Kernels) (s : G17.Hol128 D ∧ G17.Maass129 D)
    (v : Kuz.Restricted D) (r : G14.First D ∧ G14.Third D)
    (m : G15.BHM215 D) (h : G16.Hol D) (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) : StrictPair.pairs := by
  obtain ⟨T,t⟩ := target_exact D u s v r m h g k
  refine ⟨T,?_⟩
  intro N e a
  obtain ⟨p,hp,lt,w⟩ := (t N e a).2
  refine ⟨p,hp,lt,?_⟩
  rcases w with sum | ⟨r,q,hr,hq,ord,eq,rq⟩
  · exact Or.inl sum
  · exact Or.inr ⟨r,q,hr,hq,ord,eq,rq,StrictPair.descend hq rq⟩

theorem target_real (u : Kernels) (s : G17.Hol128 D ∧ G17.Maass129 D)
    (v : Kuz.Restricted D) (r : G14.First D ∧ G14.Third D)
    (m : G15.BHM215 D) (h : G16.Hol D) (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, p.Prime ∧ p < N ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N = p + r*q ∧
          (r : ℝ) < (q : ℝ)^((69719243072854 : ℝ)/100000000000000) ∧
          (r : ℝ) < (q : ℝ)^((349999 : ℝ)/500000)) := by
  obtain ⟨T, ok⟩ := target_strict D u s v r m h g k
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
#print axioms six
#print axioms target
#print axioms target_exact
#print axioms target_1697
#print axioms target_strict
#print axioms target_real
#check @target
#check @target_real
end Journal
end R10
end GoldbachBelowTwo.Hydra051.Independent
