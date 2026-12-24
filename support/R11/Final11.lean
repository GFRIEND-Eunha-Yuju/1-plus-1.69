import Spatial11
import Cover11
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

namespace Sampling
open R8 R10.Journal Moves
theorem trace (u : Kernels) (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Atoms) : Concrete23 := by
  obtain ⟨D,ds⟩ := s
  have w := Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds))
  exact F06.concrete (kernels.mp u) (Kuz.Fiber.one (kernels.mp u) w (Sampling.one (kernels.mp u) w v)) w

theorem target (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Atoms)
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
    (v : Atoms)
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
    (v : Atoms)
    (r : ∃ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∃ D : Original.Bases, G15.BHM215 D)
    (h : ∃ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ) - 1) N := by
  obtain ⟨T,t⟩ := target_exact u s v r m h g k
  exact ⟨T, fun N e a => (t N e a).1⟩

theorem target_strict (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Atoms)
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


def SpatialActions : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool), ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q),
    B2.AreaHol q H ∧ Pull.Operator C ∧ ContinuousAction J b ∧ (b = false → HolAction q H)

theorem via_actions (u : Topa24) (s : Sieve) (d : SpatialActions) : Recurrence := by
  intro q hq b X f hf
  obtain ⟨C,H,J,a,op,c,k⟩ := d q b
  exact ⟨C,H,J,a,Moves.actions u s a (Pull.matrix C op b) c k hf.2.1⟩

theorem via_initial (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Initial) (d : SpatialActions) : Moves.Local := by
  obtain ⟨D,ds⟩ := s
  have w := Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds))
  exact initial (kernels.mp u) w v (via_actions (kernels.mp u) w d)
theorem initial_b170 (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Initial) (d : SpatialActions)
    (r : ∃ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∃ D : Original.Bases, G15.BHM215 D)
    (h : ∃ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  exact Prime.target u s (via_initial u s v d) r m h g k

#print axioms target
#print axioms target_strict
#print axioms target_1697
#print axioms target_exact
#print axioms trace
#print axioms via_actions
#print axioms initial_b170
#check @target
#check @initial_b170
end Sampling
end R11
end GoldbachBelowTwo.Hydra051.Independent
