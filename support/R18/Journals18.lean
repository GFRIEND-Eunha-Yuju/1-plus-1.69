import Basis18
import Anchor17
import Printed17
import Final17
import Pinned16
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
namespace R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace Journals
open ClassicalTrace

/-- DI (1.28),(1.29) on a single chart, for supported dyadic arrays. -/
abbrev LargeSieve := ∀ D : Original.Bases, Rotate.Infinity D
/-- BHM (2.5), all square root conventions allowed. -/
def Gap : Prop :=
  ∀ (D : Original.Bases) (q : ℕ) [NeZero q] (i : ℕ) (t : ℂ),
    1/4 + t^2 = ((D q).ev i : ℂ) → |t.im| ≤ (7:ℝ)/64

theorem sieve_iff : LargeSieve ↔ Anchor.DI :=
  ⟨fun s D => (Rotate.theorem2 D).mpr (s D),fun s D => (Rotate.theorem2 D).mp (s D)⟩

theorem gap_iff (z : Spatial.SpectralBases) : Gap ↔ eigenvalues := by
  constructor
  · intro k
    obtain ⟨D⟩ := Original.bases_iff.mpr z
    exact (M17.ks D).mp fun q _ i => k D q i _ (G20.row_eig D q i)
  intro k D q hq i t e
  have u := (M17.ks D).mpr k q i
  have hsq : t^2 = (D.atQ q).S.t i ^ 2 :=
    add_left_cancel (e.trans (G20.row_eig D q i).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with a|a
  · rwa [a]
  · rwa [a, Complex.neg_im, abs_neg]

theorem trace (s : LargeSieve) (v : ClassicalTrace.AtChart true) : Concrete23 :=
  ClassicalTrace.trace (sieve_iff.mp s) v

theorem data (s : LargeSieve) (v : ClassicalTrace.AtChart true) (a : ClassicalTrace.AtChart false) :
    T17Data ∧ F07Data :=
  ClassicalTrace.data (sieve_iff.mp s) v a

theorem iff_published :
    original ↔ LargeSieve ∧ (ClassicalTrace.AtChart true ∧ ClassicalTrace.AtChart false) ∧
      (∀ D : Original.Bases, G14.First D ∧ G14.Third D) ∧
      (∀ D : Original.Bases, G15.BHM215 D) ∧
      (∀ D : Original.Bases, G16.Hol D) ∧ Gap := by
  rw [Papers.iff_uniform]
  constructor
  · rintro ⟨s,v,r,m,h,k⟩
    have a := (ClassicalTrace.iff_both s).mpr v
    exact ⟨sieve_iff.mpr s,a,r,m,h,(gap_iff (bases a.1)).mpr k⟩
  rintro ⟨s,v,r,m,h,k⟩
  exact ⟨sieve_iff.mp s,(ClassicalTrace.iff_both (sieve_iff.mp s)).mp v,r,m,h,(gap_iff (ClassicalTrace.bases v.1)).mp k⟩

theorem estimates
    (s : LargeSieve) (v : ClassicalTrace.AtChart true)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D)
    (k : Gap) (mix : Concrete23) :
    Projection.Lemma39 ∧ Projection.Lemma38 ∧ MichelRaw72 ∧ BHMRaw72 ∧ ParameterBound := by
  obtain ⟨D⟩ := Original.bases_iff.mpr (ClassicalTrace.bases v)
  obtain ⟨r',m',h'⟩ := (Ranges.iff_all D (s D)).mp ⟨r D,m D,h D⟩
  exact Numeric.six D (s D) r' m' h' ((gap_iff (ClassicalTrace.bases v)).mp k) mix

#print axioms sieve_iff
#print axioms gap_iff
#print axioms trace
#print axioms data
#print axioms estimates
#print axioms iff_published

theorem target
    (s : LargeSieve)
    (v : ClassicalTrace.AtChart true)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have mix := trace s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := estimates s v r m h k mix
  exact Cut59.mixed23_b170 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (d14_grh_iff.mpr g) ks

theorem target_exact
    (s : LargeSieve)
    (v : ClassicalTrace.AtChart true)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have mix := trace s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := estimates s v r m h k mix
  exact Cut59.exact_mixed23 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (d14_grh_iff.mpr g) ks

theorem target_1697
    (s : LargeSieve)
    (v : ClassicalTrace.AtChart true)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ) - 1) N := by
  obtain ⟨T,t⟩ := target_exact s v r m h g k
  exact ⟨T, fun N e a => (t N e a).1⟩

theorem target_strict
    (s : LargeSieve)
    (v : ClassicalTrace.AtChart true)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : Gap) : StrictPair.pairs := by
  obtain ⟨T,t⟩ := target_exact s v r m h g k
  refine ⟨T,?_⟩
  intro N e a
  obtain ⟨p,hp,lt,w⟩ := (t N e a).2
  refine ⟨p,hp,lt,?_⟩
  rcases w with sum | ⟨r,q,hr,hq,ord,eq,rq⟩
  · exact Or.inl sum
  · exact Or.inr ⟨r,q,hr,hq,ord,eq,rq,StrictPair.descend hq rq⟩


theorem combined
    (s : LargeSieve)
    (v : ClassicalTrace.AtChart true) (a : ClassicalTrace.AtChart false)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : Gap) :
    T17Data ∧ F07Data ∧ Concrete23 ∧ (∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N) := by
  obtain ⟨a,d⟩ := data s v a
  exact ⟨a,d,trace s v,target s v r m h g k⟩

#print axioms combined
#print axioms target
#print axioms target_exact
#print axioms target_1697
#print axioms target_strict
end Journals
end R18
end GoldbachBelowTwo.Hydra051.Independent
