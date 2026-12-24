import Journal10
import Elliptic10
import Separate10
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
/-- Only an energy-domain realization is used as spectral input in this variant. -/
theorem energy_target (e : Energy.Embeddings) (u : Kernels)
    (s : ∀ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : ∀ D : Original.Bases, Kuz.Restricted D)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∀ (D : Original.Bases) (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨D⟩ := Energy.spectral e
  exact target D u (s D) (v D) (r D) (m D) (h D) g (k D)

theorem energy_strict (e : Energy.Embeddings) (u : Kernels)
    (s : ∀ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : ∀ D : Original.Bases, Kuz.Restricted D)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∀ (D : Original.Bases) (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, p.Prime ∧ p < N ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N = p + r*q ∧
          (r : ℝ) < (q : ℝ)^((69719243072854 : ℝ)/100000000000000) ∧
          (r : ℝ) < (q : ℝ)^((349999 : ℝ)/500000)) := by
  obtain ⟨D⟩ := Energy.spectral e
  exact target_real D u (s D) (v D) (r D) (m D) (h D) g (k D)

variable (D : Original.Bases)
theorem old_data (u : Kernels) (s : G17.Hol128 D ∧ G17.Maass129 D) (v : Kuz.Restricted D)
    (w : R8.GivenH) : T17Data ∧ F07Data := by
  have t := Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr s))
  exact Local.separate_data (kernels.mp u)
    (Original.one D (kernels.mp u) t ((Kuz.restricted_iff D).mp v)) t w

theorem via_data (u : Kernels) (s : G17.Hol128 D ∧ G17.Maass129 D)
    (v : Kuz.Restricted D) (r : G14.First D ∧ G14.Third D)
    (m : G15.BHM215 D) (h : G16.Hol D) (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) (w : R8.GivenH) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨a,b⟩ := old_data D u s v w
  obtain ⟨l39,l38,m28,h28,_⟩ := six D s r m h k (trace D u s v)
  exact Cut59.journals_b170 (estimate24 (kernels.mp u)) a b l39 l38 m28 h28 (d14_grh_iff.mpr g)
    (B6.laplacian_iff_gap.mp (Sources.gap_from_rows
      (Original.maass D ((G15.bhm215_iff D).mp m))
      (R7.get_gap (specialize (Original.gap D ((G20.gap_iff_abs_im D).mpr k))))))

#print axioms energy_target
#print axioms energy_strict
#print axioms old_data
#print axioms via_data
#check @energy_target
#check @old_data
end Journal
end R10
end GoldbachBelowTwo.Hydra051.Independent
