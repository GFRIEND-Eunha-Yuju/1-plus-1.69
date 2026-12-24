import Final11
import Bridge11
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

namespace Bridge
open R8 R10.Journal
def AtInfinity : Prop :=
  ∀ (q : ℕ) [NeZero q] (h : ℕ), 0 < h →
    ∃ (A : R7.Level q) (J : Incident q), SamePage.values A J h

theorem same_rows (u : Topa24) (s : Sieve) (w : AtInfinity) : R8.II := by
  intro q hq h hh
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  obtain ⟨A,J,y⟩ := w q h hh
  obtain ⟨mi,pl⟩ := R10.Local.axes u s A hh ((G13.exact_at u A J hh).mp y)
  exact ⟨A,neg_axis mi (fun j => Eventually.of_forall (infinityCol_rawF q h j)),
    pos_axis pl (fun l _ => Eventually.of_forall (sameII_rawF q h l))⟩

theorem forum (u : Topa24) (s : Sieve) (w : AtInfinity) : F07Data :=
  R10.Local.forum_separate s (same_rows u s w)

theorem from_infinity (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (w : AtInfinity) : F07Data := by
  obtain ⟨D,ds⟩ := s
  exact forum (kernels.mp u) (Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds))) w

theorem both (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Sampling.Atoms) (w : AtInfinity) : T17Data ∧ F07Data :=
  let p := from_infinity u s w
  ⟨from_atoms u s v p,p⟩

theorem reduced (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Sampling.Atoms) (w : R8.GivenH) : T17Data ∧ F07Data := by
  have t := from_atoms u s v
  obtain ⟨D,ds⟩ := s
  have big := Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds))
  let pg := Kuz.Fiber.one (kernels.mp u) big (Sampling.one (kernels.mp u) big v)
  have p := R10.Local.forum_separate big (R10.Local.from_separate (kernels.mp u) pg big w)
  exact ⟨t p,p⟩

theorem via_forum (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Sampling.Atoms) (w : F07Data)
    (r : ∃ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∃ D : Original.Bases, G15.BHM215 D)
    (h : ∃ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have a := from_atoms u s v w
  have mix := Sampling.trace u s v
  obtain ⟨l39,l38,m28,h28,_⟩ := R10.Journal.Free.six s r m h k mix
  obtain ⟨D,dm⟩ := m
  obtain ⟨A,ak⟩ := k
  exact Cut59.journals_b170 (estimate24 (kernels.mp u)) a w l39 l38 m28 h28 (d14_grh_iff.mpr g)
    (B6.laplacian_iff_gap.mp (Sources.gap_from_rows
      (Original.maass D ((G15.bhm215_iff D).mp dm))
      (R7.get_gap (specialize (Original.gap A ((G20.gap_iff_abs_im A).mpr ak))))))
#print axioms same_rows
#print axioms forum
#print axioms from_infinity
#print axioms both
#print axioms reduced
#print axioms via_forum
end Bridge
end R11
end GoldbachBelowTwo.Hydra051.Independent
