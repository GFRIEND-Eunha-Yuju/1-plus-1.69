import Common10
import G19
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


namespace Local
open R8
theorem from_separate (u : Topa24) (v : Page.One) (s : Sieve)
    (p : R8.GivenH) : R8.II := by
  intro q hq h hh
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  have ex : ∃ A : R7.Level q, SameAt q A h := by
    by_cases he : q = 1
    · subst q
      let A := R7.fixed (classical_large (unpack s)) 1
      exact ⟨A,E20.one_from_mixed A hh fun b _ hn _ hf => Local.on_pair u v s A.toPair b hh hn hf⟩
    · obtain ⟨A,J,w⟩ := p q (by have := NeZero.pos q; omega) h hh
      exact ⟨A,(G13.exact_at u A J hh).mp w⟩
  obtain ⟨A,ha⟩ := ex
  obtain ⟨mi,pl⟩ := Local.axes u s A hh ha
  exact ⟨A,neg_axis mi (fun j ↦ Eventually.of_forall (infinityCol_rawF q h j)),
    pos_axis pl (fun l _ ↦ Eventually.of_forall (sameII_rawF q h l))⟩

theorem forum_separate (s : Sieve) (p : II) : F07Data := by
  intro q hq h hh
  obtain ⟨A,a,b⟩ := p q h hh
  let D := A.toPair
  exact ⟨D.F,D.K,D.base,D.ei,D.ew,D.hol,E01.classicalRows q,
    G19.diagonal_all s A.S hh,a,b⟩

theorem separate_data (u : Topa24) (v : Page.One) (s : Sieve)
    (p : R8.GivenH) : T17Data ∧ F07Data :=
  by
    have rows := from_separate u v s p
    refine ⟨?_,forum_separate s rows⟩
    intro q hq b f hf h n hh hn
    obtain ⟨A,mi,pl⟩ := rows q h hh
    let D := A.toPair
    have cross := Local.on_pair u v s D b hh hn hf
    refine ⟨D.F,D.K,D.base.discrete,_,E02.U q,E02.c q,E02.d q,D.ei,D.ew,
      fun i ↦ ⟨_,D.base.cusp i⟩,?_,(E02.charts q).1,(E02.charts q).2,G19.squared q,
      G19.diagonals_all s A.S hh,negative_on_chart A.S hh mi,
      fun _ ↦ ⟨fun w i ↦ (D.hol w).cusp i,positive_on_chart A.S A.H hh pl⟩,
      E05.across_fixed (spatial_constructed q) cross (E02.enum q) EventuallyEq.rfl
        (E02.charts q).1 (E02.charts q).2 hh hn⟩
    filter_upwards [E01.smooth_actual q] with t ht hp j
    exact (ht hp (E02.enum q j)).1


#print axioms separate_data
#check @separate_data
end Local
end R10
end GoldbachBelowTwo.Hydra051.Independent
