import Transfer8
import Pair8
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

/-- Only the same-cusp lines at infinity. The system may depend on h,
and the mixed lines are not hypotheses here. -/
def II : Prop := ∀ (q : ℕ) [NeZero q] (h : ℕ), 0 < h →
    ∃ A : R7.Level q, NegativeSeries A.S.F q h (infinityCol q h) ∧
      Plus A.S.F A.H q h (sameII q h)

theorem forum_of_ii (s : Sieve) (g : R7.GRH) (p : II) : F07Data := by
  intro q hq h hh
  obtain ⟨A,a,b⟩ := p q h hh
  let D := A.toPair
  exact ⟨D.F,D.K,D.base,D.ei,D.ew,D.hol,E01.classicalRows q,
    diagonal_all s g A.S hh,a,b⟩

theorem topa_of_ii (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH)
    (k : P26) (p : II) : T17Data := by
  intro q hq b f hf h n hh hn
  obtain ⟨A,minus,plus⟩ := p q h hh
  let D := A.toPair
  refine ⟨D.F,D.K,D.base.discrete,_,E02.U q,E02.c q,E02.d q,D.ei,D.ew,
    fun i => ⟨_,D.base.cusp i⟩,?_,(E02.charts q).1,(E02.charts q).2,squared g q,
    diagonals_all s g A.S hh,negative_on_chart A.S hh minus,
    fun _ => ⟨fun w i => (D.hol w).cusp i,positive_on_chart A.S A.H hh plus⟩,
    everywhere u v s g k D b hh hn hf⟩
  filter_upwards [E01.smooth_actual q] with t ht hp j
  exact (ht hp (E02.enum q j)).1

theorem both_of_ii (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH)
    (k : P26) (p : II) : T17Data ∧ F07Data :=
  ⟨topa_of_ii u v s g k p, forum_of_ii s g p⟩

#print axioms forum_of_ii
#print axioms topa_of_ii
#print axioms both_of_ii
#check @Independent.trace
#check @R6.Page.assemble
#check @R6.Sources.from_articles
#check @six_inputs
#check @Cut59.journals_b170

end R8
end GoldbachBelowTwo.Hydra051.Independent
