import JournalFinal
import TopaAxis
import ArticleInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 125000
set_option maxHeartbeats 3200000

noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17

namespace GoldbachBelowTwo.Hydra051.Independent
open Review189 Review161 Cut59
open FoldPairs FoldPairs.EKBlock Review208
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

namespace R62Q12

/-- The direct existence input used by the T17 producer is TPaper. -/
def T17ExistenceInput : Prop := TPaper

/-- A TPaper witness produces T17Data. -/
theorem t17Data_of_tPaper (h : TPaper) : T17Data :=
  t17Data_of_axis h

/-- A TopaPublication witness first yields TPaper, then T17Data. -/
theorem tPaper_of_topaPublication (h : TopaPublication) : TPaper :=
  topa_moments h

theorem t17Data_of_topaPublication (h : TopaPublication) : T17Data :=
  t17Data_of_tPaper (tPaper_of_topaPublication h)

/-- These are the two checked producer interfaces retained in this audit. -/
theorem checked_producers :
    And (TPaper -> T17Data) (TopaPublication -> T17Data) :=
  And.intro t17Data_of_tPaper t17Data_of_topaPublication

/-- Exact remaining existence input for the direct producer chain. -/
theorem t17Data_of_exact_existence_input (h : T17ExistenceInput) : T17Data :=
  t17Data_of_tPaper h

#check @t17Data_of_axis
#check @topa_moments
#check @makeT
#print axioms t17Data_of_tPaper
#print axioms tPaper_of_topaPublication
#print axioms t17Data_of_topaPublication
#print axioms checked_producers
#print axioms t17Data_of_exact_existence_input

end R62Q12
end GoldbachBelowTwo.Hydra051.Independent
