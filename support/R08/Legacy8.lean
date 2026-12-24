import Common8
import Target8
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

theorem old_trace (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH) (w : Same) : TwoRoot75.Trace :=
  Independent.trace (paired u v s g w).1 (paired u v s g w).2

/-- The older assembly now obtains its two tables from a single system. -/
theorem legacy (u : Topa24) (v : Page.One) (s : Sieve) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : R7.GRH) (k : P26) (w : Same) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨a,b⟩ := paired u v s g w
  obtain ⟨l39,l38,m28,h28,_⟩ := aux_bounds s r m h k (NoGap.concrete u v s g)
  have realGap : KSReal58.RealGap := B6.laplacian_iff_gap.mp
    (Sources.gap_from_rows m (R7.get_gap (specialize k)))
  exact Cut59.journals_b170 (estimate24 u) a b l39 l38 m28 h28 (d14_grh_iff.mpr g) realGap

#print axioms old_trace
#print axioms legacy
#check @paired
#check @legacy

end R8
end GoldbachBelowTwo.Hydra051.Independent
