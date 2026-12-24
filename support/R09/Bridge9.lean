import InPrint9
import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest


namespace Original
variable (D : Bases)
theorem trace (u : Topa24) (s : diBound D) (v : Kuznetsov D) :
    Concrete23 :=
  R9.trace u (sieve D s) ((Paper.mixed_iff u _).mp
    (one D u (Spatial.restore (sieve D s)) v))

theorem transfer (u : Topa24) (s : diBound D) (v : Kuznetsov D)
    (r : Point D) (m : Maass D) (h : Hol D) (k : Gap D) :
    let w := Spatial.restore (sieve D s)
    Paper.Mixed w ∧ F01.Fixed w ∧ F02.Fixed w ∧ F03.Fixed w ∧ Paper.Gap w :=
  (Paper.five u (Spatial.restore (sieve D s))).mp ⟨one D u (Spatial.restore (sieve D s)) v, point D r, maass D m, hol D h, gap D k⟩

theorem target (u : Topa24) (s : diBound D) (v : Kuznetsov D)
    (r : Point D) (m : Maass D) (h : Hol D) (g : R7.GRH) (k : Gap D) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨v',r',m',h',k'⟩ := transfer D u s v r m h k
  exact R9.target u (sieve D s) v' r' m' h' g k'

theorem target_real (u : Topa24) (s : diBound D) (v : Kuznetsov D)
    (r : Point D) (m : Maass D) (h : Hol D) (g : R7.GRH) (k : Gap D) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, p.Prime ∧ p < N ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N = p + r*q ∧
          (r : ℝ) < (q : ℝ)^((69719243072854 : ℝ)/100000000000000) ∧
          (r : ℝ) < (q : ℝ)^((349999 : ℝ)/500000)) := by
  obtain ⟨v',r',m',h',k'⟩ := transfer D u s v r m h k
  exact R9.target_real u (sieve D s) v' r' m' h' g k'

theorem target_1697 (u : Topa24) (s : diBound D) (v : Kuznetsov D)
    (r : Point D) (m : Maass D) (h : Hol D) (g : R7.GRH) (k : Gap D) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ) - 1) N := by
  obtain ⟨v',r',m',h',k'⟩ := transfer D u s v r m h k
  exact R9.target_1697 u (sieve D s) v' r' m' h' g k'

#print axioms trace
#print axioms transfer
#print axioms target
#print axioms target_real
#print axioms target_1697
#check @target
#check @target_real
end Original

end R9
end GoldbachBelowTwo.Hydra051.Independent
