import Bridge9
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

/-- The other specialization of the two-cusp formula. Level one is already covered. -/
def Identity : Prop := ∀ (q : ℕ) [NeZero q], 1 < q → ∀ h : ℕ, 0 < h →
  R8.SamePage.values (D.atQ q) (D.atQ q).J h

theorem common (u : Topa24) (s : diBound D) (v : Kuznetsov D) (g : R7.GRH) (w : Identity D) :
    Common23 :=
  R8.SamePage.joint u (one D u (Spatial.restore (sieve D s)) v) (Spatial.restore (sieve D s)) g
    (fun q _ hq => ⟨D.atQ q,(D.atQ q).J,w q hq⟩)

theorem data (u : Topa24) (s : diBound D) (v : Kuznetsov D) (g : R7.GRH) (w : Identity D) :
    T17Data ∧ F07Data :=
  R8.data u (one D u (Spatial.restore (sieve D s)) v) (Spatial.restore (sieve D s)) g
    (fun q _ hq h hh => ⟨D.atQ q,(D.atQ q).J,w q hq h hh⟩)

theorem by_data (u : Topa24) (s : diBound D) (v : Kuznetsov D)
    (r : Point D) (m : Maass D) (h : Hol D) (g : R7.GRH) (k : Gap D) (w : Identity D) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨a,b⟩ := data D u s v g w
  obtain ⟨l39,l38,m28,h28,_⟩ := R8.aux_bounds (Spatial.restore (sieve D s))
    (point D r) (maass D m) (hol D h) (gap D k) (trace D u s v)
  exact Cut59.journals_b170 (estimate24 u) a b l39 l38 m28 h28 (d14_grh_iff.mpr g)
    (B6.laplacian_iff_gap.mp (Sources.gap_from_rows (maass D m) (R7.get_gap (specialize (gap D k)))))

#print axioms common
#print axioms data
#print axioms by_data
#check @data
#check @by_data
end Original

end R9
end GoldbachBelowTwo.Hydra051.Independent
