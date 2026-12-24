import E01
import E02
import E03
import E04
import E05
import E06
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

open E02
variable {q : ℕ} [NeZero q]

theorem squared (g : R7.GRH) (q : ℕ) [NeZero q] : Independent.Square (E02.c q) := by
  apply E06.square_actual (Axis53.recover (Cut59.raw60 (Bridge75.standard
    (d14_grh_iff.mpr g)))) (E02.enum q)
  exact Eventually.of_forall fun t _ j => (E02.actual_pair q t (E02.enum q j)).1

theorem diagonal_all (s : Sieve) (g : R7.GRH) (L : Bare q) {h : ℕ} (hh : 0 < h) :
    FDiagonal L.F q h :=
  (E03.fDiagonal_iff g L.F q h hh).mpr ⟨L.rows.positive,E04.discrete s L hh⟩

theorem cont_printed (g : R7.GRH) (b : Bool) {n : ℕ} (hn : 0 < n) :
    ContEstimate (printed (E02.c q) (Review101.idx b n)) := by
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  obtain ⟨C,hC,H⟩ := E03.signed (q:=q) g b hn
  have e : squareCol (printed (E02.c q) (Review101.idx b n)) =ᵐ[plusMeasure]
      squareCol (col q 1 (Review101.idx b n)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    unfold squareCol
    rw [← Equiv.sum_comp (E02.enum q) (fun i => ‖col q 1 (Review101.idx b n) t i‖ ^ 2)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [E02.printed_eq_col q (E02.charts q).1 ht (idx_ne b hn)]
  refine ⟨C,hC,?_⟩
  intro V hV
  obtain ⟨hi,he⟩ := H V hV
  exact ⟨hi.congr (ae_restrict_of_ae e.symm),(integral_congr_ae (ae_restrict_of_ae e)).trans_le he⟩

theorem diagonals_all (s : Sieve) (g : R7.GRH) (L : Bare q) {h : ℕ} (hh : 0 < h) :
    Diagonals L.F h (printed (E02.c q) h)
      (fun j => printed (E02.c q) (Review101.idx true (j+1))) := by
  obtain ⟨a,b⟩ := E04.discrete s L hh
  exact ⟨L.rows.positive,a,b,cont_printed g false hh,fun j => cont_printed g true (Nat.succ_pos j)⟩

theorem printed_ii (q : ℕ) [NeZero q] {h n : ℤ} (hh : h ≠ 0) (hn : n ≠ 0) :
    FoldPairs.product (printed (E02.c q) h) (printed (E02.c q) n) =ᵐ[plusMeasure]
      (fun t => ∑' i : Both q, conj (col q 1 h t i) * col q 1 n t i) := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  let f := fun i : Both q => conj (col q 1 h t i) * col q 1 n t i
  refine Eq.trans ?_ ((E02.enum q).tsum_eq f)
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  rw [E02.printed_eq_col q (E02.charts q).1 ht hh, E02.printed_eq_col q (E02.charts q).1 ht hn]

#print axioms squared
#print axioms diagonal_all
#print axioms diagonals_all
#print axioms printed_ii
#print infinityCol
#print sameII

end R8
end GoldbachBelowTwo.Hydra051.Independent
