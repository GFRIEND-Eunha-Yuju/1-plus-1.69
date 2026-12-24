import JournalFinal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17

open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace Independent
open Review189 Review161 Cut59

/-- The standard incoming family on the whole real axis, read at infinity. -/
def rawF (q : ℕ) (d : ℤ) (t : ℝ) (i : Review205.Seeds q) : ℂ :=
  observe critical i 1 d t

private theorem sumBothF {A : Type} [AddCommMonoid A] {q : ℕ}
    [Fintype (Review205.Seeds q)] (f : Both q → A) :
    ∑ i, f i = (∑ i, f (i, false)) + ∑ i, f (i, true) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib]
  exact add_comm _ _

/-- Split the actual unordered sum before choosing any enumeration of the raw columns. -/
private theorem tsumBothF {q : ℕ} [NeZero q] (f : Both q → ℂ) :
    ∑' i, f i = (∑' i, f (i, false)) + ∑' i, f (i, true) := by
  let : Finite (Review205.Seeds q) := Review200.PrintedRaw.finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  rw [tsum_fintype, tsum_fintype, tsum_fintype, sumBothF]

/-- Both entries in each product use the same spectral parameter. -/
theorem product_rawF (q : ℕ) [NeZero q] [Fintype (Review205.Seeds q)] (d e : ℤ) (t : ℝ) :
    (∑' i, conj (col q 1 d t i) * col q 1 e t i) =
      product (rawF q d) (rawF q e) t + product (rawF q d) (rawF q e) (-t) := by
  rw [tsumBothF, tsum_fintype, tsum_fintype]
  rfl

/-- Opposite signs at infinity, with second frequency -(j+1). -/
theorem infinityCol_rawF (q : ℕ) [NeZero q] [Fintype (Review205.Seeds q)]
    (h j : ℕ) (t : ℝ) :
    infinityCol q h j t =
      product (rawF q h) (rawF q (Review101.idx true (j+1))) t +
      product (rawF q h) (rawF q (Review101.idx true (j+1))) (-t) :=
  product_rawF q h (Review101.idx true (j+1)) t

/-- Equal signs at infinity. -/
theorem sameII_rawF (q : ℕ) [NeZero q] [Fintype (Review205.Seeds q)]
    (h l : ℕ) (t : ℝ) :
    sameII q h l t =
      product (rawF q h) (rawF q l) t + product (rawF q h) (rawF q l) (-t) :=
  product_rawF q h l t

/-- The continuous square in FDiagonal, for either signed frequency. -/
theorem squareCol_rawF (q : ℕ) [Fintype (Review205.Seeds q)] (d : ℤ) (t : ℝ) :
    EKUnique.squareCol (col q 1 d) t =
      EKUnique.squareCol (rawF q d) t + EKUnique.squareCol (rawF q d) (-t) := by
  unfold EKUnique.squareCol
  rw [sumBothF]
  rfl

#print axioms rawF
#print axioms product_rawF
#print axioms infinityCol_rawF
#print axioms sameII_rawF
#print axioms squareCol_rawF
end GoldbachBelowTwo.Hydra051.Independent
