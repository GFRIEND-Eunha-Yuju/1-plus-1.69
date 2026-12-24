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

variable {m : ℕ}

/-- Duplicate every row, evaluating the copy tagged `true` at the opposite parameter. -/
def foldCoeff (ρ : Coeff m) : Coeff (Fintype.card (Fin m × Bool)) :=
  fun t j =>
    let p := (Fintype.equivFin (Fin m × Bool)).symm j
    ρ (if p.2 then -t else t) p.1

/-- The normalizing factor is even in the spectral parameter. -/
theorem printed_foldCoeff (ρ : Coeff m) (d : ℤ) (t : ℝ) (i : Fin m) (b : Bool) :
    printed (foldCoeff ρ) d t (Fintype.equivFin (Fin m × Bool) (i, b)) =
      printed ρ d (if b then -t else t) i := by
  simp only [printed, foldCoeff, Equiv.symm_apply_apply, fromW, measureFactor]
  cases b
  · rfl
  · simp only [↓reduceIte, mul_neg, Real.cosh_neg]

private theorem sum_signedRows {A : Type} [AddCommMonoid A]
    (f : Fin (Fintype.card (Fin m × Bool)) → A) :
    ∑ j, f j =
      (∑ i : Fin m, f (Fintype.equivFin (Fin m × Bool) (i, false))) +
      (∑ i : Fin m, f (Fintype.equivFin (Fin m × Bool) (i, true))) := by
  rw [← Equiv.sum_comp (Fintype.equivFin (Fin m × Bool)) f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib]
  exact add_comm _ _

/-- A matched pair of rows contributes once per sign, with no mixed terms. -/
theorem product_foldCoeff (ρ : Coeff m) (h d : ℤ) (t : ℝ) :
    product (printed (foldCoeff ρ) h) (printed (foldCoeff ρ) d) t =
      product (printed ρ h) (printed ρ d) t +
      product (printed ρ h) (printed ρ d) (-t) := by
  unfold product
  rw [sum_signedRows (m := m)]
  simp only [printed_foldCoeff, Bool.false_eq_true, ↓reduceIte]

/-- The squared column norm counts both copies, including at the fixed point zero. -/
theorem squareCol_foldCoeff (ρ : Coeff m) (d : ℤ) (t : ℝ) :
    EKUnique.squareCol (printed (foldCoeff ρ) d) t =
      EKUnique.squareCol (printed ρ d) t + EKUnique.squareCol (printed ρ d) (-t) := by
  unfold EKUnique.squareCol
  rw [sum_signedRows (m := m)]
  simp only [printed_foldCoeff, Bool.false_eq_true, ↓reduceIte]

end Independent
end GoldbachBelowTwo.Hydra051
