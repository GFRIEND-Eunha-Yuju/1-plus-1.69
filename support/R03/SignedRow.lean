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

variable {m q : ℕ} {t : ℝ} {w : ℍ → ℂ} {ρ : ℤ → ℂ}

/-- The integrands agree pointwise, including at zero spectral parameter. -/
theorem Wzero_neg (t y : ℝ) (n : ℕ) : Wzero (-t) y n = Wzero t y n := by
  simp only [Wzero, besselK, Complex.ofReal_neg, mul_neg, neg_mul, Complex.cosh_neg]

/-- Keep the very same Fourier series and swap the two constant-wave coefficients. -/
theorem Fourier.neg (h : Fourier t w ρ) : Fourier (-t) w ρ := by
  obtain ⟨A, p, r, hs, hW, h0⟩ := h
  refine ⟨A, r, p, hs, ?_, ?_⟩
  · intro y hy d hd
    rw [Wzero_neg]
    exact hW y hy d hd
  · intro y hy
    rw [h0 y hy]
    simp only [dc, Complex.ofReal_neg, neg_mul, sub_eq_add_neg, neg_neg]
    exact add_comm _ _

/-- Each source contributes its row at t (false) and its row at -t (true). -/
def foldFamily (X : Family m) : Family (Fintype.card (Fin m × Bool)) :=
  fun t j ↦
    let s := (Fintype.equivFin (Fin m × Bool)).symm j
    X (if s.2 then -t else t) s.1

/-- Raw Whittaker coefficients in the same order, with no change of Fourier frequency. -/
def rhoPair (c : Coeff m) : Coeff (Fintype.card (Fin m × Bool)) :=
  fun t j ↦
    let s := (Fintype.equivFin (Fin m × Bool)).symm j
    c (if s.2 then -t else t) s.1

variable {X : Family m} {a : SL2R} {c : Coeff m}

/-- Every chart survives the folding, for all real parameters, including zero. -/
theorem AtChart.fold (h : AtChart X a c) : AtChart (foldFamily X) a (rhoPair c) := by
  intro t j
  obtain ⟨⟨i, b⟩, rfl⟩ := (Fintype.equivFin (Fin m × Bool)).surjective j
  cases b
  · simpa [foldFamily, rhoPair] using h t i
  · simpa [foldFamily, rhoPair] using (h (-t) i).neg

/-- Negation preserves Lebesgue measure, so both row choices are smooth off one null set. -/
theorem smoothRow_fold (h : ∀ᵐ t : ℝ, ∀ i, SmoothRow q (X t i)) :
    ∀ᵐ t : ℝ, ∀ j, SmoothRow q (foldFamily X t j) := by
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h
  filter_upwards [h, hn] with t hp hm j
  obtain ⟨⟨i, b⟩, rfl⟩ := (Fintype.equivFin (Fin m × Bool)).surjective j
  cases b
  · simpa [foldFamily] using hp i
  · simpa [foldFamily] using hm i

/-- Positive-axis input for T17Data, allowing the original rows to omit t = 0. -/
theorem smoothRow_fold_pos (h : ∀ᵐ t : ℝ, t ≠ 0 → ∀ i, SmoothRow q (X t i)) :
    ∀ᵐ t : ℝ, 0 < t → ∀ j, SmoothRow q (foldFamily X t j) := by
  have hs : ∀ᵐ t : ℝ, ∀ i, SmoothRow q (X t i) := by
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [h, hne0] with t ht hne
    exact ht hne
  filter_upwards [smoothRow_fold hs] with t ht _
  exact ht

#print axioms Wzero_neg
#print axioms Fourier.neg
#print axioms foldFamily
#print axioms rhoPair
#print axioms AtChart.fold
#print axioms smoothRow_fold
#print axioms smoothRow_fold_pos
end Independent
end GoldbachBelowTwo.Hydra051
