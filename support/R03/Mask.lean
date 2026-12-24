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

/-- On the shared exceptional set replace every row and both coefficient tables by zero. -/
theorem maskCharts {m : ℕ} (U : Family m) (c d : Coeff m) (W : SL2R)
    (h : ∀ᵐ t : ℝ, ∀ i, Fourier t (fun z => U t i ((1 : SL2R) • z)) (c t i) ∧
      Fourier t (fun z => U t i (W • z)) (d t i)) :
    ∃ (U' : Family m) (c' d' : Coeff m), AtChart U' 1 c' ∧ AtChart U' W d' ∧
      U' =ᵐ[volume] U ∧ c' =ᵐ[volume] c ∧ d' =ᵐ[volume] d := by
  have hz (t : ℝ) : Fourier t (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨fun _ _ ↦ 0, 0, 0, ?_, ?_, ?_⟩
    · intro v
      simp only [zero_mul]
      exact hasSum_zero
    · intro y _ k _
      rw [zero_mul]
    · intro y _
      simp [dc]
  let good : ℝ → Prop := fun t ↦ ∀ i,
    Fourier t (fun z ↦ U t i ((1 : SL2R) • z)) (c t i) ∧
    Fourier t (fun z ↦ U t i (W • z)) (d t i)
  have hg : ∀ᵐ t : ℝ, good t := h
  let U' : Family m := fun t ↦ if good t then U t else 0
  let c' : Coeff m := fun t ↦ if good t then c t else 0
  let d' : Coeff m := fun t ↦ if good t then d t else 0
  have hall (t : ℝ) (i : Fin m) :
      Fourier t (fun z ↦ U' t i ((1 : SL2R) • z)) (c' t i) ∧
      Fourier t (fun z ↦ U' t i (W • z)) (d' t i) := by
    by_cases ht : good t
    · simpa only [U', c', d', ite_eq_left ht] using ht i
    · simp only [U', c', d', ite_eq_right ht]
      exact ⟨hz t, hz t⟩
  refine ⟨U', c', d', fun t i ↦ (hall t i).1, fun t i ↦ (hall t i).2, ?_, ?_, ?_⟩
  all_goals
    filter_upwards [hg] with t ht
    exact ite_eq_left ht

#check maskCharts
#print axioms maskCharts
end Independent
end GoldbachBelowTwo.Hydra051
