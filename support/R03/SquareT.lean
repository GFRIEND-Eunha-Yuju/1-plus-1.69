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

/-- Undo the continuous-spectrum normalization on one positive-sign column. -/
theorem squareT_row {m : ℕ} (c : Coeff m) (k : ℕ) (t : ℝ) (i : Fin m) :
    ‖2 * (Real.sqrt k : ℂ) * c t i (Review101.idx false k)‖ ^ 2 =
      4 * Real.cosh (Real.pi * t) * ‖printed c k t i‖ ^ 2 := by
  have hm : measureFactor t ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (Real.cosh_pos _)).ne'
  have hrow : 2 * (Real.sqrt k : ℂ) * c t i (k : ℤ) =
      (2 * measureFactor t) * printed c k t i := by
    unfold printed fromW
    rw [Int.natAbs_natCast, mul_assoc, mul_assoc, mul_div_cancel₀ _ hm]
  have hw : ‖2 * measureFactor t‖ ^ 2 = 4 * Real.cosh (Real.pi * t) := by
    rw [norm_mul, mul_pow, Complex.norm_two, measureFactor,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Real.cosh_pos _).le]
    norm_num
  change ‖2 * (Real.sqrt k : ℂ) * c t i (k : ℤ)‖ ^ 2 = _
  rw [hrow, norm_mul, mul_pow, hw]

/-- Topacogullari, Acta Arith. 181 (2017), p. 154, (2.6), in folded windows,
implies the majorant required by RawWaves.Square. No rowwise growth is assumed. -/
theorem squareT {m : ℕ} (c : Coeff m)
    (h : ∀ B : ℕ, 1 ≤ B → ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      IntegrableOn (fun t ↦ ∑ i, ‖printed c k t i‖ ^ 2) (Ioc (0 : ℝ) B) ∧
      (∫ t in Ioc (0 : ℝ) B, ∑ i, ‖printed c k t i‖ ^ 2) ≤ C * (k : ℝ) ^ (1/2 : ℝ)) :
    Square c := by
  let F (k : ℕ) (t : ℝ) := ∑ i, ‖printed c k t i‖ ^ 2
  let w (t : ℝ) := 4 * Real.cosh (Real.pi * t)
  have hF (k : ℕ) (t : ℝ) : 0 ≤ F k t := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw (t : ℝ) : 0 ≤ w t := mul_nonneg (by norm_num) (Real.cosh_pos _).le
  refine ⟨fun k t ↦ w t * F k t, fun k t ↦ mul_nonneg (hw t) (hF k t), ?_, ?_⟩
  · intro B hB
    obtain ⟨C, hC⟩ := h B hB
    have hbound (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) B) : w t ≤ w B := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le ht.1.le),
          abs_of_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg B))]
      exact mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le
    refine ⟨w B * C, ?_⟩
    intro k
    by_cases hk : k = 0
    · subst k
      simp [F, printed, fromW]
    have hi : Integrable (F k) (volume.restrict (Ioc (0 : ℝ) B)) :=
      (hC k (Nat.pos_of_ne_zero hk)).1
    have wc : Continuous w := by unfold w; fun_prop
    have hd : IntegrableOn (fun t ↦ w t * F k t) (Ioc (0 : ℝ) B) := by
      apply hi.bdd_mul (c := w B) wc.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (hw t)]
      exact hbound t ht
    refine ⟨hd, ?_⟩
    calc
      _ ≤ ∫ t in Ioc (0 : ℝ) B, w B * F k t :=
        setIntegral_mono_on hd (hi.const_mul (w B)) measurableSet_Ioc
          fun t ht ↦ mul_le_mul_of_nonneg_right (hbound t ht) (hF k t)
      _ = w B * ∫ t in Ioc (0 : ℝ) B, F k t := integral_const_mul _ _
      _ ≤ w B * (C * (k : ℝ) ^ (1/2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hC k (Nat.pos_of_ne_zero hk)).2 (hw B)
      _ = _ := (mul_assoc _ _ _).symm
  · refine Eventually.of_forall fun t _ i k _ ↦ ?_
    rw [squareT_row]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j ↦ ‖printed c k t j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (hw t)

#print axioms squareT_row
#print axioms squareT
end GoldbachBelowTwo.Hydra051.Independent
