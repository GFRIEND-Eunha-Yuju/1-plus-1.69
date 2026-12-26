import Article169.Thin

/-! Exact partitions of the signed weight by the list of low marks. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.F03
open Finset Tables Thin

/-- The core splits at two low marks, with the original sign on both parts. -/
theorem core_partition (N : ℕ) :
    (∑ p ∈ Thin.core N, W N (N-p)) = Thin.main N + ∑ p ∈ many N, W N (N-p) := by
  have hm : (Thin.core N).filter (fun p => ¬ smallCount N p ≤ 1) = many N := by
    refine filter_congr fun _ _ => ?_
    exact not_le
  rw [← hm]
  exact (sum_filter_add_sum_filter_not (Thin.core N) (fun p => smallCount N p ≤ 1)
    (fun p => W N (N-p))).symm

/-- Every member of the small class has either no mark or one mark below 16. -/
theorem few_partition (N : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ few N, f p) =
      (∑ p ∈ emptyCell N, f p) + ∑ i ∈ range 16, ∑ p ∈ cell N i, f p := by
  simp only [emptyCell, cell, sum_filter]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hlen : (V20.low N (N-p)).length ≤ 1 := (mem_filter.mp hp).2
  match h : V20.low N (N-p) with
  | [] => simp
  | [i] =>
    have hi : i ∈ V20.low N (N-p) := by simp [h]
    have hi' : i < 16 := of_decide_eq_true (List.mem_filter.mp hi).2
    simp [hi']
  | i :: j :: t => simp [h] at hlen

private theorem weight_few {N p : ℕ} (hp : p ∈ few N) :
    W N (N-p) = 18 + U04.correction N p := by
  have hr : rough N (N-p) := (mem_filter.mp (mem_filter.mp hp).1).2.1
  rw [W, ite_eq_left hr]
  exact U04.combined_eq N p

/-- Evaluate the empty and singleton cells using the signed ledger. -/
theorem main_cells (N : ℕ) :
    Thin.main N = 18 * ((emptyCell N).card : ℝ) +
      ∑ i ∈ range 16, (18 - V20.debit i) * ((cell N i).card : ℝ) := by
  rw [Thin.main, few_partition]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
  · calc
      _ = ∑ _p ∈ emptyCell N, (18 : ℝ) := by
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨hf, h⟩ := mem_filter.mp hp
        rw [weight_few hf, V20.correction_nil h, add_zero]
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  · calc
      _ = ∑ _p ∈ cell N i, (18 - V20.debit i) := by
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨hf, h⟩ := mem_filter.mp hp
        rw [weight_few hf, V20.correction_single h, sub_eq_add_neg]
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

end Article169.F03
