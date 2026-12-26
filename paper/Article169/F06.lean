import Article169.Thin

/-! Exact weights and the contribution of prime or semiprime complements
among survivors with at most one low mark. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.F06
open Finset Tables Thin

variable {N p i : ℕ}

/-- No low mark leaves the full weight. -/
theorem W_nil (hr : rough N (N - p)) (h : V20.low N (N - p) = []) :
    W N (N - p) = 18 := by
  rw [W, ite_eq_left hr]
  change Joint.combined N p = 18
  rw [U04.combined_eq, V20.correction_nil h, add_zero]

/-- A single low mark incurs exactly its tabulated debit. -/
theorem W_single (hr : rough N (N - p)) (h : V20.low N (N - p) = [i]) :
    W N (N - p) = 18 - V20.debit i := by
  rw [W, ite_eq_left hr]
  change Joint.combined N p = _
  rw [U04.combined_eq, V20.correction_single h, sub_eq_add_neg]

/-- The largest single debit leaves a positive weight. -/
theorem W_few (hp : p ∈ few N) : W N (N - p) ∈ Set.Icc 3.1698113 18 := by
  obtain ⟨hc, hl⟩ := mem_filter.mp hp
  have hr := (mem_filter.mp hc).2.1
  match h : V20.low N (N - p) with
  | [] => rw [W_nil hr h]; norm_num [Set.mem_Icc]
  | [i] =>
    rw [W_single hr h, Set.mem_Icc]
    obtain ⟨hlo, hhi⟩ := V20.debit_bounds i
    exact ⟨by linarith only [hhi], sub_le_self _ hlo⟩
  | _ :: _ :: _ => simp [smallCount, h] at hl

/-- A high complement is a product of two primes, hence cannot be live. -/
theorem mem_angles_iff : p ∈ angles N ↔ p ∈ few N ∧ ¬ Two (N - p) := by
  simp only [angles, Angle.live, few, core, mem_filter]
  constructor
  · rintro ⟨⟨hc, hr, hnt⟩, hl⟩
    refine ⟨⟨⟨hc, hr, ?_⟩, hl⟩, hnt⟩
    rintro ⟨r, q, hr', hq, hle, heq, _⟩
    exact hnt (Or.inr ⟨r, q, hr', hq, hle, heq⟩)
  · rintro ⟨⟨⟨hc, hr, _⟩, hl⟩, hnt⟩
    exact ⟨⟨hc, hr, hnt⟩, hl⟩

theorem W_angles (hp : p ∈ angles N) : W N (N - p) ∈ Set.Icc 3.1698113 18 :=
  W_few (mem_angles_iff.mp hp).1

theorem angles_eq (N : ℕ) : angles N = (few N).filter (fun p => ¬ Two (N - p)) := by
  ext p
  rw [mem_angles_iff, mem_filter]

/-- Subtracting the angular cost retains exactly the prime and semiprime complements. -/
theorem main_sub_cost_eq (N : ℕ) :
    Thin.main N - cost N = ∑ p ∈ (few N).filter (fun p => Two (N - p)), W N (N - p) := by
  rw [sub_eq_iff_eq_add, Thin.main, cost, angles_eq]
  exact (sum_filter_add_sum_filter_not (few N) (fun p => Two (N - p))
    (fun p => W N (N - p))).symm

theorem main_sub_cost_nonneg (N : ℕ) : 0 ≤ Thin.main N - cost N := by
  rw [main_sub_cost_eq]
  exact sum_nonneg fun _ hp => le_trans (by norm_num) (W_few (mem_filter.mp hp).1).1

theorem main_sub_cost_le (N : ℕ) :
    Thin.main N - cost N ≤ 18 * (((few N).filter (fun p => Two (N - p))).card : ℝ) := by
  rw [main_sub_cost_eq, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ hp => (W_few (mem_filter.mp hp).1).2

end Article169.F06
