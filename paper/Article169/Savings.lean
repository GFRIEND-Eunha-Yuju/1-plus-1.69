import Article169.CoreFits
import Article169.F01
import Article169.F02
import Article169.F03
import Article169.F04
import Article169.F07
import Article169.F08

/-! Exact credit for deleting all multiple low labels. The only discrepancy
in the two balances is the cleaning error on the restricted prime pool. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2100000
open scoped Classical
namespace Article169.Savings
open Finset Thin Tables
variable {N : ℕ}

theorem angular (hn : threshold ≤ N) :
    Five.total N = cost N + ∑ p ∈ many N, max (W N (N-p)) 0 := by
  have hm : (Angle.live N).filter (fun p => ¬ smallCount N p ≤ 1) = many N := by
    ext p
    constructor
    · intro h
      obtain ⟨hp,hs⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨F01.live_subset_core N hp,by omega⟩
    intro hp
    exact mem_filter.mpr ⟨F05.many_live hn hp,by have := (mem_filter.mp hp).2; omega⟩
  rw [Five.total_eq,V17.total_eq hn,add_sub_cancel_right,
    ← sum_filter_add_sum_filter_not _ (fun p => smallCount N p ≤ 1),hm]
  refine congrArg (· + ∑ p ∈ many N, max (W N (N-p)) 0) ?_
  exact sum_congr rfl fun p hp =>
    max_eq_left (le_trans (by norm_num : (0:ℝ) ≤ 3.1698113) (F06.W_angles hp).1)

theorem credit (hn : threshold ≤ N) :
    Thin.main N - cost N =
    (∑ p ∈ core N, W N (N-p)) - Five.total N + gain N := by
  have hp : (∑ p ∈ many N, max (W N (N-p)) 0) =
      (∑ p ∈ many N, W N (N-p)) + gain N := by
    rw [gain, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases le_total (W N (N-p)) 0 with h | h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),add_neg_cancel]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
  rw [angular hn,F03.core_partition,hp]
  ring

theorem transfer (hn : threshold ≤ N) :
    |(Thin.main N - cost N) - (Cut.remainder N - Five.total N + gain N)| ≤
      2 * H N / 10^143 := by
  rw [credit hn,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,abs_sub_comm]
  exact F02.remainder_error_sharp hn

theorem gain_nonneg (N : ℕ) : 0 ≤ gain N :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem old_balance (hn : threshold ≤ N) :
    Cut.remainder N - Five.total N + gain N - 2*H N/10^143 ≤
      18 * (D b170 N:ℝ) := by
  linarith only [(abs_le.mp (transfer hn)).1,(CoreFits.interval hn).2]

theorem three (hn : threshold ≤ N) :
    cost N = term N 3 0 + term N 3 1 + term N 4 1 :=
  F07.cost_partition fun _ hp => F04.angles_cases hn hp

theorem cost_le (hn : threshold ≤ N) :
    cost N ≤ 18 * ((piece N 3 0).card:ℝ) + term N 3 1 +
      3.9622642 * (piece N 4 1).card := by
  rw [three hn,F07.term_3_0]
  exact add_le_add le_rfl (F08.term_le N)

theorem price_bounds (N : ℕ) :
    3.1698113 * ((few N).card:ℝ) ≤ Thin.main N ∧
    Thin.main N ≤ 18 * ((few N).card:ℝ) := by
  constructor
  · rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ hp => (F06.W_few hp).1
  · rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ hp => (F06.W_few hp).2

theorem cost_nonneg (N : ℕ) : 0 ≤ cost N :=
  sum_nonneg fun _ hp => (show (0:ℝ) ≤ 3.1698113 by norm_num).trans (F06.W_angles hp).1

end Article169.Savings
