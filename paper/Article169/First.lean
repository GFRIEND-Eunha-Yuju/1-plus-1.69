import Article169.Joint

/-! An elementary bound for the first prime logarithmic moment. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
namespace Article169.Moment
open Finset Real

theorem log_divisors (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (i : ℕ) :
    ∑ p ∈ s, (if p ∣ i+1 then log p else 0) ≤ log (i+1:ℝ) := by
  rw [← sum_filter]
  let t := s.filter fun p => p ∣ i+1
  have ht : ∀ p ∈ t, Nat.Prime p := fun p h => hs p (mem_filter.mp h).1
  have hd : (∏ p ∈ t, p) ∣ i+1 :=
    (Q10.forall_dvd_iff_prod_dvd t (i+1) ht).mp fun _ h => (mem_filter.mp h).2
  have h0 : 0 < ∏ p ∈ t, p := prod_pos fun p h => (ht p h).pos
  have hp : ∀ p ∈ t, (p:ℝ) ≠ 0 := fun p h => by exact_mod_cast (ht p h).ne_zero
  rw [← log_prod hp,← Nat.cast_prod]
  exact log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos i) hd)

theorem floors (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ s, ((n/p : ℕ):ℝ) * log p ≤ (n:ℝ)*log n := by
  calc
    _ = ∑ p ∈ s, ∑ i ∈ range n, if p ∣ i+1 then log p else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]
    _ ≤ ∑ _i ∈ range n, log n := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => (log_divisors s hs i).trans ?_
      exact log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi))
    _ = _ := by simp

theorem first {n : ℕ} (hn : 1 ≤ n) (s : Finset ℕ) (hs : s ⊆ n.primesLE) :
    ∑ p ∈ s, log p / (p+1) ≤ log n + log 4 := by
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ h => (Nat.mem_primesLE.mp (hs h)).2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : ∑ p ∈ s, log p ≤ log 4 * n := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x hn'.le)
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_le_sum_of_subset_of_nonneg hs fun p h _ =>
      log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_le)
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_sum]
  have hu : (∑ p ∈ s, (n:ℝ) * (log p / (p+1))) ≤
      ∑ p ∈ s, (((n/p : ℕ):ℝ)*log p + log p) := by
    apply sum_le_sum
    intro p h
    have hp0 : (0:ℝ) < p := by exact_mod_cast (hp p h).pos
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast (hp p h).one_le)
    have hh : (n:ℝ) < (((n/p : ℕ):ℝ)+1)*p := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (hp p h).pos).mp (Nat.lt_succ_self (n / p))
    rw [← mul_div_assoc, mul_comm (n:ℝ), mul_div_assoc]
    rw [← add_one_mul, mul_comm _ (log _)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (by nlinarith)) hl
  rw [sum_add_distrib] at hu
  linarith only [hu, floors s hp n, ht]
end Article169.Moment
