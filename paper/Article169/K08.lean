import Article169.Credit
import Article169.Selberg

/-! The logarithmic first moment and the initial segment of the ordinary sieve. -/

set_option autoImplicit false
open scoped Classical

namespace Article169.K08
open Finset Real Sift

/-- The two possible local numerators are both at most two, with no parity restriction. -/
theorem first (N : ℕ) {z : ℕ} (hz : 2 ≤ z) :
    ∑ p ∈ primes z, log p * Y15.a N p ≤ 4 * (log z + 2) := by
  have sub : primes z ⊆ z.primesLE := by
    intro p hp
    obtain ⟨h, hpr⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_range.mp h).le, hpr⟩
  have h4 : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 4 * ∑ p ∈ primes z, log p / (p + 1) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_le
      have hp0 := zero_lt_one.trans_le hp1
      have ha : Y15.a N p ≤ 4 / ((p : ℝ) + 1) := by
        rw [Y15.a, div_le_div_iff₀ hp0 (by positivity)]
        split <;> linarith only [hp1]
      refine (mul_le_mul_of_nonneg_left ha (log_nonneg hp1)).trans_eq ?_
      rw [← mul_div_assoc, mul_comm (log p) 4, mul_div_assoc]
    _ ≤ 4 * (log z + 2) := by
      exact mul_le_mul_of_nonneg_left
        ((Moment.first (by omega) _ sub).trans (add_le_add le_rfl h4)) (by norm_num)

/-- The strict prefix excludes the endpoint even when the hundredth root is integral. -/
theorem prefix_eq {N z : ℕ} (hn : threshold ≤ N) (hz : z = ⌈(N : ℝ) ^ (1/100 : ℝ)⌉₊) :
    (small N ordinary).filter (· < z) = (primes z).filter (fun q => ¬q ∣ N) := by
  subst z
  have hN : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N from above hn)
  have hpos := zero_lt_one.trans hN
  have hL := log_pos hN
  ext q
  simp only [small, primes, mem_filter, mem_range, Nat.lt_ceil]
  constructor
  · rintro ⟨⟨⟨_, hq⟩, _, hd⟩, hz⟩
    exact ⟨⟨hz, hq⟩, hd⟩
  · rintro ⟨⟨hz, hq⟩, hd⟩
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
    have hl := log_lt_log hq0 hz
    rw [log_rpow hpos] at hl
    have hlt : q < N := by
      exact_mod_cast (log_lt_log_iff hq0 hpos).mp (hl.trans (by linarith only [hL]))
    exact ⟨⟨⟨hlt, hq⟩, (div_lt_iff₀ hL).mpr
      (hl.trans (mul_lt_mul_of_pos_right (by norm_num [ordinary]) hL)), hd⟩, hz⟩

end Article169.K08
