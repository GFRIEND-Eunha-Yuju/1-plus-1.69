import Article169.Credit

/-! A uniform bound for the reciprocal mass of the late sieve primes. -/

set_option autoImplicit false
namespace Article169.K07
open Finset Real Sift

variable {N : ℕ}

/-- The first logarithmic moment only needs primes up to the ordinary cutoff. -/
theorem late_mass_le (hn : threshold ≤ N) {s : Finset ℕ} (hs : s ⊆ small N ordinary)
    (hl : ∀ q ∈ s, (1 : ℝ) / 100 * log N ≤ log q) :
    ∑ q ∈ s, 1 / ((q : ℝ) - 1) ≤ 30 := by
  have ht := Sector.at_tower hn
  have hN : 0 < log N := by linarith only [ht]
  let n := ⌊exp (ordinary * log N)⌋₊
  have hn' : 1 ≤ n := Nat.floor_pos.mpr (one_le_exp (by unfold ordinary; positivity))
  have hlog : log n ≤ ordinary * log N := by
    simpa only [log_exp] using log_le_log (show (0 : ℝ) < n by exact_mod_cast hn')
      (Nat.floor_le (exp_pos (ordinary * log N)).le)
  have sub : s ⊆ n.primesLE := by
    intro q hq
    have hp := is_prime N ordinary q (hs hq)
    have hq' : (0 : ℝ) < q := by exact_mod_cast hp.pos
    have hu := (div_lt_iff₀ hN).mp (mem_filter.mp (hs hq)).2.1
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((log_lt_iff_lt_exp hq').mp hu).le, hp⟩
  apply le_of_mul_le_mul_left _ (show 0 < (1 : ℝ) / 100 * log N by positivity)
  calc
    _ ≤ 3 * ∑ q ∈ s, log q / ((q : ℝ) + 1) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun q hq ↦ ?_
      have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (is_prime N ordinary q (hs hq)).two_le
      have hd : 0 < (q : ℝ) - 1 := by linarith only [h2]
      have hc : 1 / ((q : ℝ) - 1) ≤ 3 / ((q : ℝ) + 1) := by
        rw [div_le_div_iff₀ hd (by positivity)]
        linarith only [h2]
      refine (mul_le_mul (hl q hq) hc (by positivity)
        (log_nonneg (by linarith only [h2]))).trans_eq ?_
      ring
    _ ≤ 3 * (log n + log 4) := mul_le_mul_of_nonneg_left (Moment.first hn' s sub) (by norm_num)
    _ ≤ _ := by
      unfold ordinary at hlog
      linarith only [ht, hlog, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- Inclusive lower cutoff for a natural threshold. -/
theorem late_sum (hn : threshold ≤ N) {z : ℕ} (hz : 2 ≤ z)
    (hlog : (1 : ℝ) / 100 * log N ≤ log z) :
    (∑ q ∈ small N ordinary with z ≤ q, 1 / ((q : ℝ) - 1)) ≤ 30 := by
  refine late_mass_le hn (filter_subset _ _) fun q hq ↦ ?_
  exact hlog.trans (log_le_log (by exact_mod_cast (show 0 < z by omega))
    (Nat.cast_le.mpr (mem_filter.mp hq).2))

/-- Inclusive lower cutoff without rounding a real threshold. -/
theorem late_sum_real (hn : threshold ≤ N) {z : ℝ} (hz : 2 ≤ z)
    (hlog : (1 : ℝ) / 100 * log N ≤ log z) :
    (∑ q ∈ (small N ordinary).filter (fun q : ℕ ↦ z ≤ (q : ℝ)),
      1 / ((q : ℝ) - 1)) ≤ 30 := by
  refine late_mass_le hn (filter_subset _ _) fun q hq ↦ ?_
  exact hlog.trans (log_le_log (by linarith only [hz]) (mem_filter.mp hq).2)

end Article169.K07
