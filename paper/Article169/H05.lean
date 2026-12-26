import Article169.Weighted
import Article169.G20

/-! The logarithmic cost of the removed primes in the weighted band sieve. -/

set_option maxRecDepth 8192
namespace Article169.H05
open Finset Real Weighted

variable {N d : ℕ} {w : Finset ℕ → ℝ}

/-- The full level and the logarithms fit below the clean cutoff. -/
private theorem log_cost (hn : threshold ≤ N) :
    (N : ℝ) ^ (0.4985 : ℝ) * (1 + log N)^513 * log N ≤ Sector.tiny N := by
  have hl := Sector.at_tower hn
  have hlog : 0 < log N := by linarith only [hl]
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  unfold Sector.tiny
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) hlog.ne', log_mul (by positivity) (by positivity),
    log_rpow hN, log_pow, log_div hN.ne' (by positivity), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hl, Sector.log_cut hl, log_le_log hlog (show log N ≤ 1 + log N by linarith)]

/-- Restricting the divisor moment to coprime moduli only decreases the absolute mass. -/
theorem coeff_mass_log_150 (hn : threshold ≤ N) (hd : (d : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ))
    (h : ∀ q ∈ interval N d, |coeff N d w q| ≤ 36 * tau q ^ 3) :
    (∑ q ∈ coprime N d, |coeff N d w q|) * log N ≤ H N / 10^150 := by
  have hl := Sector.at_tower hn
  have hlog : 0 < log N := by linarith only [hl]
  have hlev := G12.level_bound (lt_of_lt_of_le (by decide : 0 < 2) (above hn)) hd
  have hc : ∀ q ∈ Icc 1 (G12.level N d),
      |coeff N d w q| ≤ (1 + log N) * G20.tau q ^ 3 := by
    intro q hq
    exact (h q hq).trans (mul_le_mul_of_nonneg_right (by linarith only [hl])
      (by unfold tau; positivity))
  have hm := G20.coeff_mass hn hlev (by decide : 3 ≤ 9) hc
  refine le_trans ?_ ((log_cost hn).trans (Sector.tiny_bound hn))
  apply mul_le_mul_of_nonneg_right _ hlog.le
  have sub : coprime N d ⊆ interval N d := filter_subset _ _
  refine (sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => abs_nonneg (coeff N d w q))).trans ?_
  exact hm.trans (mul_le_mul_of_nonneg_right hlev (by positivity))

/-- The removed-prime allowance at the level used by the band minorant. -/
theorem coeff_mass_log (hn : threshold ≤ N) (hd : (d : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ))
    (h : ∀ q ∈ interval N d, |coeff N d w q| ≤ 36 * tau q ^ 3) :
    (∑ q ∈ coprime N d, |coeff N d w q|) * log N ≤ H N / 10^120 :=
  (coeff_mass_log_150 hn hd h).trans
    (div_le_div_of_nonneg_left (P13.hpos (above hn)).le (by positivity) (by norm_num))

end Article169.H05
