import C89N06

/-! R89. A sharper logarithmic bound for the same small-complement cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
namespace Article169.D89N06
open Real
open A88N05 (abovePrimes survivors)
variable {N : ℕ}

/-- Apply log x ≤ x - 1 after scaling 1 + L by the lower bound for L. -/
private lemma log_cut_fine {L : ℝ} (hL : 10^240 ≤ L) :
    12 * log (1 + L) ≤ (1 / 10^236) * L := by
  have hpos : 0 < 1 + L := by linarith only [hL]
  have h := log_le_sub_one_of_pos (div_pos hpos (by positivity : (0 : ℝ) < 10^240))
  rw [log_div hpos.ne' (by positivity), log_pow] at h
  have ht : log 10 ≤ log ((2 : ℝ)^4) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at ht
  norm_num only [Nat.cast_ofNat] at h ht
  have hu := (le_div_iff₀ (by positivity)).mp (le_sub_iff_add_le.mp h)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith only [hL, hu, ht, log_two_lt_d9]

theorem tiny_log_fine (hn : threshold ≤ N) :
    (1 - 1 / 10^236) * log N ≤ log (Sector.tiny N) := by
  have hN := zero_lt_one.trans (show (1 : ℝ) < N by exact_mod_cast (above hn))
  have hpos : 0 < 1 + log N := by positivity
  unfold Sector.tiny
  rw [log_div hN.ne' (pow_pos hpos 12).ne', log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_cut_fine (K15.huge hn)]

/-- The stronger uniform exponent gap available directly from K15.huge. -/
theorem bridge_finer (hn : threshold ≤ N) {a b : ℝ} (hb : 0 ≤ b)
    (hgap : (1+b) * a ≤ b * (1 - 1 / 10^236)) :
    2 * (Article169.B b N : ℝ) ≤
      ((survivors (abovePrimes N a) (abovePrimes N a) N).card : ℝ) + H N / 10^100 := by
  apply C89N06.bridge_log hn hb
  refine (mul_le_mul_of_nonneg_right hgap (log_natCast_nonneg N)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (tiny_log_fine hn) hb

/-- Same arguments as C89N06.bridge_scaled, with loss 10^(-25). -/
theorem bridge_fine (hn : threshold ≤ N) {a b : ℝ} (hb : 0 ≤ b)
    (hgap : (1+b) * a ≤ b * (1 - 1 / 10^25)) :
    2 * (Article169.B b N : ℝ) ≤
      ((survivors (abovePrimes N a) (abovePrimes N a) N).card : ℝ) + H N / 10^100 := by
  apply bridge_finer hn hb
  exact hgap.trans (mul_le_mul_of_nonneg_left (by norm_num) hb)

#print axioms tiny_log_fine
#print axioms bridge_finer
#print axioms bridge_fine
end Article169.D89N06
