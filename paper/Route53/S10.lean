import Route53.Core53
import PreGen52

/-! Cutoff and local density hypotheses for the shifted linear sieve. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.S10
open Core53 Sift Finset Real GoldbachBelowTwo.Lower170.Decomp

variable {N p : ℕ} {c : ℝ}

/-- Above the threshold, the real cutoff exceeds one exactly for positive exponents. -/
theorem z_gt_one_iff (hn : threshold ≤ N) : 1 < z N c ↔ 0 < c := by
  have hN : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N from above hn)
  have hpos := zero_lt_one.trans hN
  rw [z, ← log_lt_log_iff zero_lt_one (rpow_pos_of_pos hpos c), log_one, log_rpow hpos]
  exact ⟨fun h => lt_of_not_ge fun hc =>
    h.not_ge (mul_nonpos_of_nonpos_of_nonneg hc (log_pos hN).le),
    fun hc => mul_pos hc (log_pos hN)⟩

/-- The logarithmic sieve condition gives the strict real cutoff, with no rounding. -/
theorem small_lt_z (hn : threshold ≤ N) (hp : p ∈ small N c) : (p : ℝ) < z N c := by
  have hN : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N from above hn)
  have hpos := zero_lt_one.trans hN
  have hp' : (0 : ℝ) < p := by exact_mod_cast (is_prime N c p hp).pos
  rw [z, ← log_lt_log_iff hp' (rpow_pos_of_pos hpos c), log_rpow hpos]
  exact (div_lt_iff₀ (log_pos hN)).mp (mem_filter.mp hp).2.1

/-- Evenness removes the prime two, where the shifted density would equal one. -/
theorem small_gShift (he : Even N) (hp : p ∈ small N c) :
    p.Prime ∧ 0 ≤ gShift p ∧ gShift p < 1 := by
  have hpr := is_prime N c p hp
  have hne : 2 ≠ p := fun h => (mem_filter.mp hp).2.2 (h ▸ even_iff_two_dvd.mp he)
  have hgt : (2 : ℝ) < p := by exact_mod_cast hpr.two_le.lt_of_ne hne
  have hd : 1 < (p : ℝ) - 1 := by linarith only [hgt]
  have hpos := zero_lt_one.trans hd
  exact ⟨hpr, div_nonneg zero_le_one hpos.le, (div_lt_one hpos).mpr hd⟩

/-- The cutoff and prime hypotheses shared by both pre-sieve inequalities. -/
theorem facts (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) :
    1 < z N c ∧ (∀ p ∈ small N c, p.Prime ∧ 0 ≤ gShift p ∧ gShift p < 1) ∧
      ∀ p ∈ small N c, (p : ℝ) < z N c :=
  ⟨(z_gt_one_iff hn).mpr hc, fun _ hp => small_gShift he hp, fun _ hp => small_lt_z hn hp⟩

end Article169.S10
