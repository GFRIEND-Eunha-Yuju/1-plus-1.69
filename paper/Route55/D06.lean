import Route55.Duo55

/-! The first three bands leave enough room for the sieve radius on each pair. -/
noncomputable section
set_option autoImplicit false

namespace Article169.BD06
open Finset Real Sift

variable {N : ℕ}

/-- Level three starts at the excluded endpoint of the early bands. -/
theorem label (hn : threshold ≤ N) {q : ℕ} (hq : q ∈ Duo55.early N) :
    (q : ℝ) < (N : ℝ) ^ (0.1345 : ℝ) := by
  obtain ⟨h, hl⟩ := mem_filter.mp hq
  have hp := (F18.mem_late.mp (mem_filter.mp h).1).1
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h₀ := zero_lt_one.trans hN
  have he : (Tables.edges.getD 3 0 : ℝ) = 0.1345 := by norm_num [Tables.edges, List.getD]
  rw [← log_lt_log_iff (by exact_mod_cast hp.pos : (0 : ℝ) < q) (rpow_pos_of_pos h₀ _),
    log_rpow h₀, ← div_lt_iff₀ (log_pos hN), ← he]
  exact lt_of_not_ge fun hge =>
    hl.not_ge ((V18.le_level_iff (by decide : 1 ≤ 3) (by decide)).mpr hge)

/-- Each unordered pair uses at most twice the single-prime exponent. -/
theorem modulus_le (hn : threshold ≤ N) {t : Finset ℕ} (ht : t ∈ Duo55.duo N) :
    (modulus t : ℝ) ≤ (N : ℝ) ^ (0.269 : ℝ) := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp ht
  have he : (0.269 : ℝ) = 0.1345 * (t.card : ℝ) := by rw [hc]; norm_num
  rw [modulus, Nat.cast_prod, he, rpow_mul_natCast (Nat.cast_nonneg N), ← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun _ hq => (label hn (hs hq)).le

theorem level_eq_radius (hn : threshold ≤ N) :
    Kernel53.level N ordinary (Duo55.radius N) = Duo55.radius N := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact max_eq_right (rpow_le_rpow_of_exponent_le hN
    (by norm_num [ordinary] : ordinary ≤ (0.23089 : ℝ)))

/-- The pair and the actual sieve level fit under the signed distribution cutoff. -/
theorem size (hn : threshold ≤ N) {t : Finset ℕ} (ht : t ∈ Duo55.duo N) :
    (Sift.modulus t : ℝ) * Kernel53.level N Sift.ordinary (Duo55.radius N) ≤
      (N : ℝ) ^ (0.499899 : ℝ) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [level_eq_radius hn, Duo55.radius]
  refine (mul_le_mul_of_nonneg_right (modulus_le hn ht) (by positivity)).trans ?_
  rw [← rpow_add (zero_lt_one.trans hN)]
  exact rpow_le_rpow_of_exponent_le hN.le (by norm_num)

end Article169.BD06
