import Route54.T04

/-! Lower bounds for the discrete logarithmic integral at two endpoints. -/
set_option autoImplicit false
namespace Article169.Ux01
open Finset Real

variable {N : ℕ}

/-- Each summand up to any earlier endpoint is at least the final weight. -/
theorem mass_prefix (hN : 2 ≤ N) {m : ℕ} (hm : m ≤ N) :
    (m : ℝ) / log N ≤ T04.mass m := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  calc
    (m : ℝ) / log N = ∑ _k ∈ Icc 1 m, (1 : ℝ) / log N := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, ← mul_div_assoc, mul_one]
    _ ≤ T04.mass m := by
      refine sum_le_sum fun k hk => ?_
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hk).2.trans hm
      unfold T04.f
      exact one_div_le_one_div_of_le
        (log_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)))
        (log_le_log (by positivity) (max_le h2 hkN))

/-- Lower bound at the full endpoint. -/
theorem mass (hn : threshold ≤ N) : (N : ℝ) / log N ≤ T04.mass N :=
  mass_prefix (above hn) le_rfl

/-- Removing the final two summands costs at most one part in a hundred thousand
of the lower bound at the full endpoint. -/
theorem mass_sub_two (hn : threshold ≤ N) :
    (0.99999 * (N : ℝ)) / log N ≤ T04.mass (N - 2) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  refine le_trans ?_ (mass_prefix (above hn) (Nat.sub_le N 2))
  refine div_le_div_of_nonneg_right ?_ (log_pos hN).le
  rw [Nat.cast_sub (above hn), Nat.cast_ofNat]
  linarith only [K15.huge hn, log_le_sub_one_of_pos (zero_lt_one.trans hN)]

end Article169.Ux01
