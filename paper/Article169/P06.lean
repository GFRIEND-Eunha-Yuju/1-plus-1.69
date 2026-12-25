import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.P06

theorem verified_region {N : ℕ} (h4 : 4 ≤ N) (h : Real.log (N : ℝ) ≤ 4283 / 100) :
    N ≤ 4 * 10 ^ 18 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have bound : Real.exp (4283 / 100) ≤ 4 * 10 ^ 18 := by
    have upper : Real.exp 1 ≤ 271829 / 100000 :=
      Real.exp_one_lt_d9.le.trans (by norm_num)
    have lower : (17 / 800 : ℝ) + 1 ≤ Real.exp (17 / 800) := Real.add_one_le_exp _
    rw [show (4283 / 100 : ℝ) = (43 : ℕ) * (1 : ℝ) - (8 : ℕ) * (17 / 800 : ℝ) by norm_num,
      Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul]
    apply (div_le_iff₀ (by positivity)).2
    calc
      Real.exp 1 ^ 43 ≤ (271829 / 100000 : ℝ) ^ 43 :=
        pow_le_pow_left₀ (Real.exp_pos _).le upper _
      _ ≤ 4 * 10 ^ 18 * ((17 / 800 : ℝ) + 1) ^ 8 := by norm_num
      _ ≤ 4 * 10 ^ 18 * Real.exp (17 / 800) ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) lower _) (by norm_num)
  exact_mod_cast ((Real.log_le_iff_le_exp hN).mp h).trans bound

theorem pair (b : ℝ) {N p q : ℕ} (hp : p.Prime) (hq : q.Prime) (he : p + q = N) :
    0 < D b N := by
  subst N
  apply Finset.card_pos.mpr
  refine ⟨p, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_add_of_pos_right hq.pos), hp⟩
  · rw [Nat.add_sub_cancel_left]
    exact Or.inl hq

end Article169.P06
