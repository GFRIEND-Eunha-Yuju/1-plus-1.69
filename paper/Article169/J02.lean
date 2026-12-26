import Article169.Credit

/-! An inclusive integer endpoint for the strict ordinary sieve. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.J02
open Finset Real Sift

/-- The greatest integer strictly below the real sieve cutoff. -/
def bound (N : ℕ) : ℕ := ⌈(N : ℝ) ^ ordinary⌉₊ - 1

variable {N q : ℕ}

private theorem cast_gt_one (hn : threshold ≤ N) : (1 : ℝ) < N := by
  exact_mod_cast (show 1 < N from above hn)

/-- The strict inequality also applies when the real cutoff is an integer. -/
theorem le_bound_iff (hn : threshold ≤ N) :
    q ≤ bound N ↔ (q : ℝ) < (N : ℝ) ^ ordinary := by
  have hc : 0 < ⌈(N : ℝ) ^ ordinary⌉₊ :=
    Nat.ceil_pos.mpr (rpow_pos_of_pos (zero_lt_one.trans (cast_gt_one hn)) _)
  rw [bound, ← Nat.lt_ceil]
  omega

theorem two_le_bound (hn : threshold ≤ N) : 2 ≤ bound N := by
  rw [le_bound_iff hn, rpow_def_of_pos (zero_lt_one.trans (cast_gt_one hn)), mul_comm]
  exact lt_of_lt_of_le (by norm_num; linarith only [Sector.at_tower hn]) (Moment.large hn)

theorem bound_lt_N (hn : threshold ≤ N) : bound N < N := by
  have h := (le_bound_iff hn).mp (le_refl (bound N))
  have hu := rpow_le_rpow_of_exponent_le (cast_gt_one hn).le
    (show ordinary ≤ 1 by norm_num [ordinary])
  rw [rpow_one] at hu
  exact_mod_cast h.trans_le hu

theorem log_bound_le (hn : threshold ≤ N) : log (bound N) ≤ ordinary * log N := by
  have hb : 0 < (bound N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_bound hn)
  rw [← log_rpow (zero_lt_one.trans (cast_gt_one hn))]
  exact log_le_log hb ((le_bound_iff hn).mp le_rfl).le

/-- Rounding down strictly costs at most one logarithmic unit. -/
theorem le_log_bound (hn : threshold ≤ N) : ordinary * log N - 1 ≤ log (bound N) := by
  have hb : (2 : ℝ) ≤ bound N := by exact_mod_cast two_le_bound hn
  have hu : (N : ℝ) ^ ordinary ≤ 2 * bound N := by
    have h : (N : ℝ) ^ ordinary ≤ ((bound N + 1 : ℕ) : ℝ) :=
      not_lt.mp (fun hlt ↦ Nat.not_succ_le_self _ ((le_bound_iff hn).mpr hlt))
    rw [Nat.cast_add, Nat.cast_one] at h
    linarith only [hb, h]
  have h := log_le_log (rpow_pos_of_pos (zero_lt_one.trans (cast_gt_one hn)) _) hu
  rw [log_rpow (zero_lt_one.trans (cast_gt_one hn)),
    log_mul (by norm_num) (by linarith only [hb])] at h
  linarith only [h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Express the sieve as a finite product index set with the divisors of `N` removed. -/
theorem small_eq (hn : threshold ≤ N) :
    small N ordinary = (bound N).primesLE.filter (fun p ↦ ¬p ∣ N) := by
  have hN := zero_lt_one.trans (cast_gt_one hn)
  ext p
  have cut (hp : p.Prime) : log p / log N < ordinary ↔ p ≤ bound N := by
    rw [div_lt_iff₀ (log_pos (cast_gt_one hn)), ← log_rpow hN,
      log_lt_log_iff (by exact_mod_cast hp.pos) (rpow_pos_of_pos hN _), le_bound_iff hn]
  simp only [small, primes, mem_filter, mem_range, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨_, hp⟩, h, hd⟩ ↦ ⟨⟨(cut hp).mp h, hp⟩, hd⟩,
    fun ⟨⟨h, hp⟩, hd⟩ ↦ ⟨⟨h.trans_lt (bound_lt_N hn), hp⟩, (cut hp).mpr h, hd⟩⟩

theorem small_le_bound (hn : threshold ≤ N) (hq : q ∈ small N ordinary) : q ≤ bound N := by
  rw [small_eq hn] at hq
  exact (Nat.mem_primesLE.mp (mem_filter.mp hq).1).1

end Article169.J02
