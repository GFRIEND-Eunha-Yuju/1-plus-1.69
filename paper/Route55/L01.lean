import Route54.T09
import Route54.U01

/-! Explicit bounds for the mass of the unweighted progression model. -/
set_option autoImplicit false
namespace Article169.BL01
open Finset Filter Real

variable {N : ℕ}

/-- The two summation conventions agree after shifting the index by one. -/
theorem mass_eq (N : ℕ) : T09.X N = T04.mass (N - 2) := by
  unfold T09.X
  generalize N - 2 = n
  induction n with
  | zero => simp [T04.mass]
  | succ n ih =>
    rw [sum_range_succ, ih, T04.mass, T04.mass, sum_Icc_succ_top (Nat.succ_pos n)]
    simp [T09.kernel, T04.f, one_div]

theorem mass_nonneg (N : ℕ) : 0 ≤ T09.X N := by
  rw [mass_eq, T04.mass]
  exact sum_nonneg fun k _ => one_div_nonneg.mpr
    (log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_left 2 (k : ℝ))))

theorem mass_lower (hn : threshold ≤ N) :
    0.99999 * (N : ℝ) / log N ≤ T09.X N := by
  rw [mass_eq]
  exact Ux01.mass_sub_two hn

/-- Count the initial terms at weight two and use a common bound for the rest. -/
private theorem split_mass (m : ℕ) {y b : ℝ} (hy : 0 < y) (hb : 0 < b)
    (h : b ≤ log y) : T04.mass m ≤ y * 2 + (m : ℝ) * (1 / b) := by
  have step (k : ℕ) : T04.f k ≤ (if k ≤ ⌊y⌋₊ then (2 : ℝ) else 0) + 1 / b := by
    unfold T04.f
    split
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      have hl : log 2 ≤ log (max 2 (k : ℝ)) :=
        log_le_log (by norm_num) (le_max_left _ _)
      rw [div_le_iff₀ (lt_of_lt_of_le (log_pos (by norm_num : (1 : ℝ) < 2)) hl)]
      linarith only [hl, log_two_gt_d9]
    · rename_i hk
      rw [zero_add]
      have hky : y ≤ k := le_of_not_ge (fun e => hk (Nat.le_floor e))
      exact one_div_le_one_div_of_le hb (h.trans (log_le_log hy (hky.trans (le_max_right _ _))))
  have hs : (Icc 1 m).filter (fun k => k ≤ ⌊y⌋₊) ⊆ Icc 1 ⌊y⌋₊ := by
    intro k hk
    obtain ⟨hm, hy'⟩ := mem_filter.mp hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1, hy'⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  unfold T04.mass
  refine (sum_le_sum (fun k _ => step k)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hc).trans (Nat.floor_le hy.le)) (by norm_num)) _

/-- At the threshold the logarithm loses at most one part in ten million
when the endpoint is divided by the square of its logarithm. -/
private theorem cutoff (hn : threshold ≤ N) :
    0.9999999 * log N ≤ log ((N : ℝ) / (log N)^2) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have h := log_le_sub_one_of_pos (show 0 < log N / 100000000 by positivity)
  rw [log_div hl.ne' (by norm_num)] at h
  rw [log_div hN.ne' (by positivity), log_pow, Nat.cast_ofNat]
  linarith only [h, K15.huge hn, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100000000)]

/-- Explicit upper bound from the project threshold onward. -/
theorem mass_le (hn : threshold ≤ N) :
    T09.X N ≤ 1.000001 * (N : ℝ) / log N := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hm : ((N - 2 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [mass_eq]
  refine (split_mass (N - 2) (by positivity) (by positivity) (cutoff hn)).trans ?_
  calc
    _ ≤ (N : ℝ) / (log N)^2 * 2 + N * (1 / (0.9999999 * log N)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (by positivity))
    _ = (N : ℝ) / log N * (2 / log N + 1 / 0.9999999) := by
      field_simp
    _ ≤ (N : ℝ) / log N * 1.000001 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ht : 2 / log N ≤ 0.0000005 :=
        (div_le_iff₀ hl).mpr (by linarith only [K15.huge hn])
      linarith only [ht]
    _ = _ := by ring

theorem mass : ∀ᶠ N : ℕ in atTop, T09.X N ≤ 1.000001 * (N : ℝ) / log N :=
  (eventually_ge_atTop threshold).mono fun _ hn => mass_le hn

end Article169.BL01
