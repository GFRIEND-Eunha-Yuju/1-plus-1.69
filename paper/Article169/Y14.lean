import Article169.X06

/-! The logarithmic factor fits in the gap between the two level exponents. -/
set_option autoImplicit false
namespace Article169.Y14
open Real

private theorem level_real {N : ℕ} {d : ℝ} (hn : threshold ≤ N) (hd : 1 ≤ d)
    (hu : d ≤ (N : ℝ) ^ (3/25 : ℝ)) :
    d * (1 + log d) ≤ (N : ℝ) ^ (1/8 : ℝ) := by
  have hl := Sector.at_tower hn
  have hN : 0 < (N : ℝ) := zero_lt_one.trans
    ((log_pos_iff (Nat.cast_nonneg N)).mp (by linarith only [hl]))
  have hlog := log_le_log (zero_lt_one.trans_le hd) hu
  rw [log_rpow hN] at hlog
  let t := log N / 400
  have ht : 46 ≤ t := by unfold t; linarith only [hl]
  have ht0 : 0 ≤ t := le_trans (by norm_num) ht
  have hfactor : 1 + log d ≤ (N : ℝ) ^ (1/200 : ℝ) := by
    calc
      _ ≤ (t + 1) ^ 2 := by
        have h : log d ≤ 48 * t := by unfold t; linarith only [hlog]
        linarith only [h, mul_le_mul_of_nonneg_right ht ht0]
      _ ≤ exp t ^ 2 := pow_le_pow_left₀ (by positivity) (add_one_le_exp t) 2
      _ = _ := by
        rw [sq, ← exp_add, rpow_def_of_pos hN]
        congr 1
        unfold t
        ring
  calc
    _ ≤ (N : ℝ) ^ (3/25 : ℝ) * (N : ℝ) ^ (1/200 : ℝ) :=
      mul_le_mul hu hfactor (add_nonneg zero_le_one (log_nonneg hd)) (by positivity)
    _ = _ := by rw [← rpow_add hN]; norm_num

theorem level {N D : ℕ} (hn : threshold ≤ N) (hd : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (3/25 : ℝ)) :
    (D : ℝ) * (1 + log D) ≤ (N : ℝ) ^ (1/8 : ℝ) :=
  level_real hn (by exact_mod_cast hd) hu

theorem level_int {N : ℕ} {D : ℤ} (hn : threshold ≤ N) (hd : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (3/25 : ℝ)) :
    (D : ℝ) * (1 + log D) ≤ (N : ℝ) ^ (1/8 : ℝ) :=
  level_real hn (by exact_mod_cast hd) hu

end Article169.Y14
