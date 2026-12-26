import Article169.Selberg
import Article169.Y14

/-! A uniform bound for the Selberg weights at level exponent 249/1000. -/
set_option autoImplicit false
namespace Article169.J14
open Real Finset Y05 Y15

variable {N D : ℕ}

/-- The logarithmic factor costs at most the remaining exponent 1/2000. -/
theorem level (hn : threshold ≤ N) (hD : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (249/1000 : ℝ)) :
    (D : ℝ) * (1 + log D) ≤ (N : ℝ) ^ (499/2000 : ℝ) := by
  have hl := Sector.at_tower hn
  have hN : 0 < (N : ℝ) := zero_lt_one.trans
    ((log_pos_iff (Nat.cast_nonneg N)).mp (by linarith only [hl]))
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog := log_le_log (zero_lt_one.trans_le hd) hu
  rw [log_rpow hN] at hlog
  let t := log N / 4000
  have ht : 994 ≤ t := by unfold t; linarith only [hl]
  have ht0 : 0 ≤ t := le_trans (by norm_num) ht
  have hfactor : 1 + log D ≤ (N : ℝ) ^ (1/2000 : ℝ) := by
    calc
      _ ≤ (t + 1) ^ 2 := by
        have h : log D ≤ 996 * t := by unfold t; linarith only [hlog]
        linarith only [h, mul_le_mul_of_nonneg_right ht ht0]
      _ ≤ exp t ^ 2 := pow_le_pow_left₀ (by positivity) (add_one_le_exp t) 2
      _ = _ := by
        rw [sq, ← exp_add, rpow_def_of_pos hN]
        congr 1
        unfold t
        ring
  calc
    _ ≤ (N : ℝ) ^ (249/1000 : ℝ) * (N : ℝ) ^ (1/2000 : ℝ) :=
      mul_le_mul hu hfactor (add_nonneg zero_le_one (log_nonneg hd)) (by positivity)
    _ = _ := by rw [← rpow_add hN]; norm_num

/-- The absolute norm bound holds uniformly in the row index. -/
theorem norm_bound (hn : threshold ≤ N) (he : Even N) (hD : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (249/1000 : ℝ)) (r : ℕ) :
    |Selberg.norm N D r| ≤ (N : ℝ) ^ (499/2000 : ℝ) := by
  rw [abs_of_nonneg (show 0 ≤ Selberg.norm N D r by unfold Selberg.norm; positivity)]
  refine le_trans ?_ (level hn hD hu)
  refine le_trans ?_ (Y09.aggregate (T := family r D) (fun _ hs _ hp => all_prime hs hp)
    (fun _ hs => (mem_family.mp hs).2))
  refine sum_le_sum fun s hs => ?_
  exact mul_le_of_le_one_left (by positivity) (Selberg.weight_le he hs)

end Article169.J14
