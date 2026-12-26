import Article169.Selberg

/-! Selberg endpoint estimates at level N^(249/1000). -/

namespace Article169.J05
open Finset Real

variable {N D : ℕ}

/-- The tower is large enough to apply Q06 after rescaling the logarithm. -/
private theorem scaled_log (hn : threshold ≤ N) : 10^16 ≤ log N / 1000 := by
  have aux (t : ℕ) (ht : 20 ≤ t) : 10^20 ≤ E 6 t := by
    have h : E 1 t ≤ E 6 t := (P20.steps t (by omega)).monotone (by decide : 1 ≤ 6)
    rw [E_one] at h
    exact (Nat.pow_le_pow_right (by decide) ht).trans h
  have hk := aux 14000 (by decide)
  rw [threshold, E_step 6] at hn
  generalize E 6 14000 = k at hk hn
  have hl := log_le_log (show (0 : ℝ) < ((10 ^ k : ℕ) : ℝ) by positivity)
    (Nat.cast_le.mpr hn)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at hl
  have ht := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (10 : ℝ)⁻¹)
  rw [log_inv] at ht
  have hk' : (10 : ℝ)^20 ≤ k := by exact_mod_cast hk
  have h := mul_le_mul hk' (show 9 / 10 ≤ log 10 by linarith only [ht])
    (by norm_num) (Nat.cast_nonneg k)
  linarith only [h, hl]

/-- Half the residual exponent pays for the squared logarithm and the other
half pays for rescaling it by 1000. -/
private theorem absorb (hn : threshold ≤ N) :
    log N ^ 2 * 10^100 ≤ 65 / 100 * (N : ℝ) ^ (1 / 1000 : ℝ) := by
  have hl := scaled_log hn
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have h := Q06.exp_half_bound hl
  have he : (1000 : ℝ)^2 ≤ exp (log N / 1000 / 2) := by
    linarith only [hl, add_one_le_exp (log N / 1000 / 2)]
  rw [rpow_def_of_pos hN, mul_one_div, ← add_halves (log N / 1000), exp_add, ← mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul h he (by positivity) (by positivity))
  ring

/-- The strict rows are supported on the positive integers through sqrt N. -/
theorem rows_card (N : ℕ) : (U15.rows N).card ≤ Nat.sqrt N := by
  have sub : U15.rows N ⊆ Ioc 0 (Nat.sqrt N) := by
    intro r hr
    exact mem_Ioc.mpr ⟨(U15.row_prime hr).pos,
      Nat.le_sqrt.mpr (by simpa [sq] using (mem_filter.mp hr).2.le)⟩
  simpa using card_le_card sub

/-- The row count and the squared weight use a total exponent of 999/1000. -/
theorem sum_sq (hn : threshold ≤ N) {w : ℕ → ℝ}
    (hw : ∀ r ∈ U15.rows N, |w r| ≤ (N : ℝ) ^ (499 / 2000 : ℝ)) :
    ∑ r ∈ U15.rows N, w r ^ 2 ≤ H N / 10^100 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hlog : 0 < log N := by linarith only [Sector.at_tower hn]
  have hc : ((U15.rows N).card : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    refine (Nat.cast_le.mpr (rows_card N)).trans ?_
    simpa only [Nat.cast_one, Nat.cast_ofNat, pow_one, sq] using
      (P17.ipow (r := Nat.sqrt N) (q := N) (a := 1) (b := 2) (by decide)).mpr
        (by simpa only [pow_one, sq] using Nat.sqrt_le N)
  have hs : ∑ r ∈ U15.rows N, w r ^ 2 ≤ (N : ℝ) ^ (999 / 1000 : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ U15.rows N, ((N : ℝ) ^ (499 / 2000 : ℝ)) ^ 2 := by
        refine sum_le_sum fun r hr => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hw r hr) 2
      _ = ((U15.rows N).card : ℝ) * ((N : ℝ) ^ (499 / 2000 : ℝ)) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (499 / 2000 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by rw [sq, ← rpow_add hN, ← rpow_add hN]; norm_num
  unfold H
  rw [div_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (N : ℝ) ^ (999 / 1000 : ℝ) * (65 / 100 * (N : ℝ) ^ (1 / 1000 : ℝ)) :=
      mul_le_mul hs (absorb hn) (by positivity) (by positivity)
    _ = 65 / 100 * (N : ℝ) := by rw [mul_left_comm, ← rpow_add hN]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (Sector.cn N).le hN.le

/-- The gap of 1/2000 absorbs the logarithmic factor in the divisor sum. -/
theorem level (hn : threshold ≤ N) (hD : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (249 / 1000 : ℝ)) :
    (D : ℝ) * (1 + log D) ≤ (N : ℝ) ^ (499 / 2000 : ℝ) := by
  have hl := Sector.at_tower hn
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog := log_le_log (zero_lt_one.trans_le hd) hu
  rw [log_rpow hN] at hlog
  have hf : 1 + log D ≤ (N : ℝ) ^ (1 / 2000 : ℝ) := by
    refine (add_le_add le_rfl (show log D ≤ log N by linarith only [hlog, hl])).trans ?_
    apply (log_le_log_iff (by linarith only [hl]) (by positivity)).mp
    rw [log_rpow hN]
    linarith only [Sector.log_cut hl, hl]
  refine (mul_le_mul hu hf (add_nonneg zero_le_one (log_nonneg hd)) (by positivity)).trans_eq ?_
  rw [← rpow_add hN]
  norm_num

/-- Uniform control of the Selberg norm, independent of the row. -/
theorem norm_bound (hn : threshold ≤ N) (he : Even N) (hD : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (249 / 1000 : ℝ)) (r : ℕ) :
    |Selberg.norm N D r| ≤ (N : ℝ) ^ (499 / 2000 : ℝ) := by
  rw [abs_of_nonneg (show 0 ≤ Selberg.norm N D r by unfold Selberg.norm; positivity)]
  refine le_trans ?_ (level hn hD hu)
  refine le_trans ?_ (Y09.aggregate (T := Y15.family r D)
    (fun _ hs _ hp => Y15.all_prime hs hp) (fun _ hs => (Y15.mem_family.mp hs).2))
  exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (Selberg.weight_le he hs)

/-- The larger cutoff preserves the total endpoint allowance. -/
theorem upper (hn : threshold ≤ N) (he : Even N) (hD : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (249 / 1000 : ℝ)) :
    (OffDiagonal.count N : ℝ) ≤ Selberg.price N D + 2 * (H N / 10^100) := by
  have h := X05.upper hn (Selberg.plan he hD)
  simp_rw [Selberg.exact_main he hD] at h
  rw [sum_add_distrib] at h
  have hs := sum_sq hn (w := Selberg.norm N D) (fun r _ => norm_bound hn he hD hu r)
  change (OffDiagonal.count N : ℝ) ≤ Selberg.price N D +
    (∑ r ∈ U15.rows N, Selberg.norm N D r ^ 2) + H N / 10^100 at h
  linarith only [h, hs]

theorem upper_of_price (hn : threshold ≤ N) (he : Even N) (hD : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (249 / 1000 : ℝ)) {e : ℝ}
    (h : Selberg.price N D + 2 * (H N / 10^100) ≤
      (Pricing.adjusted * log (500000 / 349999) + e) * H N) :
    Pricing.Upper N e := (upper hn he hD hu).trans h

end Article169.J05
