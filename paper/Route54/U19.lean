import Route54.T14

/-! A separate Selberg level for each band with positive shifted charge.
The endpoint prices decrease after multiplication by the shifted tariffs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.Ux19
open Finset Tables Sift Joint V20 Thin Real T14 G10
variable {N p q : ℕ}

/-- Row bounds indexed by the low level. Level fifteen has zero shifted bill. -/
def price (i : ℕ) : ℝ :=
  [99.9725, 100.4805, 101.0517, 101.3876, 101.7732, 102.4642, 103.3289, 103.9731, 104.1447, 104.3384, 105.5088, 106.2154, 107.0927, 108.3097, 108.9465].getD i 112.33

theorem row_upper (hn : threshold ≤ N) (he : Even N) (hq : q ∈ latePrimes N) :
    S14.count N q ≤ price (level N q) * H N / ((q : ℝ)-1) := by
  have hi := (F18.low_iff (above hn) (F18.mem_late.mp hq).1).mpr (F18.mem_late.mp hq).2.2
  have edge (i : ℕ) (h : level N q < i) (hi : i ≤ 24) :
      log q / log N < (edges.getD i 0 : ℝ) :=
    lt_of_not_ge fun h' => h.not_ge ((V18.le_level_iff (by omega) hi).mpr h')
  generalize hv : level N q = i at hi ⊢
  interval_cases i
  · have hb := edge 1 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.44745) (a := 0.0277074) (r := 0.9079763)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 2 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.4402) (a := 0.0284622) (r := 0.9033852)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 3 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.4327) (a := 0.0292876) (r := 0.8982788)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 4 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.428575) (a := 0.0297623) (r := 0.8953028)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 5 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.424075) (a := 0.030298) (r := 0.8919109)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 6 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.416575) (a := 0.031235) (r := 0.8858965)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 7 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.408075) (a := 0.0323696) (r := 0.8784823)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 8 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.40229375) (a := 0.0331895) (r := 0.8730394)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 9 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.400825) (a := 0.0334045) (r := 0.8716013)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 10 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.3992) (a := 0.0336456) (r := 0.8699829)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 11 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.390075) (a := 0.035067) (r := 0.8603327)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 12 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.385075) (a := 0.0358979) (r := 0.8546089)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 13 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.379325) (a := 0.0369035) (r := 0.8476078)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 14 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.372075) (a := 0.0382547) (r := 0.8380839)
    all_goals first | norm_num1; done | linarith only [hb]
  · have hb := edge 15 (by omega) (by decide)
    norm_num [edges, List.getD] at hb
    norm_num [price, List.getD]
    apply S14.row_at hn he hq (d := 0.368575) (a := 0.0389431) (r := 0.8331852)
    all_goals first | norm_num1; done | linarith only [hb]
  · simpa [hv, price, S14.price, List.getD] using S14.row_upper hn he hq

-- The prefix comparison follows T14, now including the ninth and tenth endpoints.
private theorem below_lt (hn : threshold ≤ N) (i : ℕ) (hi : i ≤ 24) (b : ℚ)
    (hedge : ∀ j ∈ range i, edges.getD (j+1) 0 ≤ b)
    (hb : Sift.ordinary ≤ (b : ℝ)) {C : ℝ} (hc : (b : ℝ) < 0.0870322 * exp C) :
    below N i < C := by
  simp only [below, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine lt_of_le_of_lt ?_ (prefix_lt hn hb hc)
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨h, hl⟩ := mem_filter.mp hq
    have hp := (F18.mem_late.mp h).1
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, hp⟩, (mem_sdiff.mp h).2⟩
    have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    rw [Cut.z, Nat.lt_ceil, ← log_lt_log_iff (by exact_mod_cast hp.pos : (0 : ℝ) < q)
      (rpow_pos_of_pos h0 _), log_rpow h0, ← div_lt_iff₀ (log_pos hN)]
    by_contra! hge
    refine hl.not_ge ((card_range i).symm.le.trans (card_le_card ?_))
    intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hj).trans_le hi),
      ((Rat.cast_le (K := ℝ)).mpr (hedge j hj)).trans hge⟩
  · intro q hq _
    have hp := (mem_filter.mp (mem_sdiff.mp hq).1).2
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

private theorem certificate (hn : threshold ≤ N) (i : ℕ) (hi : i ≤ 24) (b : ℚ)
    (hedge : ∀ j ∈ range i, edges.getD (j+1) 0 ≤ b)
    (hb : Sift.ordinary ≤ (b : ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hc : (b : ℝ) < 0.0870322 * ∑ j ∈ range 11, C^j / (j.factorial : ℝ)) :
    below N i < C :=
  below_lt hn i hi b hedge hb (hc.trans_le
    (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hC 11) (by norm_num)))



private theorem prefix_bound (hn : threshold ≤ N) :
    below N 1 < 0.187684 ∧
    below N 2 < 0.31704 ∧
    below N 3 < 0.435288 ∧
    below N 4 < 0.494818 ∧
    below N 5 < 0.555958 ∧
    below N 6 < 0.650219 ∧
    below N 7 < 0.747299 ∧
    below N 8 < 0.808324 ∧
    below N 9 < 0.823252 ∧
    below N 10 < 0.839513 ∧
    below N 11 < 0.926214 ∧
    below N 12 < 0.970715 ∧
    below N 13 < 1.019557 ∧
    below N 14 < 1.077924 ∧
    below N 15 < 1.104926 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply certificate hn 1 (by decide) (21/200) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 2 (by decide) (239/2000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 3 (by decide) (269/2000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 4 (by decide) (571/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 5 (by decide) (607/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 6 (by decide) (667/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 7 (by decide) (147/800) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 8 (by decide) (25/128) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 9 (by decide) (793/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 10 (by decide) (403/2000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 11 (by decide) (879/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 12 (by decide) (919/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 13 (by decide) (193/800) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 14 (by decide) (1023/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 15 (by decide) (1051/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]

/-- Integrate the decreasing envelope by its positive successive differences. -/
theorem reciprocal_shifted (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, rate N 156790 q * price (level N q) / ((q:ℝ)-1)) ≤ 2180.1 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := prefix_bound hn
  have tab (i : ℕ) (hi : i < 16) :
      (bill 156790 i : ℝ) / 10^7 * price i ≤
        1718.7637 * (if i < 1 then 1 else 0) +
        2658.9441 * (if i < 2 then 1 else 0) +
        330.874 * (if i < 3 then 1 else 0) +
        52.5207 * (if i < 4 then 1 else 0) +
        90.9046 * (if i < 5 then 1 else 0) +
        102.2886 * (if i < 6 then 1 else 0) +
        78.9751 * (if i < 7 then 1 else 0) +
        63.3609 * (if i < 8 then 1 else 0) +
        3.79 * (if i < 9 then 1 else 0) +
        29.7788 * (if i < 10 then 1 else 0) +
        61.2331 * (if i < 11 then 1 else 0) +
        111.2787 * (if i < 12 then 1 else 0) +
        105.117 * (if i < 13 then 1 else 0) +
        111.9618 * (if i < 14 then 1 else 0) +
        177.8517 * (if i < 15 then 1 else 0) := by
    interval_cases i <;> norm_num [bill,tariff,debits,X08.pr,price,List.getD,max_def]
  calc
    _ ≤ 1718.7637 * below N 1 +
        2658.9441 * below N 2 +
        330.874 * below N 3 +
        52.5207 * below N 4 +
        90.9046 * below N 5 +
        102.2886 * below N 6 +
        78.9751 * below N 7 +
        63.3609 * below N 8 +
        3.79 * below N 9 +
        29.7788 * below N 10 +
        61.2331 * below N 11 +
        111.2787 * below N 12 +
        105.117 * below N 13 +
        111.9618 * below N 14 +
        177.8517 * below N 15 := by
      simp only [below,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hp,_,hu⟩ := F18.mem_late.mp hq
      have ht := tab _ ((F18.low_iff (above hn) hp).mpr hu)
      rw [div_eq_mul_one_div]
      simp only [← mul_assoc,← add_mul]
      exact mul_le_mul_of_nonneg_right ht
        (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le)))
    _ ≤ _ := by linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]

private theorem rate_nonneg (N t q : ℕ) : 0 ≤ rate N t q :=
  div_nonneg (by exact_mod_cast (show 0 ≤ bill t (level N q) from le_max_left _ _))
    (by norm_num)

private theorem total (hn : threshold ≤ N) (he : Even N) {t : ℕ} {C : ℝ}
    (hc : (∑ q ∈ latePrimes N, rate N t q * price (level N q) / ((q:ℝ)-1)) ≤ C) :
    (∑ p ∈ survivors N, debitSum N t p) ≤ C * H N := by
  calc
    _ = ∑ q ∈ latePrimes N, rate N t q * S14.count N q := by
      simp only [debitSum,sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    _ ≤ (∑ q ∈ latePrimes N, rate N t q * price (level N q) / ((q:ℝ)-1)) * H N := by
      rw [sum_mul]
      refine sum_le_sum fun q hq => ?_
      exact (mul_le_mul_of_nonneg_left (row_upper hn he hq)
        (rate_nonneg N t q)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le

theorem negative_total (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ survivors N, max (-W N (N-p)) 0) ≤ 2180.1 * H N := by
  refine le_trans ?_ (total hn he (reciprocal_shifted hn))
  refine sum_le_sum fun p hp => max_le ?_ (sum_nonneg fun _ _ => rate_nonneg _ _ _)
  have h := pointwise hn hp 156790
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

/-- With no shift the entire constant survives. The shifted price also
gives an unconditional lower bound independent of the survivor count. -/
theorem original_lower (hn : threshold ≤ N) (he : Even N) :
    max (-2180.1 * H N) (18 * ((survivors N).card:ℝ) - 2553.04 * H N) ≤
      sumAP N (small N ordinary) (combined N) := by
  have eq : (∑ p ∈ survivors N, W N (N-p)) = sumAP N (small N ordinary) (combined N) := by
    rw [on_pool]
    exact sum_filter_of_ne fun p _ h => by_contra fun hr => h (by simp [W,hr])
  rw [← eq]
  apply max_le
  · have ht := (sum_le_sum fun p _ => le_max_left (-W N (N-p)) 0).trans (negative_total hn he)
    rw [sum_neg_distrib] at ht
    linarith only [ht]
  · have ht := sum_le_sum (s := survivors N) (fun p hp => pointwise hn hp 0)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at ht
    rw [Nat.cast_zero, zero_mul, sub_zero] at ht
    linarith only [ht,debit_total hn he]

theorem floor_original (hn : threshold ≤ N) (he : Even N) :
    -2180.1 * H N ≤ sumAP N (small N ordinary) (combined N) :=
  (le_max_left _ _).trans (original_lower hn he)

theorem pooled (hn : threshold ≤ N) (he : Even N) : Joint.Pooled N 126.359 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [full_lower]
  exact (mul_le_mul_of_nonneg_right (by norm_num [R] : R - 18 * 126.359 ≤ -2180.1)
    (P13.hpos (above hn)).le).trans (floor_original hn he)

end Article169.Ux19
