import Article169.TopRank

/-! Cap each prime fee before summing, then cap the whole deduction once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
open scoped Classical

namespace Article169.V17
open Angle Tables Pricing Finset

def positive (N m : ℕ) := max (W N m) 0

/-- A tariff slot and a distinct prime factor in that slot. -/
def factors (N m : ℕ) := (range 19).sigma (U17.segment N m)

def fee (t : Σ _ : ℕ, ℕ) : ℝ := (penalties.getD t.1 0 : ℝ) / 10^7

def capped (N m : ℕ) (b : ℝ) := ∑ t ∈ factors N m, min b (fee t)

theorem fee_nonneg (t : Σ _ : ℕ, ℕ) : 0 ≤ fee t := by
  unfold fee
  positivity

theorem factors_card {N q : ℕ} (hq : q ∈ live N) : (factors N (N-q)).card ≤ 3 := by
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hq
  obtain ⟨hp, hl, _⟩ := Exceptions.conditions hc hr
  rw [factors, card_sigma]
  exact U17.sum_segment_card (Nat.sub_lt (hp.pos.trans hl) hp.pos)

theorem pay_eq_sum (N m : ℕ) : pay (charge N) m = ∑ t ∈ factors N m, fee t := by
  rw [pay, sum_range_succ, Joint.zero_charge, add_zero, factors, sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  simp only [fee, sum_const, nsmul_eq_mul, ← mul_div_assoc]
  rfl

theorem capped_le_pay (N m : ℕ) (b : ℝ) : capped N m b ≤ pay (charge N) m := by
  rw [pay_eq_sum]
  exact sum_le_sum fun _ _ => min_le_right _ _

theorem capped_zero {N m : ℕ} (h : W N m ≤ 0) : capped N m (positive N m) = 0 := by
  rw [positive, max_eq_right h]
  exact sum_eq_zero fun t _ => min_eq_left (fee_nonneg t)

private theorem pay_nonneg (N m : ℕ) : 0 ≤ pay (charge N) m :=
  sum_nonneg fun i _ => charge_nonneg N i m

/-- The amount removed from the positive part is exactly the affordable payment. -/
theorem residual_add_min (N m : ℕ) :
    U20.residual N m + min (positive N m) (pay (charge N) m) = positive N m := by
  have hp := pay_nonneg N m
  unfold U20.residual positive
  rcases le_total (W N m) (pay (charge N) m) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_add, min_eq_left (max_le h hp)]
  · rw [max_eq_left (hp.trans h), min_eq_right h, max_eq_left (sub_nonneg.mpr h),
      sub_add_cancel]

/-- Capping each fee separately cannot discard any affordable payment. -/
theorem min_le_capped (N m : ℕ) :
    min (positive N m) (pay (charge N) m) ≤ capped N m (positive N m) := by
  by_cases h : ∀ t ∈ factors N m, fee t ≤ positive N m
  · rw [pay_eq_sum]
    exact (min_le_right _ _).trans (sum_le_sum fun t ht => (min_eq_right (h t ht)).symm.le)
  push Not at h
  obtain ⟨t, ht, hlt⟩ := h
  refine (min_le_left _ _).trans ?_
  calc
    _ = min (positive N m) (fee t) := (min_eq_left hlt.le).symm
    _ ≤ _ := single_le_sum (f := fun u => min (positive N m) (fee u))
      (fun u _ => le_min (le_max_right _ _) (fee_nonneg u)) ht

theorem residual_eq_max (N m : ℕ) :
    U20.residual N m = max (positive N m - capped N m (positive N m)) 0 := by
  have h := residual_add_min N m
  apply le_antisymm
  · rcases le_total (positive N m) (pay (charge N) m) with hle | hle
    · rw [min_eq_left hle] at h
      exact (show U20.residual N m ≤ 0 by linarith only [h]).trans (le_max_right _ _)
    · rw [min_eq_right hle] at h
      apply le_trans _ (le_max_left _ _)
      linarith only [h, capped_le_pay N m (positive N m)]
  · exact max_le (by linarith only [h, min_le_capped N m]) (le_max_right _ _)

/-- Split the available weight among the actual factors, with divisor one for an empty set. -/
def divisor (N m : ℕ) : ℝ := max 1 ((factors N m).card : ℝ)

def shareBound (N m : ℕ) :=
  positive N m - capped N m (positive N m / divisor N m)

theorem residual_le_share (N m : ℕ) : U20.residual N m ≤ shareBound N m := by
  have hn : 0 ≤ positive N m := le_max_right _ _
  have hd : 0 < divisor N m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : ((factors N m).card : ℝ) ≤ divisor N m := le_max_right _ _
  have hb : capped N m (positive N m / divisor N m) ≤ positive N m := by
    calc
      _ ≤ ∑ _t ∈ factors N m, positive N m / divisor N m :=
        sum_le_sum fun _ _ => min_le_left _ _
      _ = ((factors N m).card : ℝ) * (positive N m / divisor N m) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ divisor N m * (positive N m / divisor N m) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := mul_div_cancel₀ _ hd.ne'
  have h := le_min hb (capped_le_pay N m (positive N m / divisor N m))
  unfold shareBound
  linarith only [h, residual_add_min N m]

theorem share_le_thirds {N q : ℕ} (hq : q ∈ live N) :
    shareBound N (N-q) ≤ positive N (N-q) - capped N (N-q) (positive N (N-q) / 3) := by
  have hd : 0 < divisor N (N-q) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu : divisor N (N-q) ≤ 3 :=
    max_le (by norm_num) (by exact_mod_cast factors_card hq)
  have hn : 0 ≤ positive N (N-q) := le_max_right _ _
  exact sub_le_sub_left (sum_le_sum fun _ _ =>
    min_le_min (div_le_div_of_nonneg_left hn hd hu) le_rfl) _

theorem residual_upper {N q : ℕ} (hq : q ∈ live N) :
    U20.residual N (N-q) ≤ positive N (N-q) - capped N (N-q) (positive N (N-q) / 3) :=
  (residual_le_share N (N-q)).trans (share_le_thirds hq)

theorem reduced_le_share (N i : ℕ) :
    reduced N (charge N) i ≤
      ∑ q ∈ (live N).filter (fun q => (N-q).primeFactorsList.length = i),
        shareBound N (N-q) :=
  sum_le_sum fun q _ => residual_le_share N (N-q)

theorem reduced_upper (N i : ℕ) :
    reduced N (charge N) i ≤
      ∑ q ∈ (live N).filter (fun q => (N-q).primeFactorsList.length = i),
        (positive N (N-q) - capped N (N-q) (positive N (N-q) / 3)) :=
  sum_le_sum fun _ hq => residual_upper (mem_filter.mp hq).1

/-- The cap applies to each prime individually, even for repeated slot labels. -/
theorem live_loss_le_sum_min (N : ℕ) :
    (∑ q ∈ live N, positive N (N-q)) - (∑ q ∈ live N, U20.residual N (N-q)) ≤
      ∑ q ∈ live N, ∑ t ∈ factors N (N-q), min (positive N (N-q)) (fee t) := by
  rw [← sum_sub_distrib]
  refine sum_le_sum fun q _ => ?_
  exact (sub_le_iff_le_add'.mpr (residual_add_min N (N-q)).symm.le).trans
    (min_le_capped N (N-q))

theorem sum_reduced {N : ℕ} (hn : threshold ≤ N) :
    (∑ i ∈ Ico 3 11, reduced N (charge N) i) =
      ∑ q ∈ live N, U20.residual N (N-q) := by
  simp only [reduced, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨lo, hi⟩ := live_rank hn hq
  rw [sum_ite_eq]
  by_cases h : (N-q).primeFactorsList.length < 11
  · rw [ite_eq_left (mem_Ico.mpr ⟨lo, h⟩)]
    rfl
  · rw [ite_eq_right (fun hq' => h (mem_Ico.mp hq').2)]
    have hw := Top.nonpositive hq (le_antisymm hi (le_of_not_gt h))
    exact (max_eq_right (sub_nonpos.mpr (hw.trans (pay_nonneg N (N-q))))).symm

theorem sum_fees (N : ℕ) :
    (∑ i ∈ range 19, Top.feeAP N i) = ∑ q ∈ live N, pay (charge N) (N-q) := by
  simp only [Top.feeAP, ← U20.charge_ap, pay, sum_range_succ (n := 19),
    Joint.zero_charge, add_zero]
  exact sum_comm

/-- Exact replacement of the AP bill by the amount deducted on each live prime. -/
theorem live_decomposition {N : ℕ} (hn : threshold ≤ N) :
    (∑ q ∈ live N, positive N (N-q)) =
      (∑ i ∈ Ico 3 11, reduced N (charge N) i) +
      ∑ q ∈ live N, min (positive N (N-q)) (pay (charge N) (N-q)) := by
  rw [sum_reduced hn, ← sum_add_distrib]
  exact sum_congr rfl fun q _ => (residual_add_min N (N-q)).symm

def saving (N : ℕ) :=
  ∑ q ∈ live N, max (pay (charge N) (N-q) - positive N (N-q)) 0

theorem saving_nonneg (N : ℕ) : 0 ≤ saving N :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem total_eq {N : ℕ} (hn : threshold ≤ N) :
    Top.total N = (∑ q ∈ live N, positive N (N-q)) + saving N := by
  rw [Top.total, sum_fees, live_decomposition hn, add_assoc, saving, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rcases le_total (positive N (N-q)) (pay (charge N) (N-q)) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]

theorem total_eq_sum_max {N : ℕ} (hn : threshold ≤ N) :
    Top.total N = ∑ q ∈ live N, max (positive N (N-q)) (pay (charge N) (N-q)) := by
  rw [total_eq hn, saving, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rcases le_total (positive N (N-q)) (pay (charge N) (N-q)) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), add_sub_cancel, max_eq_right h]
  · rw [max_eq_right (sub_nonpos.mpr h), add_zero, max_eq_left h]

theorem total_bound {N : ℕ} (hn : threshold ≤ N) :
    loss N (W N) ≤ Top.total N - saving N + H N / 10^100 := by
  rw [total_eq hn, add_sub_cancel_right]
  exact clean_loss hn

/-- The separable upper bound needs fees only where the raw weight is positive. -/
theorem capped_bound {N : ℕ} (hn : threshold ≤ N) :
    loss N (W N) ≤ (∑ i ∈ Ico 3 11, reduced N (charge N) i) +
      (∑ q ∈ (live N).filter (fun q => 0 < W N (N-q)),
        capped N (N-q) (positive N (N-q))) + H N / 10^100 := by
  refine (clean_loss hn).trans (add_le_add_left ?_ _)
  rw [sum_reduced hn, sum_filter]
  apply sub_le_iff_le_add'.mp
  refine (live_loss_le_sum_min N).trans (sum_le_sum fun q _ => ?_)
  split
  · exact le_rfl
  · rename_i h
    exact (capped_zero (le_of_not_gt h)).le

/-- The excess on individual fees is a lower bound on the full saving.
Several small fees can also exceed the common budget together. -/
theorem per_factor_saving_le (N : ℕ) :
    (∑ q ∈ live N, ∑ t ∈ factors N (N-q), max (fee t - positive N (N-q)) 0) ≤
      saving N := by
  refine sum_le_sum fun q _ => ?_
  let m := N-q
  calc
    _ = pay (charge N) m - capped N m (positive N m) := by
      rw [pay_eq_sum, capped, ← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      rcases le_total (fee t) (positive N m) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), min_eq_right h, sub_self]
      · rw [max_eq_left (sub_nonneg.mpr h), min_eq_left h]
    _ ≤ pay (charge N) m - min (positive N m) (pay (charge N) m) :=
      sub_le_sub_left (min_le_capped N m) _
    _ = max (pay (charge N) m - positive N m) 0 := by
      rcases le_total (positive N m) (pay (charge N) m) with h | h
      · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      · rw [min_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]

theorem saving_pos_iff (N : ℕ) :
    0 < saving N ↔ ∃ q ∈ live N, positive N (N-q) < pay (charge N) (N-q) := by
  unfold saving
  rw [sum_pos_iff_of_nonneg (fun _ _ => le_max_right _ _)]
  simp only [lt_max_iff, lt_self_iff_false, or_false, sub_pos]

end Article169.V17
