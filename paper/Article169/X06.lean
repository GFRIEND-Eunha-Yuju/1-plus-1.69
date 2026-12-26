import Article169.Quadratic

/-! Squared weight errors on the strict rows of the quadratic sieve.
The full outer set also contains primes above the square root. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
open scoped Classical
namespace Article169.X06
open Finset OffDiagonal U15 Real

variable {N : ℕ}

private theorem exp_quarter_bound {x : ℝ} (hx : 10^16 ≤ x) :
    x^2 * 10^100 ≤ 65 / 100 * exp (x / 4) := by
  have hx0 : 0 < x := by linarith
  have h8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10^16) hx 8
  have h10 : (x / 40)^10 ≤ exp (x / 4) := by
    calc
      _ ≤ exp (x / 40)^10 := pow_le_pow_left₀ (by positivity)
        (by linarith only [add_one_le_exp (x / 40)]) _
      _ = _ := by rw [← exp_nat_mul]; norm_num; ring_nf
  calc
    _ ≤ 65 / 100 * ((10^16 : ℝ)^8 / 40^10) * x^2 := by
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg x))
    _ ≤ 65 / 100 * (x^8 / 40^10) * x^2 := by gcongr
    _ = 65 / 100 * (x / 40)^10 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h10 (by norm_num)

/-- Even all the integers from one through the square root fit the budget. -/
theorem sqrt_mul_quarter (hn : threshold ≤ N) :
    (Nat.sqrt N : ℝ) * (N : ℝ) ^ (1/4 : ℝ) ≤ H N / 10^100 := by
  have hl := Sector.at_tower hn
  have hlog : 0 < log N := by linarith
  have hN := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg N)).mp hlog)
  have hs : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1/2 : ℝ) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, pow_one, sq] using
      (P17.ipow (r := Nat.sqrt N) (q := N) (a := 1) (b := 2) (by decide)).mpr
        (by simpa only [pow_one, sq] using Nat.sqrt_le N)
  have hq : log N ^ 2 * 10^100 ≤ 65 / 100 * (N : ℝ) ^ (1/4 : ℝ) := by
    rw [rpow_def_of_pos hN, mul_one_div]
    exact exp_quarter_bound hl
  unfold H
  rw [div_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (N : ℝ) ^ (1/2 : ℝ) * (N : ℝ) ^ (1/4 : ℝ) *
        (65 / 100 * (N : ℝ) ^ (1/4 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hs (by positivity)) hq (by positivity) (by positivity)
    _ = 65 / 100 * (N : ℝ) := by
      rw [mul_left_comm, ← rpow_add hN, ← rpow_add hN]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (Sector.cn N).le hN.le

/-- These are precisely the rows used in U15.count_eq and Quadratic.total. -/
theorem rows_card_mul_quarter (hn : threshold ≤ N) :
    ((rows N).card : ℝ) * (N : ℝ) ^ (1/4 : ℝ) ≤ H N / 10^100 := by
  have sub : rows N ⊆ Ioc 0 (Nat.sqrt N) := by
    intro r hr
    exact mem_Ioc.mpr ⟨(row_prime hr).pos,
      Nat.le_sqrt.mpr (by simpa [sq] using (mem_filter.mp hr).2.le)⟩
  have hc : (rows N).card ≤ Nat.sqrt N := by simpa using card_le_card sub
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans
    (sqrt_mul_quarter hn)

/-- Sharp uniform bound on any index set, including the full outer set. -/
theorem sum_sq_le_card_mul_quarter {s : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ r ∈ s, |w r| ≤ (N : ℝ) ^ (1/8 : ℝ)) :
    ∑ r ∈ s, w r ^ 2 ≤ (s.card : ℝ) * (N : ℝ) ^ (1/4 : ℝ) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun r hr => ?_
  calc
    _ = |w r| ^ 2 := (sq_abs _).symm
    _ ≤ ((N : ℝ) ^ (1/8 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hw r hr) _
    _ = _ := by rw [← rpow_mul_natCast (Nat.cast_nonneg N)]; norm_num

theorem sum_sq_rows (hn : threshold ≤ N) {w : ℕ → ℝ}
    (hw : ∀ r ∈ rows N, |w r| ≤ (N : ℝ) ^ (1/8 : ℝ)) :
    ∑ r ∈ rows N, w r ^ 2 ≤ H N / 10^100 :=
  (sum_sq_le_card_mul_quarter hw).trans (rows_card_mul_quarter hn)

/-- Charge only strict rows, without any support assumption on the weights. -/
theorem sum_sq_outer_cut (hn : threshold ≤ N) {w : ℕ → ℝ}
    (hw : ∀ r ∈ outer N, |w r| ≤ (N : ℝ) ^ (1/8 : ℝ)) :
    (∑ r ∈ outer N, if r ^ 2 < N then w r ^ 2 else 0) ≤ H N / 10^100 := by
  rw [← sum_filter]
  exact sum_sq_rows hn (fun r hr => hw r (mem_filter.mp hr).1)

theorem sum_sq_outer_of_support (hn : threshold ≤ N) {w : ℕ → ℝ}
    (hw : ∀ r ∈ outer N, |w r| ≤ (N : ℝ) ^ (1/8 : ℝ))
    (hz : ∀ r ∈ outer N, N ≤ r ^ 2 → w r = 0) :
    ∑ r ∈ outer N, w r ^ 2 ≤ H N / 10^100 := by
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (sum_sq_outer_cut hn hw)
  intro r hr
  split
  · rfl
  · rename_i h
    simp [hz r hr (le_of_not_gt h)]

private theorem pi_le_outer (hn : threshold ≤ N) :
    N.primeCounting ≤ (outer N).card + Nat.sqrt N + 1 := by
  have hlog := Sector.at_tower hn
  have hN := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg N)).mp
    (show 0 < log N by linarith))
  have sub : N.primesLE ⊆ (outer N ∪ Ioc 0 (Nat.sqrt N)) ∪ {N} := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    rcases hle.eq_or_lt with h | h
    · exact mem_union_right _ (mem_singleton.mpr h)
    apply mem_union_left
    by_cases hcut : 0.41175 * log N < log p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h, hpr⟩, hcut⟩)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hs : (p : ℝ)^2 ≤ N := by
      apply (log_le_log_iff (by positivity) hN).mp
      rw [log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [hlog, le_of_not_gt hcut]
    exact mem_union_right _ (mem_Ioc.mpr ⟨hpr.pos, Nat.le_sqrt.mpr
      (by simpa only [sq] using (show p^2 ≤ N by exact_mod_cast hs))⟩)
  have hc := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  simpa [Nat.primesLE_card_eq_primeCounting] using hc

/-- At small singular series the full outer set exceeds the budget even at unit weight. -/
theorem outer_card_gt (hn : threshold ≤ N) (hc : CN N ≤ 2) :
    H N / 10^100 < ((outer N).card : ℝ) := by
  have hl := Sector.at_tower hn
  have hlog : 0 < log N := by linarith
  have hN := (log_pos_iff (Nat.cast_nonneg N)).mp hlog
  have hn4 := tower_facts.2.1.trans hn
  have h1 : (1 : ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr (show 1 * 1 ≤ N by omega))
  have hs : (Nat.sqrt N : ℝ) ≤ H N / 10^100 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_rpow hN.le (by norm_num : (0:ℝ) ≤ 1/4))).trans
      (sqrt_mul_quarter hn)
  have hpi : (N.primeCounting : ℝ) ≤ (outer N).card + (Nat.sqrt N : ℝ) + 1 := by
    exact_mod_cast pi_le_outer hn
  have hlarge : 6 < log 2 * log N * 10^100 := by
    have h2 : (1 : ℝ) / 2 ≤ log 2 := by linarith only [log_two_gt_d9]
    exact lt_of_lt_of_le (by norm_num : (6 : ℝ) < 1/2 * 10^16 * 10^100)
      (mul_le_mul_of_nonneg_right (mul_le_mul h2 hl (by norm_num) (by positivity)) (by positivity))
  have hlow : 3 * (H N / 10^100) < (N.primeCounting : ℝ) := by
    refine lt_of_lt_of_le ?_ (Chebyshev.pi_ge_of_four_le hn4)
    rw [H, div_div, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) hlog]
    calc
      _ ≤ 3 * (2 * (N : ℝ)) * log N := by gcongr
      _ = (N : ℝ) * log N * 6 := by ring
      _ < (N : ℝ) * log N * (log 2 * log N * 10^100) :=
        mul_lt_mul_of_pos_left hlarge (by positivity)
      _ = _ := by ring
  linarith only [hlow, h1, hs, hpi]

private theorem threshold_outer_gt :
    H threshold / 10^100 < ((outer threshold).card : ℝ) := by
  have hc : C2 ≤ 1 := by
    refine le_of_tendsto P13.product_converges.hasProd (Filter.Eventually.of_forall fun s => ?_)
    refine prod_le_one₀ (fun p _ => ?_) (fun p _ => ?_)
    · have hp : (2 : ℝ) < p.val := by exact_mod_cast p.property.2
      have h : 1 ≤ (p.val : ℝ) - 1 := by linarith
      exact sub_nonneg.mpr ((div_le_one (pow_pos (zero_lt_one.trans_le h) 2)).mpr (one_le_pow₀ h))
    · exact sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))
  apply outer_card_gt le_rfl
  rw [tower_facts.2.2.2]
  linarith only [hc]

theorem outer_card_counterexample :
    H threshold / 10^100 <
      ((outer threshold).card : ℝ) * (threshold : ℝ) ^ (1/4 : ℝ) := by
  have h : (1 : ℝ) ≤ threshold := by exact_mod_cast (le_trans (by decide : 1 ≤ 4) tower_facts.2.1)
  exact threshold_outer_gt.trans_le
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_rpow h (by norm_num)))

/-- Constant unit weights disprove the unconditional full outer sum estimate. -/
theorem outer_sum_sq_counterexample :
    ∃ w : ℕ → ℝ, (∀ r ∈ outer threshold, |w r| ≤ (threshold : ℝ) ^ (1/8 : ℝ)) ∧
      H threshold / 10^100 < ∑ r ∈ outer threshold, w r ^ 2 := by
  refine ⟨fun _ => 1, fun _ _ => ?_, ?_⟩
  · rw [abs_one]
    exact one_le_rpow (by exact_mod_cast (le_trans (by decide : 1 ≤ 4) tower_facts.2.1))
      (by norm_num)
  · simpa only [one_pow, sum_const, nsmul_eq_mul, mul_one] using threshold_outer_gt

end Article169.X06
