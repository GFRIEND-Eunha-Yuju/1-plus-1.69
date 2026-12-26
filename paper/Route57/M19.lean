import Route57.Anchor57

/-! The logarithmic anchor refunds its own payment exactly. Its gain over
the fixed anchor can be measured using only singleton progression counts. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
open scoped Classical
namespace Article169.BM19
open Finset Sift Tables Base57 Anchor57
variable {N p r : ℕ}

/-- Price the selected prime at 0.178 plus its logarithmic size. -/
def boosted (N p : ℕ) : ℝ := ((start N p).card:ℝ) * (0.4725 - cost N p)

theorem band_size (hr : r ∈ J12a.band N 0) :
    ordinary ≤ V04.size N r ∧ V04.size N r < 0.105 := by
  obtain ⟨hl,he⟩ := mem_filter.mp hr
  obtain ⟨hpr,ha,hb⟩ := F18.mem_late.mp (mem_filter.mp hl).1
  have hn : (1:ℝ) < N := by
    have h : (r:ℝ) < (N:ℝ) ^ (0.2945:ℝ) := Nat.lt_ceil.mp hb
    by_contra! hN
    have h1 : (1:ℝ) < r := by exact_mod_cast hpr.one_lt
    exact (h1.trans h).not_ge
      (Real.rpow_le_one (Nat.cast_nonneg N) hN (by norm_num))
  constructor
  · have h : (N:ℝ) ^ ordinary ≤ r := Nat.ceil_le.mp ha
    have hl' := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hn) _) h
    rw [Real.log_rpow (zero_lt_one.trans hn)] at hl'
    exact (le_div_iff₀ (Real.log_pos hn)).mpr hl'
  · have h := Z18.below_next (show level N r < 24 by omega)
    rw [he] at h
    change Real.log r / Real.log N < (((21:ℚ)/200:ℚ):ℝ) at h
    unfold V04.size
    norm_num at h ⊢
    exact h

theorem start_size (hr : r ∈ start N p) :
    ordinary ≤ V04.size N r ∧ V04.size N r < 0.105 :=
  band_size (mem_filter.mp hr).1

theorem start_pay (hr : r ∈ start N p) : pay N r = 0.2945 - V04.size N r := by
  have h := (start_size hr).2
  exact max_eq_right (by unfold y; linarith)

theorem start_subset (hp : p < N) : start N p ⊆ (N-p).primeFactors := by
  intro q hq
  obtain ⟨hm,hd⟩ := mem_filter.mp hq
  have hpr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
  exact Nat.mem_primeFactors.mpr ⟨hpr,hd,Nat.sub_ne_zero_of_lt hp⟩

theorem side_eq (hp : p < N) (hr : r ∈ start N p) :
    side N p r = cost N p - pay N r := by
  rw [cost,← add_sum_erase _ (pay N) (start_subset hp hr),add_sub_cancel_left]
  rfl

/-- The original price refunds the marked prime once per anchor. -/
theorem weight_eq (hp : p < N) :
    weight N p = ((start N p).card:ℝ) * (0.265 - cost N p) +
      ∑ r ∈ start N p, pay N r := by
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [side_eq hp hr]
  ring

/-- An anchor with its own logarithmic size added has constant full credit. -/
theorem boosted_eq (hp : p < N) :
    boosted N p = ∑ r ∈ start N p, (0.178 + V04.size N r - side N p r) := by
  rw [boosted,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun r hr => ?_
  rw [side_eq hp hr,start_pay hr]
  ring

theorem boosted_gain (hp : p < N) :
    boosted N p = weight N p + ∑ r ∈ start N p, (V04.size N r - 0.087) := by
  rw [boosted_eq hp,Anchor57.weight,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  ring

/-- The gain per anchor is bounded away from zero even at the left endpoint. -/
theorem gain_lower (hp : p < N) :
    weight N p + ((start N p).card:ℝ) * (100/1149 - 0.087) ≤ boosted N p := by
  rw [boosted_gain hp,← nsmul_eq_mul,← sum_const]
  gcongr with r hr
  exact (start_size hr).1

theorem weight_lt_boosted (hp : p < N) (h : (start N p).Nonempty) :
    weight N p < boosted N p := by
  have hc : (0:ℝ) < (start N p).card := by exact_mod_cast card_pos.mpr h
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hc (by norm_num))) (gain_lower hp)

/-- Every anchor costs more than 0.1895 in the full payment. -/
theorem start_cost (hp : p < N) (h : (start N p).Nonempty) :
    ((start N p).card:ℝ) * 0.1895 < cost N p := by
  rw [← nsmul_eq_mul,← sum_const]
  refine lt_of_lt_of_le ?_ (sum_le_sum_of_subset_of_nonneg (f := pay N) (start_subset hp)
    (fun _ _ _ => le_max_left _ _))
  apply sum_lt_sum_of_nonempty h
  intro r hr
  rw [start_pay hr]
  linarith only [(start_size hr).2]

/-- With two or more anchors the best possible bound drops to 0.187. -/
theorem boosted_multiple (hp : p < N) (h : 2 ≤ (start N p).card) :
    boosted N p < 0.187 := by
  have hc : (2:ℝ) ≤ (start N p).card := by exact_mod_cast h
  have he := start_cost hp (card_pos.mp (by omega))
  unfold boosted
  nlinarith only [hc,he,mul_pos (show (0:ℝ) < (start N p).card by linarith)
    (sub_pos.mpr he),sq_nonneg (((start N p).card:ℝ) - 2)]

theorem boosted_lt (hp : p < N) : boosted N p < 0.283 := by
  by_cases h : 2 ≤ (start N p).card
  · exact (boosted_multiple hp h).trans (by norm_num)
  by_cases he : (start N p).card = 0
  · norm_num [boosted,he]
  have h1 : (start N p).card = 1 := by omega
  have hb := start_cost hp (card_pos.mp (by omega))
  norm_num [boosted,h1] at hb ⊢
  linarith

theorem boosted_le (hp : p ∈ V20.survivors N) : boosted N p ≤ 0.283 :=
  (boosted_lt (by have h := (mem_filter.mp hp).2.1; omega)).le

/-- The optimized weight still excludes three or more anchors. -/
theorem boosted_negative (hp : p < N) (h : 3 ≤ (start N p).card) :
    boosted N p < 0 := by
  have hc : (3:ℝ) ≤ (start N p).card := by exact_mod_cast h
  have he := start_cost hp (card_pos.mp (by omega))
  exact mul_neg_of_pos_of_neg (by linarith only [hc]) (by linarith only [hc,he])

/-- The upper endpoint of the extra gain per anchor is strict. -/
theorem gain_upper (hp : p < N) (h : (start N p).Nonempty) :
    boosted N p < Anchor57.weight N p + ((start N p).card:ℝ) * 0.018 := by
  rw [boosted_gain hp,← nsmul_eq_mul,← sum_const]
  gcongr with r hr
  linarith only [(start_size hr).2]

private theorem sub_lt (hp : p ∈ V20.survivors N) : p < N := by
  have h := (mem_filter.mp hp).2.1
  omega

/-- Every positive original survivor benefits strictly. -/
theorem survivor_gain (hp : p ∈ Anchor57.survivors N) :
    Anchor57.weight N p < boosted N p ∧ boosted N p < 0.283 := by
  obtain ⟨hc,hw⟩ := mem_filter.mp hp
  have h := sub_lt (mem_inter.mp hc).1
  refine ⟨weight_lt_boosted h ?_,boosted_lt h⟩
  by_contra! he
  simp [Anchor57.weight,he] at hw

/-- Only singleton progression counts are required to recover the exact gain. -/
theorem boosted_mass (N : ℕ) :
    (∑ p ∈ V20.survivors N, boosted N p) = Anchor57.mass N +
      ∑ r ∈ J12a.band N 0, (V04.size N r - 0.087) * S14.count N r := by
  rw [sum_congr rfl (fun p hp => boosted_gain (sub_lt hp)),sum_add_distrib,Anchor57.mass]
  congr 1
  simp only [start,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem mass_gain_lower (N : ℕ) :
    Anchor57.mass N + (100/1149 - 0.087) * (∑ r ∈ J12a.band N 0, S14.count N r) ≤
      ∑ p ∈ V20.survivors N, boosted N p := by
  rw [boosted_mass, mul_sum]
  gcongr with r hr
  · unfold S14.count
    positivity
  · exact (band_size hr).1

end Article169.BM19
