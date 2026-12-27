import Sieve74

/-! Recover the negative part of the clipped rank-four side prices.
Each side beyond 0.4 contributes, including both sides on a double hit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Side75A06
open Finset Sift Anchor57 BM19 Base59 R66A11 Charge55
variable {N p q : ℕ}

def big (N p : ℕ) := (rest N p).filter fun q ↦ 0.4 < V04.size N q
def hits (N : ℕ) : ℝ := ∑ p ∈ active N 4, ((big N p).card : ℝ)
def overshoot (N p : ℕ) : ℝ := ∑ q ∈ big N p, (V04.size N q - 0.4)
def gap (N p : ℕ) : ℝ := 1 - V04.size N (N-p)
def bonus (N p : ℕ) : ℝ :=
  22 / 849 * ((big N p).card : ℝ) + (1000 / 283) * (gap N p + overshoot N p)

theorem cap_bounds (hp : p ∈ active N 4) :
    0.178 + ordinary ≤ cap N p ∧ cap N p < 0.283 := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have h := start_size (show r ∈ start N p by simp [hr])
  rw [cap,hr,sum_singleton]
  exact ⟨add_le_add le_rfl h.1, by linarith only [h.2]⟩

private theorem cap_pos (hp : p ∈ active N 4) : 0 < cap N p :=
  lt_of_lt_of_le (by norm_num [ordinary]) (cap_bounds hp).1

private theorem gap_pos (hp : p ∈ active N 4) : 0 < gap N p :=
  sub_pos.mpr (BP19.size_lt_one (mem_filter.mp (R64A06.active_positive hp)).1)

private theorem over_nonneg (N p : ℕ) : 0 ≤ overshoot N p :=
  sum_nonneg fun _ hq ↦ (sub_pos.mpr (mem_filter.mp hq).2).le

theorem bonus_gt (hp : p ∈ active N 4) :
    22 / 849 * ((big N p).card : ℝ) < bonus N p :=
  lt_add_of_pos_right _ (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg
    (gap_pos hp) (over_nonneg N p)))

def clip (N q : ℕ) : ℝ := max 0 (R66A12.high N q - 0.2945 / 3)

theorem clipped_mass (N p : ℕ) :
    11 / 1500 * ((big N p).card : ℝ) + overshoot N p ≤ ∑ q ∈ rest N p, clip N q := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show big N p ⊆ rest N p from filter_subset _ _) (f := clip N)
    (fun _ _ _ ↦ le_max_left _ _))
  rw [overshoot, mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  have h : V04.size N q - 0.2945 ≤ R66A12.high N q := le_max_right _ _
  have hc : R66A12.high N q - 0.2945 / 3 ≤ clip N q := le_max_right _ _
  linarith only [h,hc]

/-- Keep the full size deviation as well as all the overshoot beyond 0.4. -/
theorem row_bonus (hp : p ∈ active N 4) : bonus N p < R70A04.surplus N p := by
  have hb : 0 < bonus N p :=
    lt_of_le_of_lt (by positivity) (bonus_gt hp)
  change bonus N p < (gap N p + ∑ q ∈ rest N p, clip N q) / cap N p
  rw [lt_div_iff₀ (cap_pos hp)]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (cap_bounds hp).2 hb) ?_
  unfold bonus
  linarith only [clipped_mass N p]

theorem side_bonus (hp : p ∈ active N 4) (hq : q ∈ rest N p)
    (hs : 0.4 < V04.size N q) :
    22 / 849 + (1000 / 283) * (gap N p + (V04.size N q - 0.4)) <
      R70A04.surplus N p := by
  have h : q ∈ big N p := mem_filter.mpr ⟨hq,hs⟩
  have hc : (1:ℝ) ≤ (big N p).card := by exact_mod_cast card_pos.mpr ⟨q,h⟩
  have ho : V04.size N q - 0.4 ≤ overshoot N p :=
    single_le_sum (f := fun r ↦ V04.size N r - 0.4)
      (fun _ hr ↦ (sub_pos.mpr (mem_filter.mp hr).2).le) h
  refine lt_of_le_of_lt ?_ (row_bonus hp)
  unfold bonus
  linarith only [hc,ho]

theorem surplus_lower (N : ℕ) :
    22 / 849 * hits N + (1000 / 283) * (∑ p ∈ active N 4, (gap N p + overshoot N p)) ≤
      ∑ p ∈ active N 4, R70A04.surplus N p := by
  rw [hits,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hp ↦ (row_bonus hp).le

theorem surplus_strict (ha : (active N 4).Nonempty) :
    22 / 849 * hits N + (1000 / 283) * (∑ p ∈ active N 4, (gap N p + overshoot N p)) <
      Panel74.surplus N := by
  rw [Panel74.surplus,hits,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_lt_sum_of_nonempty ha fun _ hp ↦ row_bonus hp

private theorem balance (hp : p ∈ active N 4) :
    boosted N p + gap N p + BP19.excess N p = 0.2945 := by
  have h := BP19.point (mem_filter.mp (R64A06.active_positive hp)).1
  rw [(mem_filter.mp hp).2,Nat.cast_ofNat] at h
  unfold gap
  linarith only [h]

private theorem boost_pos (hp : p ∈ active N 4) : 0 < boosted N p :=
  (mem_filter.mp (R64A06.active_positive hp)).2

theorem side_lt (hp : p ∈ active N 4) (hq : q ∈ rest N p) :
    V04.size N q + boosted N p + gap N p ≤ 0.589 ∧ V04.size N q < 0.589 := by
  have h : V04.size N q - 0.2945 ≤ BP19.excess N p :=
    (le_max_right _ _).trans (single_le_sum (f := R66A12.high N)
      (fun _ _ ↦ le_max_left _ _) (mem_sdiff.mp hq).1)
  constructor
  · linarith only [h,balance hp]
  · linarith only [h,balance hp,boost_pos hp,gap_pos hp]

/-- A hit consumes a full third of the available excess before its
clipped portion is credited. This is independent of the number of hits. -/
theorem joint_cap (hp : p ∈ active N 4) :
    boosted N p + R70A04.surplus N p * cap N p +
      589 / 6000 * ((big N p).card : ℝ) ≤ 0.2945 := by
  have h : (∑ q ∈ rest N p, clip N q) + 589 / 6000 * ((big N p).card : ℝ) ≤
      BP19.excess N p := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := R66A12.high N)
      (show rest N p ⊆ (N-p).primeFactors from sdiff_subset)
      (fun _ _ _ ↦ le_max_left _ _))
    rw [big,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    have hn : 0 ≤ R66A12.high N q := le_max_left _ _
    have hs : V04.size N q - 0.2945 ≤ R66A12.high N q := le_max_right _ _
    unfold clip
    split_ifs with hq
    · rw [max_eq_right (by linarith only [hs,hq] : 0 ≤ R66A12.high N q - 0.2945 / 3)]
      linarith
    · rw [add_zero]
      exact max_le hn (by linarith)
  rw [R70A04.surplus,div_mul_cancel₀ _ (cap_pos hp).ne']
  change boosted N p + (gap N p + ∑ q ∈ rest N p, clip N q) + _ ≤ _
  linarith only [h,balance hp]

theorem hits_le_two (hp : p ∈ active N 4) : (big N p).card ≤ 2 := by
  have h : ((big N p).card : ℝ) < 3 := by
    linarith only [joint_cap hp, boost_pos hp, mul_pos (R70A04.surplus_pos hp) (cap_pos hp)]
  have hn : (big N p).card < 3 := by exact_mod_cast h
  omega

theorem surplus_cap (hp : p ∈ active N 4) (hb : (big N p).Nonempty) :
    R70A04.surplus N p < (589 / 3000) / (0.178 + ordinary) := by
  have hc : (1:ℝ) ≤ (big N p).card := by exact_mod_cast card_pos.mpr hb
  rw [lt_div_iff₀ (by norm_num [ordinary] : 0 < 0.178 + ordinary)]
  have hm := mul_le_mul_of_nonneg_left (cap_bounds hp).1 (R70A04.surplus_pos hp).le
  linarith only [hm,hc,joint_cap hp,boost_pos hp]

/-- Fee cap retaining the multiplicity and actual side deviations. -/
theorem weight_cap (hp : p ∈ active N 4) :
    boosted N p / cap N p ≤
      (0.2945 - 0.1055 * ((big N p).card : ℝ) - gap N p - overshoot N p) /
        (0.178 + ordinary) := by
  refine le_trans (div_le_div_of_nonneg_left (boost_pos hp).le
    (by norm_num [ordinary]) (cap_bounds hp).1) ?_
  refine div_le_div_of_nonneg_right ?_ (by norm_num [ordinary])
  have h := joint_cap hp
  rw [R70A04.surplus,div_mul_cancel₀ _ (cap_pos hp).ne'] at h
  change boosted N p + (gap N p + ∑ q ∈ rest N p, clip N q) + _ ≤ _ at h
  linarith only [h,clipped_mass N p]

theorem weight_lt (hp : p ∈ active N 4) (hb : (big N p).Nonempty) :
    boosted N p / cap N p < 0.189 / (0.178 + ordinary) := by
  have hc : (1:ℝ) ≤ (big N p).card := by exact_mod_cast card_pos.mpr hb
  apply lt_of_le_of_lt (weight_cap hp)
  exact div_lt_div_of_pos_right (by linarith only [hc, gap_pos hp, over_nonneg N p])
    (by norm_num [ordinary])


/-- Two large sides force the anchor below 0.095 because the third side
still costs at least 0.105 of logarithmic mass. -/
theorem double_cap (hp : p ∈ active N 4) (hk : (big N p).card = 2) :
    cap N p < 0.273 := by
  have hc := (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  have hs : (∑ q ∈ rest N p, V04.size N q) =
      V04.size N (N-p) - ∑ r ∈ start N p, V04.size N r := by
    rw [rest,sum_sdiff_eq_sub (start_subset (BP01.active_data hp).1),
      (BG19.clean_sizes hc).2]
  have hb : 0.295 * ((big N p).card : ℝ) ≤
      ∑ q ∈ rest N p, (V04.size N q - 0.105) := by
    rw [big,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_le_sum fun q hq ↦ ?_
    have h := BP02.rest_lower hp hq
    unfold shifted at h
    split_ifs with ht <;> linarith
  have hr : (rest N p).card = 3 := BP01.rest_card hp
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hs,hk,hr] at hb
  push_cast at hb
  unfold cap
  linarith only [hb,BP19.size_lt_one (mem_filter.mp (R64A06.active_positive hp)).1]

def extra (N p : ℕ) : ℝ :=
  if (big N p).card = 2 then 44 / 819 - 44 / 849 else 0

theorem double_bonus (hp : p ∈ active N 4) :
    bonus N p + extra N p < R70A04.surplus N p := by
  unfold extra
  split_ifs with hk
  · have hh := clipped_mass N p
    have hb := bonus_gt hp
    rw [hk,Nat.cast_ofNat] at hh hb
    have hpos : 0 < bonus N p + (44 / 819 - 44 / 849) := by linarith only [hb]
    change _ < (gap N p + ∑ q ∈ rest N p, clip N q) / cap N p
    rw [lt_div_iff₀ (cap_pos hp)]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (double_cap hp hk) hpos) ?_
    rw [bonus,hk,Nat.cast_ofNat]
    linarith only [hh, gap_pos hp, over_nonneg N p]
  · rw [add_zero]
    exact row_bonus hp

def doubles (N : ℕ) := (active N 4).filter fun p ↦ (big N p).card = 2
def credit (N : ℕ) : ℝ :=
  22 / 849 * hits N + (44 / 819 - 44 / 849) * ((doubles N).card : ℝ) +
    (1000 / 283) * (∑ p ∈ active N 4, (gap N p + overshoot N p))

theorem credit_eq (N : ℕ) :
    credit N = ∑ p ∈ active N 4, (bonus N p + extra N p) := by
  unfold credit doubles hits bonus extra
  conv_rhs => rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
       ← mul_sum,← mul_sum]
  ring

theorem surplus_credit (N : ℕ) :
    credit N ≤ ∑ p ∈ active N 4, R70A04.surplus N p := by
  rw [credit_eq]
  exact sum_le_sum fun _ hp ↦ (double_bonus hp).le

theorem surplus_credit_strict (h : (active N 4).Nonempty) :
    credit N < Panel74.surplus N := by
  rw [credit_eq,Panel74.surplus]
  exact sum_lt_sum_of_nonempty h fun _ hp ↦ double_bonus hp

theorem rank_four_fee (hn : threshold ≤ N) :
    rankWeight N 4 + R66A12.refund N (R70A04.overlap N) + credit N ≤
      R66A12.bill N (R70A04.price N) :=
  (add_le_add le_rfl (surplus_credit N)).trans (R70A04.split hn).2

theorem price (hn : threshold ≤ N) (he : Even N) :
    Rank70.debit N + credit N ≤ Reduction74.cost N + 0.005440019503287 * H N +
      (41/566 + 589/2547) * totalErr N := by
  have hs : credit N ≤ Panel74.surplus N := surplus_credit N
  unfold Reduction74.cost
  linarith only [Rank70.debit_le hn,Panel74.priced hn he,Refund74.analytic hn he,hs]

theorem floor_count (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.618583939465748 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N + credit N <
        (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  linarith only [Sieve74.rank_floor hn he,price hn he]

/-- The relative refund is independent of the anchor. At one hit the
numerator exceeds 11/1500 while the weight numerator is below 0.189.
At two hits these bounds become 22/1500 and 0.0835 respectively. -/
def rate (N p : ℕ) : ℝ :=
  if (big N p).card = 2 then 88 / 501
  else if (big N p).card = 1 then 22 / 567 else 0

theorem relative_bonus (hp : p ∈ active N 4) :
    rate N p * (boosted N p / cap N p) < R70A04.surplus N p := by
  have h := joint_cap hp
  rw [R70A04.surplus,div_mul_cancel₀ _ (cap_pos hp).ne'] at h
  change boosted N p + (gap N p + ∑ q ∈ rest N p, clip N q) + _ ≤ _ at h
  have hs := clipped_mass N p
  rw [← mul_div_assoc]
  change _ / cap N p < (gap N p + ∑ q ∈ rest N p, clip N q) / cap N p
  apply div_lt_div_of_pos_right _ (cap_pos hp)
  unfold rate
  split_ifs with h₂ h₁
  · rw [h₂,Nat.cast_ofNat] at h hs
    linarith only [h,hs,gap_pos hp,over_nonneg N p]
  · rw [h₁,Nat.cast_one] at h hs
    linarith only [h,hs,gap_pos hp,over_nonneg N p]
  · rw [zero_mul]
    exact add_pos_of_pos_of_nonneg (gap_pos hp) (sum_nonneg fun _ _ ↦ le_max_left _ _)

/-- Choose the larger certified refund per row before summing. -/
def best (N : ℕ) : ℝ := ∑ p ∈ active N 4,
  max (bonus N p + extra N p) (rate N p * (boosted N p / cap N p))

theorem credit_le_best (N : ℕ) : credit N ≤ best N := by
  rw [credit_eq]
  exact sum_le_sum fun _ _ ↦ le_max_left _ _

theorem best_le_surplus (N : ℕ) : best N ≤ Panel74.surplus N :=
  sum_le_sum fun _ hp ↦ (max_lt (double_bonus hp) (relative_bonus hp)).le

theorem fee_weighted (hn : threshold ≤ N) :
    (∑ p ∈ active N 4, (1 + rate N p) * (boosted N p / cap N p)) +
      R66A12.refund N (R70A04.overlap N) ≤ R66A12.bill N (R70A04.price N) := by
  have h := sum_le_sum (s := active N 4) fun _ hp ↦ (relative_bonus hp).le
  simp only [add_mul, one_mul, sum_add_distrib]
  rw [← rankWeight]
  linarith only [h,(R70A04.split hn).2]

theorem floor_best (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.618583939465748 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N + best N <
        (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  unfold Reduction74.cost
  linarith only [Sieve74.rank_floor hn he,Rank70.debit_le hn,Panel74.priced hn he,
    Refund74.analytic hn he,best_le_surplus N]

theorem surplus_upper (ha : (active N 4).Nonempty) :
    (0.178 + ordinary) * Panel74.surplus N + 589 / 6000 * hits N <
      0.2945 * ((active N 4).card : ℝ) := by
  rw [Panel74.surplus,hits,mul_sum,mul_sum,← sum_add_distrib,
    mul_comm (0.2945 : ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_lt_sum_of_nonempty ha fun p hp ↦ ?_
  have h := mul_le_mul_of_nonneg_right (cap_bounds hp).1 (R70A04.surplus_pos hp).le
  linarith only [h,joint_cap hp,boost_pos hp]

#print axioms weight_lt
#print axioms side_lt
#print axioms surplus_cap
#print axioms surplus_credit_strict
#print axioms rank_four_fee
#print axioms floor_count
#print axioms fee_weighted
#print axioms floor_best
#print axioms surplus_upper
end Article169.Side75A06
