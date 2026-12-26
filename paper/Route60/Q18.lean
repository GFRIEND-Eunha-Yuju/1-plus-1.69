import Route60.Base60

/-! Exact rank support and signed logarithmic weights for the single-anchor sum.
All identities hold for every N, including when the support is empty. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
open scoped Classical

namespace Article169.BQ18
open Finset Anchor57 Base59 BM19 Shift59 V04
variable {N p q j : ℕ}

private theorem below (hp : p ∈ single N) : p < N := by
  have hm := (mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1).2.1
  omega

/-- Every non-anchor prime lies on or above the first edge, even at negative weight. -/
theorem side_floor (hp : p ∈ single N) (hq : q ∈ rest N p) : 0.105 ≤ size N q := by
  obtain ⟨hu,hr⟩ := mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1
  have he : start N p = (N-p).primeFactors.filter fun r ↦ Tables.level N r = 0 :=
    (J12a.band_hits (by decide) hu hr).symm
  obtain ⟨hm,ha⟩ := mem_sdiff.mp hq
  rw [he,mem_filter,and_iff_right hm,Q01.level_zero_iff] at ha
  change ¬ size N q < 21/200 at ha
  linarith only [ha]

theorem anchor_range (hp : p ∈ single N) :
    100/1149 ≤ BN19.anchorSum N p ∧ BN19.anchorSum N p < 0.105 := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hp).2
  rw [BN19.anchorSum,hr,sum_singleton]
  exact start_size (show r ∈ start N p by simp [hr])

/-- The exponent sum is the actual complement exponent, strictly below one. -/
theorem exponents (hp : p ∈ single N) :
    (rest N p).card + 1 = (N-p).primeFactorsList.length ∧
    BN19.anchorSum N p + (∑ q ∈ rest N p, size N q) = size N (N-p) ∧
    size N (N-p) < 1 := by
  obtain ⟨hc,ha⟩ := mem_filter.mp hp
  obtain ⟨hk,hs⟩ := BG19.clean_sizes hc
  have hsub := start_subset (below hp)
  have hle := card_le_card hsub
  rw [ha,hk] at hle
  rw [rest,card_sdiff_of_subset hsub,hk,ha,sum_sdiff_eq_sub hsub,hs,BN19.anchorSum]
  exact ⟨Nat.sub_add_cancel hle,add_sub_cancel _ _,BP19.size_lt_one hp⟩

/-- Nine side primes would already consume more than one together with the anchor. -/
theorem single_rank (hp : p ∈ single N) : (N-p).primeFactorsList.length ≤ 9 := by
  obtain ⟨hk,hs,ht⟩ := exponents hp
  have h : (∑ _q ∈ rest N p, (0.105:ℝ)) ≤ ∑ q ∈ rest N p, size N q :=
    sum_le_sum fun _ hq ↦ side_floor hp hq
  rw [sum_const,nsmul_eq_mul] at h
  by_contra! he
  have hn : (9:ℝ) ≤ (rest N p).card := by
    exact_mod_cast (show 9 ≤ (rest N p).card by omega)
  linarith only [h,hs,ht,hn,(anchor_range hp).1]

theorem support (N : ℕ) : ∀ p ∈ Shift59.long N,
    3 ≤ (N-p).primeFactorsList.length ∧ (N-p).primeFactorsList.length ≤ 9 := by
  intro p hp
  obtain ⟨hs,hk⟩ := mem_filter.mp hp
  exact ⟨hk,single_rank hs⟩

/-- Reserve the anchor and every other side exponent before bounding one side. -/
theorem side_budget (hp : p ∈ single N) (hq : q ∈ rest N p) :
    100/1149 + size N q + (((rest N p).card:ℝ) - 1) * 0.105 ≤ size N (N-p) := by
  have hc : 1 ≤ (rest N p).card := card_pos.mpr ⟨q,hq⟩
  have hl : (∑ _r ∈ (rest N p).erase q, (0.105:ℝ)) ≤
      ∑ r ∈ (rest N p).erase q, size N r :=
    sum_le_sum fun _ hr ↦ side_floor hp (mem_of_mem_erase hr)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hq,Nat.cast_sub hc,Nat.cast_one] at hl
  have he := (exponents hp).2.1
  rw [← add_sum_erase _ (size N) hq] at he
  linarith only [he,hl,(anchor_range hp).1]

private theorem no_excess (h : ∀ q ∈ rest N p, size N q ≤ 0.2945) :
    BP19.excess N p = 0 := by
  refine sum_eq_zero fun q hq ↦ max_eq_left (sub_nonpos.mpr ?_)
  by_cases ha : q ∈ start N p
  · exact (start_size ha).2.le.trans (by norm_num)
  exact h q (mem_sdiff.mpr ⟨hq,ha⟩)

/-- At ranks eight and nine the excess vanishes. No factor reaches the cutoff. -/
theorem high_exponents (hp : p ∈ single N) (hj : 8 ≤ (N-p).primeFactorsList.length) :
    (∀ q ∈ (N-p).primeFactors, size N q < 0.2945) ∧ BP19.excess N p = 0 := by
  have hk := (exponents hp).1
  have hl : (7:ℝ) ≤ (rest N p).card := by
    exact_mod_cast (show 7 ≤ (rest N p).card by omega)
  have h : ∀ q ∈ rest N p, size N q < 0.2945 := by
    intro q hq
    linarith only [side_budget hp hq,hl,BP19.size_lt_one hp]
  refine ⟨fun q hq ↦ ?_,no_excess fun q hq ↦ (h q hq).le⟩
  by_cases ha : q ∈ start N p
  · exact (start_size ha).2.trans (by norm_num)
  exact h q (mem_sdiff.mpr ⟨hq,ha⟩)

/-- Signed rank fibres are selected before testing the sign of the weight. -/
def row (N j : ℕ) := (single N).filter fun p ↦ (N-p).primeFactorsList.length = j

theorem empty_above (N : ℕ) (hj : 9 < j) : row N j = ∅ := by
  refine filter_eq_empty_iff.mpr fun _ hp he ↦ ?_
  exact hj.not_ge (he ▸ single_rank hp)

theorem sum_ranks (N : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ long N, f p) = ∑ j ∈ Icc 3 9, ∑ p ∈ row N j, f p := by
  unfold long row
  rw [sum_fiberwise_eq_sum_filter (g := fun p ↦ (N-p).primeFactorsList.length)]
  refine sum_congr (filter_congr fun _ hp ↦ ?_) fun _ _ ↦ rfl
  rw [mem_Icc,and_iff_left (single_rank hp)]

theorem long_card (N : ℕ) :
    (long N).card = ∑ j ∈ Icc 3 9, (row N j).card := by
  have h := sum_ranks N (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

theorem net_eq (N : ℕ) : Base59.net N = ∑ j ∈ Icc 3 9, Base59.loss N j :=
  sum_ranks N (boosted N)

theorem shifted_eq (N : ℕ) (v : ℝ) :
    shiftedNet N v =
      ∑ j ∈ Icc 3 9, (Base59.loss N j + v * ((row N j).card : ℝ)) := by
  rw [shiftedNet,sum_ranks]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]
  rfl

/-- The shift cancels the anchor's fixed payment. Every side prime pays
its exponent deficit below the cutoff, regardless of the final sign. -/
theorem side_weight (hp : p ∈ single N) :
    boosted N p + 0.2945 = 0.4725 + BN19.anchorSum N p -
      ∑ q ∈ rest N p, max 0 (0.2945 - size N q) := by
  have he : (∑ q ∈ rest N p, Base57.pay N q) =
      Base57.cost N p - (0.2945 - BN19.anchorSum N p) := by
    obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hp).2
    have hm : r ∈ start N p := by simp [hr]
    rw [rest,sum_sdiff_eq_sub (start_subset (below hp)),BN19.anchorSum,hr,sum_singleton,
      sum_singleton,start_pay hm]
    rfl
  change _ = 0.4725 + BN19.anchorSum N p - ∑ q ∈ rest N p, Base57.pay N q
  rw [he,boosted,(mem_filter.mp hp).2,Nat.cast_one,one_mul]
  ring

/-- Exact prime and exponent data for the two through eight side factors.
The left endpoint of the first band is included. -/
theorem geometry (hp : p ∈ long N) :
    ∃ r : ℕ, start N p = {r} ∧ r.Prime ∧ N-p = r * ∏ q ∈ rest N p, q ∧
      100/1149 ≤ size N r ∧ size N r < 0.105 ∧ (rest N p).card ∈ Icc 2 8 ∧
      (∀ q ∈ rest N p, q.Prime ∧ 0.105 ≤ size N q) ∧
      size N r + (∑ q ∈ rest N p, size N q) = size N (N-p) ∧ size N (N-p) < 1 ∧
      boosted N p + 0.2945 = 0.4725 + size N r -
        ∑ q ∈ rest N p, max 0 (0.2945 - size N q) := by
  have hs := (mem_filter.mp hp).1
  obtain ⟨hc,ha⟩ := mem_filter.mp hs
  obtain ⟨hv,he⟩ := mem_inter.mp hc
  have hsf := (Exceptions.conditions he (mem_filter.mp hv).2).2.2.2.2
  obtain ⟨r,hr⟩ := card_eq_one.mp ha
  have hm : r ∈ start N p := by simp [hr]
  have hd := start_subset (below hs) hm
  have hb := start_size hm
  obtain ⟨hl,hu⟩ := support N p hp
  obtain ⟨hk,ht,hlt⟩ := exponents hs
  have hw := side_weight hs
  rw [BN19.anchorSum,hr,sum_singleton] at ht hw
  refine ⟨r,hr,Nat.prime_of_mem_primeFactors hd,?_,hb.1,hb.2,mem_Icc.mpr (by omega),
    fun _ hq ↦ ⟨BP01.prime_of_mem_rest hq,side_floor hs hq⟩,ht,hlt,hw⟩
  rw [rest,hr]
  exact (Nat.prod_primeFactors_of_squarefree hsf).symm.trans
    (prod_eq_mul_prod_sdiff_singleton_of_mem hd (fun a ↦ a))

theorem signed_exponents (N : ℕ) :
    shiftedNet N 0.2945 = ∑ j ∈ Icc 3 9, ∑ p ∈ row N j,
      (0.4725 + BN19.anchorSum N p - ∑ q ∈ rest N p, max 0 (0.2945 - size N q)) := by
  rw [shiftedNet,sum_ranks]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ hp ↦ side_weight (mem_filter.mp hp).1

/-- Original all-factor form of the signed sum. -/
theorem full_exponents (N : ℕ) :
    shiftedNet N 0.2945 = ∑ j ∈ Icc 3 9, ∑ p ∈ row N j,
      (0.767 - ∑ q ∈ (N-p).primeFactors, max 0 (0.2945 - size N q)) := by
  rw [shiftedNet,sum_ranks]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun p hp ↦ ?_
  change boosted N p + 0.2945 = 0.767 - Base57.cost N p
  rw [boosted,(mem_filter.mp (mem_filter.mp hp).1).2,Nat.cast_one]
  ring

/-- The loss from replacing the total exponent by one is added to the sum
of all excesses above the payment cutoff. -/
def gap (N p : ℕ) := 1 - size N (N-p) + BP19.excess N p

theorem gap_pos (hp : p ∈ single N) : 0 < gap N p :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr (BP19.size_lt_one hp)) (BP19.excess_nonneg N p)

/-- Subtract j in the reals, so ranks seven through nine retain the full sign. -/
theorem rank_weight (hp : p ∈ row N j) :
    boosted N p + 0.2945 = 0.2945 * (6 - (j:ℝ)) - gap N p := by
  obtain ⟨hs,hj⟩ := mem_filter.mp hp
  rw [BP19.point hs,hj,gap]
  ring

theorem rank_sum (N : ℕ) :
    shiftedNet N 0.2945 = ∑ j ∈ Icc (3:ℕ) 9,
      (0.2945 * (6 - (j:ℝ)) * ((row N j).card:ℝ) - ∑ p ∈ row N j, gap N p) := by
  rw [shiftedNet,sum_ranks]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_congr rfl (fun _ hp ↦ rank_weight hp),sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]

theorem charge_eq (N : ℕ) :
    Base60.charge N = 0.5775 * ((Band59.short N).card:ℝ) +
      ∑ j ∈ Icc 3 9, (Base59.loss N j + 0.2945 * ((row N j).card:ℝ)) := by
  rw [Base60.charge,shifted_eq]

/-- At rank six the linear term is zero and the remaining loss is strictly positive. -/
theorem from_six (hp : p ∈ row N j) (hj : 6 ≤ j) : boosted N p + 0.2945 < 0 := by
  have h : (6:ℝ) ≤ j := by exact_mod_cast hj
  rw [rank_weight hp]
  linarith only [h,gap_pos (mem_filter.mp hp).1]

theorem retained_rank (hp : p ∈ long N) (hr : p ∈ retained N) :
    3 ≤ (N-p).primeFactorsList.length ∧ (N-p).primeFactorsList.length ≤ 5 := by
  refine ⟨(support N p hp).1,?_⟩
  by_contra! h
  have hm : p ∈ row N (N-p).primeFactorsList.length := mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩
  exact (from_six hm h).asymm (mem_filter.mp hr).2

/-- Every side deduction is at most 0.1895. -/
theorem side_cap (hp : p ∈ single N) (hq : q ∈ rest N p) :
    max 0 (0.2945 - size N q) ≤ 0.1895 :=
  max_le (by norm_num) (by linarith only [side_floor hp hq])

theorem three_pos (hp : p ∈ row N 3) : 0 < boosted N p + 0.2945 := by
  obtain ⟨hs,hj⟩ := mem_filter.mp hp
  have hk := (exponents hs).1
  have hc : (rest N p).card = 2 := by omega
  have hu : (∑ q ∈ rest N p, max 0 (0.2945 - size N q)) ≤
      ∑ _q ∈ rest N p, (0.1895:ℝ) := sum_le_sum fun _ hq ↦ side_cap hs hq
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat] at hu
  rw [side_weight hs]
  linarith only [hu,(anchor_range hs).1]

/-- At rank four one free side prime leaves at most two payments. If all
three pay, the exact sign depends only on the total exponent. -/
theorem four_pos (hp : p ∈ row N 4) :
    0 < boosted N p + 0.2945 ↔ 0.411 < size N (N-p) := by
  obtain ⟨hs,hj⟩ := mem_filter.mp hp
  have hw := rank_weight hp
  rw [gap,Nat.cast_ofNat] at hw
  constructor
  · intro h
    linarith only [hw,h,BP19.excess_nonneg N p]
  intro ht
  by_cases he : ∀ q ∈ rest N p, size N q ≤ 0.2945
  · linarith only [hw,ht,no_excess he]
  push Not at he
  obtain ⟨q,hq,hu⟩ := he
  have hk := (exponents hs).1
  have hc : ((rest N p).erase q).card = 2 := by rw [card_erase_of_mem hq]; omega
  have h : (∑ r ∈ (rest N p).erase q, max 0 (0.2945 - size N r)) ≤
      ∑ _r ∈ (rest N p).erase q, (0.1895:ℝ) :=
    sum_le_sum fun _ hr ↦ side_cap hs (mem_of_mem_erase hr)
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat] at h
  rw [side_weight hs,← add_sum_erase _ _ hq,max_eq_left (sub_nonpos.mpr hu.le)]
  linarith only [h,(anchor_range hs).1]

/-- Exact positive support at every N. In particular, equality at either
of the two sign thresholds is excluded. -/
theorem retained_iff (hp : p ∈ long N) :
    p ∈ retained N ↔
      (N-p).primeFactorsList.length = 3 ∨
      ((N-p).primeFactorsList.length = 4 ∧ 0.411 < size N (N-p)) ∨
      ((N-p).primeFactorsList.length = 5 ∧ 0.7055 + BP19.excess N p < size N (N-p)) := by
  obtain ⟨hs,hl⟩ := mem_filter.mp hp
  have hm : p ∈ row N (N-p).primeFactorsList.length := mem_filter.mpr ⟨hs,rfl⟩
  rw [retained,mem_filter,and_iff_right hs]
  by_cases h : 6 ≤ (N-p).primeFactorsList.length
  · have hn := (from_six hm h).not_gt
    have h3 : (N-p).primeFactorsList.length ≠ 3 := by omega
    have h4 : (N-p).primeFactorsList.length ≠ 4 := by omega
    have h5 : (N-p).primeFactorsList.length ≠ 5 := by omega
    simp [hn,h3,h4,h5]
  rcases (show (N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4 ∨
      (N-p).primeFactorsList.length = 5 by omega) with h3|h4|h5
  · rw [h3] at hm
    simp [h3,three_pos hm]
  · rw [h4] at hm
    simp [h4,four_pos hm]
  · rw [h5] at hm
    have hw := rank_weight hm
    rw [gap,Nat.cast_ofNat] at hw
    simp only [h5,show (5:ℕ) ≠ 3 by decide,show (5:ℕ) ≠ 4 by decide,false_and,false_or,
      true_and]
    constructor <;> intro ht <;> linarith only [hw,ht]

theorem expense_eq (N j : ℕ) :
    expense N j = ∑ p ∈ row N j, max (boosted N p + 0.2945) 0 := by
  have he : ((retained N).filter fun p ↦ (N-p).primeFactorsList.length = j) =
      (row N j).filter fun p ↦ 0 < boosted N p + 0.2945 := by
    ext p
    simp only [retained,row,mem_filter]
    tauto
  rw [expense,he,sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  split
  · exact (max_eq_left (le_of_lt ‹_›)).symm
  · exact (max_eq_right (le_of_not_gt ‹_›)).symm

theorem expense_zero (N : ℕ) (hj : 6 ≤ j) : expense N j = 0 := by
  rw [expense_eq]
  exact sum_eq_zero fun _ hp ↦ max_eq_right (from_six hp hj).le

/-- Only ranks four and five can contain both positive and negative terms. -/
def clipped (N j : ℕ) :=
  ∑ p ∈ row N j, max (gap N p - 0.2945 * (6 - (j:ℝ))) 0

theorem clipped_nonneg (N j : ℕ) : 0 ≤ clipped N j :=
  sum_nonneg fun _ _ ↦ le_max_right _ _

theorem row_balance (N j : ℕ) :
    (∑ p ∈ row N j, (boosted N p + 0.2945)) + clipped N j = expense N j := by
  rw [clipped,expense_eq,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [rank_weight hp,max_def,max_def]
  split_ifs <;> linarith

theorem clipped_three (N : ℕ) : clipped N 3 = 0 := by
  refine sum_eq_zero fun p hp ↦ max_eq_right ?_
  have h := three_pos hp
  rw [rank_weight hp] at h
  exact sub_nonpos.mpr (sub_pos.mp h).le

/-- Every term of these four ranks is a debit. The deficit of the total
exponent is retained even at rank six. -/
def tail (N : ℕ) := ∑ j ∈ Icc (6:ℕ) 9,
  (0.2945 * ((j:ℝ) - 6) * ((row N j).card:ℝ) + ∑ p ∈ row N j, gap N p)

theorem tail_eq (N : ℕ) :
    tail N = ∑ j ∈ Icc 6 9, clipped N j := by
  refine sum_congr rfl fun j hj ↦ ?_
  have he := row_balance N j
  rw [expense_zero N (mem_Icc.mp hj).1,
    sum_congr rfl (fun _ hp ↦ rank_weight hp),sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  linarith only [he]

theorem tail_nonneg (N : ℕ) : 0 ≤ tail N := by
  rw [tail_eq]
  exact sum_nonneg fun _ _ ↦ clipped_nonneg _ _

/-- Exact replacement for the positive-part truncation, for every N. -/
theorem truncation_eq (N : ℕ) :
    shiftedNet N 0.2945 + clipped N 4 + clipped N 5 + tail N =
      expense N 3 + expense N 4 + expense N 5 := by
  have h : shiftedNet N 0.2945 + (∑ j ∈ Icc 3 9, clipped N j) =
      ∑ j ∈ Icc 3 9, expense N j := by
    rw [shiftedNet,sum_ranks,← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ row_balance N j
  have he : Icc 3 9 = insert 3 (insert 4 (insert 5 (Icc 6 9 : Finset ℕ))) := by
    ext j
    simp only [mem_insert,mem_Icc]
    omega
  have hz : (∑ j ∈ Icc 6 9, expense N j) = 0 :=
    sum_eq_zero fun j hj ↦ expense_zero N (mem_Icc.mp hj).1
  rw [he,sum_insert (by simp),sum_insert (by simp),sum_insert (by simp),
    sum_insert (by simp),sum_insert (by simp),sum_insert (by simp),hz,clipped_three,← tail_eq] at h
  linarith only [h]

theorem truncation (N : ℕ) :
    shiftedNet N 0.2945 ≤ expense N 3 + expense N 4 + expense N 5 := by
  linarith only [truncation_eq N,clipped_nonneg N 4,clipped_nonneg N 5,tail_nonneg N]

/-- The rank-dependent part of the debit counts each factor beyond the sixth. -/
def beyond (N : ℕ) : ℝ :=
  ((row N 7).card:ℝ) + 2 * ((row N 8).card:ℝ) + 3 * ((row N 9).card:ℝ)

theorem tail_counts (N : ℕ) :
    tail N = 0.2945 * beyond N + ∑ j ∈ Icc 6 9, ∑ p ∈ row N j, gap N p := by
  rw [tail,sum_add_distrib]
  congr 1
  have he : Icc 6 9 = ({6,7,8,9} : Finset ℕ) := by
    ext j
    simp only [mem_Icc,mem_insert,mem_singleton]
    omega
  rw [he,beyond]
  norm_num
  ring

/-- A strict improvement over the count-only correction as soon as a
rank-six or higher complement occurs, including rank six alone. -/
theorem tail_strict (hp : p ∈ long N) (hj : 6 ≤ (N-p).primeFactorsList.length) :
    0.2945 * beyond N < tail N := by
  rw [tail_counts]
  apply lt_add_of_pos_right
  have hj' : (N-p).primeFactorsList.length ∈ Icc 6 9 := mem_Icc.mpr ⟨hj,(support N p hp).2⟩
  have hm : p ∈ row N (N-p).primeFactorsList.length := mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j ↦ ∑ r ∈ row N j, gap N r)
    (fun _ _ ↦ sum_nonneg fun _ hr ↦ (gap_pos (mem_filter.mp hr).1).le) hj')
  exact sum_pos (fun _ hr ↦ gap_pos (mem_filter.mp hr).1) ⟨p,hm⟩

theorem weighted_truncation (N : ℕ) :
    shiftedNet N 0.2945 + 0.2945 * beyond N ≤ expense N 3 + expense N 4 + expense N 5 := by
  have h : 0.2945 * beyond N ≤ tail N := by
    rw [tail_counts]
    exact le_add_of_nonneg_right
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ hp ↦ (gap_pos (mem_filter.mp hp).1).le)
  linarith only [truncation_eq N,clipped_nonneg N 4,clipped_nonneg N 5,h]

theorem strict_truncation (hp : p ∈ long N) (hj : 6 ≤ (N-p).primeFactorsList.length) :
    shiftedNet N 0.2945 + 0.2945 * beyond N < expense N 3 + expense N 4 + expense N 5 := by
  linarith only [truncation_eq N,clipped_nonneg N 4,clipped_nonneg N 5,tail_strict hp hj]

end Article169.BQ18
