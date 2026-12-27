import Spill70

/-! Keep the low-multiplicity slack instead of discarding it.
For zero or one first-band anchor, the remaining slack carries a
recoverable term depending on the actual number of side-band hits. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.R71A15
open Finset Sift Anchor57 Base59 Charge55 R70A15
open Base60 (b missed)
open private Article169.R70A15.budget from R70A15
open private Article169.R70A15.paid_rows from R70A15
variable {N p r : ℕ}

def lowBonus (N p : ℕ) : ℝ :=
  if (start N p).card = 0 then
    (if p ∈ BQ19.positive N then 1 else 0)
  else if (start N p).card = 1 then
    max 0 ((if p ∈ BQ19.positive N then 1 else 0) - 1 +
      0.56537 * (b N p : ℝ))
  else 0

def lowSpill (N : ℕ) :=
  ∑ p ∈ Base57.clean N \ Base59.single N, lowBonus N p

private theorem low_point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    lowBonus N p ≤ Recovery67.extra N p := by
  by_cases hk0 : (start N p).card = 0
  · rw [lowBonus, if_pos hk0]
    have he : (start N p) = ∅ := card_eq_zero.mp hk0
    simp [Recovery67.extra, R66A11.slack, R66A11.net, he, Nat.choose]
  · by_cases hk1 : (start N p).card = 1
    · rw [lowBonus, if_neg hk0, if_pos hk1]
      have hv := (mem_inter.mp hp).1
      have h := sum_le_sum (s := start N p) fun r hr ↦
        sub_le_sub_left (Article169.R70A15.paid_rows hv hr) (1:ℝ)
      rw [← R66A11.net, sum_const, nsmul_eq_mul] at h
      rw [hk1] at h
      norm_num at h
      have hx :
          (if p ∈ BQ19.positive N then 1 else 0) - 1 +
              0.56537 * (b N p : ℝ) ≤ Recovery67.extra N p := by
        rw [Recovery67.extra, R66A11.slack]
        have hlt : (start N p).card < 3 := by omega
        rw [Nat.choose_eq_zero_of_lt hlt]
        norm_num
        linarith only [h]
      exact max_le (Recovery67.nonnegative hn hp) hx
    · rw [lowBonus, if_neg hk0, if_neg hk1]
      exact Recovery67.nonnegative hn hp

private theorem combined_point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    0.3769133 * (((start N p).card.choose 2:ℝ) * b N p) +
      2.4 * ((start N p).card.choose 3:ℝ) -
      4 * ((start N p).card.choose 4:ℝ) + lowBonus N p ≤
        Recovery67.extra N p := by
  by_cases hk : 2 ≤ (start N p).card
  · have hzero : lowBonus N p = 0 := by
      unfold lowBonus
      have h0 : (start N p).card ≠ 0 := by omega
      have h1 : (start N p).card ≠ 1 := by omega
      simp only [h0, h1, if_false, zero_mul, mul_zero, add_zero]
    rw [hzero, add_zero]
    exact Spill70.point hn hp
  · have hsmall : (start N p).card < 2 := lt_of_not_ge hk
    by_cases hk0 : (start N p).card = 0
    · have hc2 : (start N p).card.choose 2 = 0 := by
        exact Nat.choose_eq_zero_of_lt (by omega)
      have hc3 : (start N p).card.choose 3 = 0 := by
        exact Nat.choose_eq_zero_of_lt (by omega)
      have hc4 : (start N p).card.choose 4 = 0 := by
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hc2, hc3, hc4]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_sub, zero_add]
      simpa using low_point hn hp
    · have hk1 : (start N p).card = 1 := by omega
      have hc2 : (start N p).card.choose 2 = 0 := by
        exact Nat.choose_eq_zero_of_lt (by omega)
      have hc3 : (start N p).card.choose 3 = 0 := by
        exact Nat.choose_eq_zero_of_lt (by omega)
      have hc4 : (start N p).card.choose 4 = 0 := by
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hc2, hc3, hc4]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_sub, zero_add]
      simpa using low_point hn hp

theorem mixed_with_low (hn : threshold ≤ N) :
    0.3769133 * (missed N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + lowSpill N ≤ outside N := by
  let w (p : ℕ) := ((start N p).card.choose 2:ℝ) * Base60.b N p
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have he : missed N - (∑ p ∈ Base57.clean N, w p) ≤
      ((V20.survivors N \ Base57.clean N).card:ℝ) * 605 := by
    change (∑ p ∈ V20.survivors N, w p) - _ ≤ _
    rw [← sum_sdiff_eq_sub sub]
    refine le_trans (sum_le_sum (s := V20.survivors N \ Base57.clean N)
      (g := fun _ ↦ (605:ℝ)) fun p hp ↦ ?_) ?_
    · have hc := Article169.R70A15.budget (mem_sdiff.mp hp).1
      have ha := Nat.choose_le_choose 2 (show (start N p).card ≤ 11 by omega)
      unfold w
      exact_mod_cast (show (start N p).card.choose 2 * Base60.b N p ≤ 605 from
        Nat.mul_le_mul ha (show Base60.b N p ≤ 11 by omega))
    · simp only [sum_const,nsmul_eq_mul,le_refl]
  have h0 : (∑ p ∈ Base59.single N, w p) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [w,(mem_filter.mp hp).2]
  have hw : missed N - 1210 * (H N / 10^150) ≤ ∑ p ∈ Base57.clean N \ Base59.single N, w p := by
    rw [sum_sdiff_eq_sub (show Base59.single N ⊆ Base57.clean N from filter_subset _ _),h0]
    linarith only [he,BN09.exceptional_card hn]

  have hh : (∑ p ∈ Base59.single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have h3 := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show Base59.single N ⊆ Base57.clean N from filter_subset _ _)] at h3
  have h4 : (∑ p ∈ Base57.clean N \ Base59.single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans sub) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hv := sum_le_sum (s := Base57.clean N \ Base59.single N) fun p hp ↦
    combined_point hn (mem_sdiff.mp hp).1
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold w at hw
  unfold lowSpill outside
  linarith only [hw,h3,h4,hv]

theorem spill_with_low (hn : threshold ≤ N) (he : Even N) :
    0.014804239400575 * H N - 23.9307399 * totalErr N + lowSpill N <
      Finish67.spill N := by
  have hlow := mixed_with_low hn
  have hp := P13.hpos (above hn)
  have hg :
      0.014804239400575 * H N - 23.9307399 * totalErr N + lowSpill N <
        outside N := by
    linarith only [hlow, mixed_lower hn he, R70A20.triples hn he,
      Quartic70.bound hn he, hp]
  exact hg.trans_le (outside_le_spill hn)

theorem lowSpill_nonneg : 0 ≤ lowSpill N :=
  sum_nonneg fun _ _ ↦ by
    unfold lowBonus
    split <;> split <;> positivity

end Article169.R71A15

#print axioms Article169.R71A15.lowSpill
#print axioms Article169.R71A15.low_point
#print axioms Article169.R71A15.combined_point
#print axioms Article169.R71A15.mixed_with_low
#print axioms Article169.R71A15.spill_with_low
