import Quartic70
import R70A15
import R70A20

/-! Recover both the third moment and mixed hits from the same slack.
The fourth moment is subtracted to compensate for large multiplicities. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.Spill70
open Finset Sift Anchor57 Base59 Charge55 R70A15
open Base60 (b missed)
open private Article169.R70A15.budget from R70A15
open private Article169.R70A15.paid_rows from R70A15
variable {N p : ℕ}

theorem ratio {k j : ℕ} (hk : 2 ≤ k) (hc : 100*k + 120*j ≤ 1148) :
    0.3769133 * ((k.choose 2 : ℝ) * j) + 3 * (k.choose 3 : ℝ) - 4 * (k.choose 4 : ℝ) ≤
      (k:ℝ) * ((k:ℝ) - 2 + 0.56537 * j) := by
  have hk' : k ≤ 11 := by omega
  have hu : 100 * (k:ℝ) + 120 * j ≤ 1148 := by exact_mod_cast hc
  have hl : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hf : k = 5 → (j:ℝ) ≤ 5 := fun he ↦ by exact_mod_cast (show j ≤ 5 by omega)
  interval_cases k <;> norm_num [Nat.choose] at hu ⊢ <;>
    (first | linarith only [hl,hu] | linarith only [hl,hf rfl])

theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    0.3769133 * (((start N p).card.choose 2:ℝ) * b N p) +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) ≤
        Recovery67.extra N p := by
  by_cases hk : 2 ≤ (start N p).card
  · have hv := (mem_inter.mp hp).1
    have h := sum_le_sum (s := start N p) fun r hr ↦
      sub_le_sub_left (Article169.R70A15.paid_rows hv hr) (1:ℝ)
    rw [← R66A11.net,sum_const,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [ratio hk (Article169.R70A15.budget hv),hi,h]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 3),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 4)]
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero]
    exact Recovery67.nonnegative hn hp

theorem mixed (hn : threshold ≤ N) :
    0.3769133 * (missed N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N ≤ outside N := by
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
  have h0 : (∑ p ∈ single N, w p) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [w,(mem_filter.mp hp).2]
  have hw : missed N - 1210 * (H N / 10^150) ≤ ∑ p ∈ Base57.clean N \ single N, w p := by
    rw [sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _),h0]
    linarith only [he,BN09.exceptional_card hn]

  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have h3 := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at h3
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans sub) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦ point hn (mem_sdiff.mp hp).1
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold w at hw
  unfold outside
  linarith only [hw,h3,h4,hv]

theorem gain (hn : threshold ≤ N) (he : Even N) :
    0.014804239400575 * H N - 23.9307399 * totalErr N < outside N := by
  linarith only [mixed hn,mixed_lower hn he,R70A20.triples hn he,Quartic70.bound hn he,
    P13.hpos (above hn)]

theorem spill (hn : threshold ≤ N) (he : Even N) :
    0.014804239400575 * H N - 23.9307399 * totalErr N < Finish67.spill N :=
  (gain hn he).trans_le (outside_le_spill hn)

end Article169.Spill70
#print axioms Article169.Spill70.ratio
#print axioms Article169.Spill70.point
#print axioms Article169.Spill70.mixed
#print axioms Article169.Spill70.gain
#print axioms Article169.Spill70.spill
