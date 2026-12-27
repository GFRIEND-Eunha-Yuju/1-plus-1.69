import Triple67
import Route59.P14
import R66A15

/-! Recover the negative price of multiple first-band hits in the normalized
candidate inequality. A discarded survivor has at most 165 triples. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.Recovery67
open Finset Filter Sift Anchor57 BM19 Base59 R66A11
open private Article169.R66A11.spent Article169.R66A11.term_nonneg
  Article169.R66A11.active_slack from R66A11
open private Article169.BP14.cap from Route59.P14
variable {N p r : ℕ}

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.0027949 * H N - 3 * Charge55.totalErr N - 330 * (H N / 10^150) ≤
      BP14.cleanTriples N := by
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h : Base58.triples N - BP14.cleanTriples N ≤
      ((V20.survivors N \ Base57.clean N).card : ℝ) * 165 := by
    rw [Base58.triples,BP14.cleanTriples,← sum_sdiff_eq_sub sub]
    refine le_trans (sum_le_sum (s := V20.survivors N \ Base57.clean N)
      (g := fun _ ↦ (165:ℝ)) fun p hp ↦ ?_) ?_
    · exact_mod_cast (Nat.choose_le_choose 3 (Article169.BP14.cap hn (mem_sdiff.mp hp).1))
    · simp [sum_const,nsmul_eq_mul]
  linarith only [h,BN09.exceptional_card hn,Triple67.triples hn he]

private theorem per_anchor (hr : r ∈ start N p) :
    ((start N p).card : ℝ) - 1 ≤ Article169.R66A11.spent N p r := by
  have row (i : ℕ) : 0 ≤ ∑ q ∈ J12a.band N i,
      if r ≠ q ∧ q ∣ N-p then R66A11.fee N i r q else 0 :=
    sum_nonneg fun q _ ↦ Article169.R66A11.term_nonneg hr i q
  unfold Article169.R66A11.spent
  refine le_trans ?_ (single_le_sum (fun i _ ↦ row i) (by decide : 0 ∈ range 16))
  have eq : ((J12a.band N 0).filter fun q ↦ r ≠ q ∧ q ∣ N-p) = (start N p).erase r := by
    ext q
    simp only [start, mem_filter,mem_erase]
    tauto
  simp only [R66A11.fee,ite_true,← sum_filter,eq,sum_const, nsmul_eq_mul,mul_one,
    card_erase_of_mem hr,Nat.cast_sub (card_pos.mpr ⟨r,hr⟩), Nat.cast_one]
  exact le_rfl

private theorem saving (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    0.6 * ((start N p).card.choose 3 : ℝ) ≤ slack N p := by
  by_cases hk : 3 ≤ (start N p).card
  · have hr := sum_le_sum (s := start N p) fun r hr ↦
      sub_le_sub_left (per_anchor hr) (1:ℝ)
    rw [← R66A11.net,sum_const,nsmul_eq_mul] at hr
    have hcap := Article169.BP14.cap hn (mem_inter.mp hp).1
    have h : p ∉ BQ19.positive N := by
      intro h
      have hs := (mem_filter.mp (mem_filter.mp h).1).2
      omega
    rw [slack,ite_eq_right h]
    generalize (start N p).card = k at hk hcap hr ⊢
    interval_cases k <;> norm_num [Nat.choose] at hr ⊢ <;> linarith only [hr]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),Nat.cast_zero,mul_zero]
    exact slack_nonneg hn hp

def extra (N p : ℕ) : ℝ := slack N p - 0.6 * ((start N p).card.choose 3 : ℝ)

theorem nonnegative (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) : 0 ≤ extra N p :=
  sub_nonneg.mpr (saving hn hp)

theorem retained67 (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.605701175911907 * H N + (∑ p ∈ Base57.clean N, extra N p) <
      ((BQ19.positive N).card : ℝ) := by
  have h := clean hn he
  rw [BP14.cleanTriples] at h
  simp only [extra,sum_sub_distrib,← mul_sum]
  linarith only [h, retained hn he hb, Band55.small_error hn hb,P13.hpos (above hn)]

theorem candidates (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.605701175911907 * H N < ((BQ19.positive N).card : ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg fun _ hp ↦ nonnegative hn hp))
    (retained67 hn he hb)

private theorem active_extra (hn : threshold ≤ N) (j : ℕ) :
    (∑ p ∈ active N j, extra N p) = ((active N j).card:ℝ) - rankWeight N j := by
  rw [← Article169.R66A11.active_slack hn j]
  refine sum_congr rfl fun p hp ↦ ?_
  have hs := (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).2
  simp [extra,hs,Nat.choose]

theorem residual (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.605701175911907 * H N - rankWeight N 3 - rankWeight N 4 < (D b170 N:ℝ) := by
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  have h : (∑ p ∈ active N 3 ∪ active N 4, extra N p) ≤
      ∑ p ∈ Base57.clean N, extra N p :=
    sum_le_sum_of_subset_of_nonneg (union_subset (hs 3) (hs 4)) fun _ hp _ ↦ nonnegative hn hp
  rw [sum_union hd,active_extra hn,active_extra hn] at h
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170])))
  linarith only [h,retained67 hn he hb,BQ19.support_card hn]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.605701175911907 * H N < ((BQ19.positive N).card : ℝ) ∧
    0.605701175911907 * H N - rankWeight N 3 - rankWeight N 4 < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨candidates hn he hb,residual hn he hb⟩

#print axioms eventual
end Article169.Recovery67

