import R70A13
import R70A14
import R70A20
import Quartic70

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.R71A20
open Finset Filter Real Sift Anchor57 Base57 Base59 Charge55
open private Article169.R66A11.spent Article169.R66A11.term_nonneg from R66A11
variable {N p r : ℕ}
private theorem cap (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (start N p).card ≤ 11 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  rw [BN01.card hn hp]
  exact List.count_le_length.trans ((List.length_filter_le _ _).trans
    (Q05.marks_length (tower_facts.2.1.trans hn) hm hr))


/-- The fourth-order Bonferroni polynomial for exactly one first-band hit. -/
def bonferroni (N : ℕ) : ℝ :=
  ∑ p ∈ Base57.clean N, (
    ((start N p).card : ℝ) -
      2 * ((start N p).card.choose 2 : ℝ) +
      3 * ((start N p).card.choose 3 : ℝ) -
      4 * ((start N p).card.choose 4 : ℝ))

private theorem point_le (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    ((start N p).card : ℝ) -
      2 * ((start N p).card.choose 2 : ℝ) +
      3 * ((start N p).card.choose 3 : ℝ) -
      4 * ((start N p).card.choose 4 : ℝ) ≤
      if (start N p).card = 1 then (1 : ℝ) else 0 := by
  have hs : p ∈ V20.survivors N := inter_subset_left hp
  have hk := cap hn hs
  generalize (start N p).card = k at hk ⊢
  interval_cases k <;> norm_num [Nat.choose] at hk ⊢

private theorem per_anchor (hr : r ∈ start N p) :
    ((start N p).card : ℝ) - 1 ≤ Article169.R66A11.spent N p r := by
  have row (i : ℕ) : 0 ≤ ∑ q ∈ J12a.band N i,
      if r ≠ q ∧ q ∣ N-p then R66A11.fee N i r q else 0 :=
    sum_nonneg fun q _ ↦ Article169.R66A11.term_nonneg hr i q
  unfold Article169.R66A11.spent
  refine le_trans ?_ (single_le_sum (fun i _ ↦ row i) (by decide : 0 ∈ range 16))
  have eq : ((J12a.band N 0).filter fun q ↦ r ≠ q ∧ q ∣ N-p) =
      (start N p).erase r := by
    ext q
    simp only [start, mem_filter, mem_erase]
    tauto
  simp only [R66A11.fee, ite_true, ← sum_filter, eq, sum_const,
    nsmul_eq_mul, mul_one, card_erase_of_mem hr,
    Nat.cast_sub (card_pos.mpr ⟨r, hr⟩), Nat.cast_one]
  exact le_rfl

private theorem net_pair (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    R66A11.net N p ≤ ((start N p).card : ℝ) -
      2 * ((start N p).card.choose 2 : ℝ) := by
  have hr := sum_le_sum (s := start N p) fun r hr ↦
    sub_le_sub_left (per_anchor hr) (1 : ℝ)
  rw [← R66A11.net, sum_const, nsmul_eq_mul] at hr
  have hk := cap hn (inter_subset_left hp)
  generalize (start N p).card = k at hk hr ⊢
  interval_cases k <;> norm_num [Nat.choose] at hk hr ⊢ <;>
    linarith only [hr]

/-- The actual clean k=1 set dominates the Bonferroni polynomial. -/
theorem bonferroni_le_single (hn : threshold ≤ N) :
    bonferroni N ≤ ((Base59.single N).card : ℝ) := by
  have h := sum_le_sum (s := Base57.clean N) fun p hp ↦ point_le hn hp
  unfold bonferroni at h
  calc
    bonferroni N ≤ ∑ p ∈ Base57.clean N,
        (if (start N p).card = 1 then (1 : ℝ) else 0) := h
    _ = ((Base59.single N).card : ℝ) := by
      rw [Base59.single, ← sum_boole]

private theorem net_bonferroni (hn : threshold ≤ N) :
    (∑ p ∈ Base57.clean N, R66A11.net N p) +
        3 * (∑ p ∈ Base57.clean N, ((start N p).card.choose 3 : ℝ)) -
        4 * (∑ p ∈ Base57.clean N, ((start N p).card.choose 4 : ℝ)) ≤
      bonferroni N := by
  calc
    (∑ p ∈ Base57.clean N, R66A11.net N p) +
        3 * (∑ p ∈ Base57.clean N, ((start N p).card.choose 3 : ℝ)) -
        4 * (∑ p ∈ Base57.clean N, ((start N p).card.choose 4 : ℝ)) =
      ∑ p ∈ Base57.clean N,
        (R66A11.net N p +
          3 * ((start N p).card.choose 3 : ℝ) -
          4 * ((start N p).card.choose 4 : ℝ)) := by
            simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    _ ≤ ∑ p ∈ Base57.clean N,
        (((start N p).card : ℝ) -
          2 * ((start N p).card.choose 2 : ℝ) +
          3 * ((start N p).card.choose 3 : ℝ) -
          4 * ((start N p).card.choose 4 : ℝ)) := by
      exact sum_le_sum fun p hp ↦ by
        linarith only [net_pair hn hp]
    _ = bonferroni N := by rfl

private theorem accounting_relation (N : ℕ) :
    (∑ p ∈ Base57.clean N, R66A11.net N p) +
        0.6 * (∑ p ∈ Base57.clean N, ((start N p).card.choose 3 : ℝ)) +
        (∑ p ∈ Base57.clean N, Recovery67.extra N p) =
      ((BQ19.positive N).card : ℝ) := by
  unfold Recovery67.extra
  simp only [sum_sub_distrib, ← mul_sum]
  linarith only [R66A11.accounting N]

private theorem clean_third (hn : threshold ≤ N) (he : Even N) :
    0.0027949 * H N - 3 * totalErr N - 330 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, ((start N p).card.choose 3 : ℝ) := by
  simpa [Article169.BP14.cleanTriples] using Article169.Recovery67.clean hn he

private theorem clean_fourth (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ Base57.clean N, ((start N p).card.choose 4 : ℝ)) ≤
      0.001956225477 * H N + 3.9 * totalErr N := by
  have hs : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  refine (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ ↦ Nat.cast_nonneg _)).trans ?_
  simpa [Article169.Quartic70.fourth] using Article169.Quartic70.bound hn he

private theorem lower_p13 (hn : threshold ≤ N) (he : Even N) :
    0.6075022 * H N - 34 * totalErr N - 792 * (H N / 10^150) < bonferroni N := by
  have hp := Article169.R70A13.positive hn he
  have ha := accounting_relation N
  have hb := net_bonferroni hn
  have hc := clean_third hn he
  have hd := clean_fourth hn he
  have ht := Article169.R70A20.triples hn he
  have hpos := P13.hpos (above hn)
  have herr : 0 ≤ totalErr N := sum_nonneg (fun _ _ ↦ abs_nonneg _)
  linarith only [hp, ha, hb, hc, hd, ht, hpos, herr]

private theorem lower_p14 (hn : threshold ≤ N) (he : Even N) :
    0.60743 * H N + 0.604050547611669 * (H N / log N) -
      220 * totalErr N - 792 * (H N / 10^150) < bonferroni N := by
  have hp := Article169.R70A14.positive hn he
  have ha := accounting_relation N
  have hb := net_bonferroni hn
  have hc := clean_third hn he
  have hd := clean_fourth hn he
  have ht := Article169.R70A20.triples hn he
  have hpos := P13.hpos (above hn)
  have herr : 0 ≤ totalErr N := sum_nonneg (fun _ _ ↦ abs_nonneg _)
  linarith only [hp, ha, hb, hc, hd, ht, hpos, herr]

/-- Direct lower bounds for actual clean survivors with exactly one first-band prime.
The first branch is the sharper no-log certificate. -/
theorem single_bonferroni (hn : threshold ≤ N) (he : Even N) :
    0.6075022 * H N - 34 * totalErr N - 792 * (H N / 10^150) <
        ((Base59.single N).card : ℝ) ∧
    0.60743 * H N + 0.604050547611669 * (H N / log N) -
        220 * totalErr N - 792 * (H N / 10^150) <
        ((Base59.single N).card : ℝ) := by
  constructor
  · exact (lower_p13 hn he).trans_le (bonferroni_le_single hn)
  · exact (lower_p14 hn he).trans_le (bonferroni_le_single hn)

#print axioms Article169.R71A20.bonferroni_le_single
#print axioms Article169.R71A20.single_bonferroni
end Article169.R71A20
