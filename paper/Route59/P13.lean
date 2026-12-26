import Route59.Base59

/-! Compare the signed one-anchor sum with the positive bill of Route58.
The negative part is retained even when both active ranks are empty. -/
set_option autoImplicit false
open scoped Classical

namespace Article169.BP13
open Finset Base59 BM19
variable {N p : ℕ}

/-- The old support is precisely the positive part of the support of net. -/
theorem once_eq (N : ℕ) :
    Single58.once N = ((single N).filter fun p => 3 ≤ (N-p).primeFactorsList.length).filter
      fun p => 0 < boosted N p := by
  ext p
  simp only [Single58.once, Base58.removed, Base58.hot, single, mem_filter]
  exact ⟨fun ⟨⟨⟨hc, hw⟩, hr⟩, hs⟩ => ⟨⟨⟨hc, hs⟩, hr⟩, hw⟩,
    fun ⟨⟨⟨hc, hs⟩, hr⟩, hw⟩ => ⟨⟨⟨hc, hw⟩, hr⟩, hs⟩⟩

/-- Exact shortfall, including zero and negative weights at ranks three and four. -/
theorem net_add_shortfall (hn : threshold ≤ N) :
    net N + (∑ p ∈ single N with 3 ≤ (N-p).primeFactorsList.length, max (-boosted N p) 0) =
      Single58.part N 3 + Single58.part N 4 := by
  rw [← Single58.split hn, Single58.due, once_eq, net, ← sum_add_distrib]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split
  · rw [max_eq_right (neg_nonpos.mpr (le_of_lt ‹0 < boosted N p›)), add_zero]
  · rw [max_eq_left (neg_nonneg.mpr (le_of_not_gt ‹¬ 0 < boosted N p›)), add_neg_cancel]

/-- At rank five the boosted weight is strictly negative. Each further
factor decreases the upper bound by another 0.2945. -/
theorem rank_bound (hn : threshold ≤ N) (hp : p ∈ single N) :
    boosted N p < 0.2945 * (5 - ((N-p).primeFactorsList.length : ℝ)) := by
  obtain ⟨hc, hs⟩ := mem_filter.mp hp
  have h := BG02.score_lt hn hc
  unfold Base57.score Base57.y at h
  rw [boosted, hs, Nat.cast_one, one_mul]
  linarith only [h]

/-- Count every prime factor beyond the fifth, with multiplicity. -/
theorem comparison_weighted (hn : threshold ≤ N) :
    net N + 0.2945 * (∑ p ∈ single N with 6 ≤ (N-p).primeFactorsList.length,
      (((N-p).primeFactorsList.length - 5 : ℕ) : ℝ)) ≤
      Single58.part N 3 + Single58.part N 4 := by
  have sub : (single N).filter (fun p => 6 ≤ (N-p).primeFactorsList.length) ⊆
      (single N).filter (fun p => 3 ≤ (N-p).primeFactorsList.length) := by
    intro p hp
    obtain ⟨hs, hr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hs, by omega⟩
  rw [← net_add_shortfall hn, mul_sum]
  refine add_le_add le_rfl (le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => le_max_right _ _)))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hs, hr⟩ := mem_filter.mp hp
  refine le_trans ?_ (le_max_left _ _)
  rw [Nat.cast_sub (by omega : 5 ≤ (N-p).primeFactorsList.length), Nat.cast_ofNat]
  linarith only [rank_bound hn hs]

theorem comparison_gain (hn : threshold ≤ N) :
    net N + 0.2945 * (((single N).filter fun p => 6 ≤ (N-p).primeFactorsList.length).card : ℝ) ≤
      Single58.part N 3 + Single58.part N 4 := by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    (comparison_weighted hn)
  rw [← sum_boole]
  rw [← sum_filter]
  refine sum_le_sum fun p hp => ?_
  have hr := (mem_filter.mp hp).2
  exact_mod_cast (show 1 ≤ (N-p).primeFactorsList.length - 5 by omega)

theorem comparison (hn : threshold ≤ N) :
    Base59.net N ≤ Single58.part N 3 + Single58.part N 4 :=
  (le_add_of_nonneg_right (by positivity)).trans (comparison_gain hn)

/-- No positive term is needed, even when the signed support is nonempty. -/
theorem no_active (hn : threshold ≤ N) (h₃ : active N 3 = ∅) (h₄ : active N 4 = ∅) :
    net N + 0.2945 * (((single N).filter fun p => 6 ≤ (N-p).primeFactorsList.length).card : ℝ) ≤
      0 := by
  have h := comparison_gain hn
  unfold active at h₃ h₄
  simpa only [Single58.part, h₃, h₄, sum_empty, add_zero] using h

/-- Roughness bounds the full signed support, regardless of the weight. -/
theorem net_decomposition (hn : threshold ≤ N) :
    Base59.net N = ∑ j ∈ Icc 3 11, Base59.loss N j := by
  unfold Base59.net Base59.loss
  rw [sum_fiberwise_eq_sum_filter (g := fun p => (N-p).primeFactorsList.length)]
  refine sum_congr (filter_congr fun p hp => ?_) fun _ _ => rfl
  obtain ⟨hs, hc⟩ := mem_inter.mp (mem_filter.mp hp).1
  have hr := (mem_filter.mp hs).2
  obtain ⟨hpr, hlt, _⟩ := Exceptions.conditions hc hr
  have hu := Q05.rough_length (tower_facts.2.1.trans hn)
    (Nat.sub_lt (hpr.pos.trans hlt) hpr.pos) hr
  rw [mem_Icc, and_iff_left hu]

end Article169.BP13
