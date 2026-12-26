import Article169.Thin

/-! The signed cost of passing from the retained pool to its clean rough core. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.F02
open Finset Tables

/-- The retained pool already excludes every prime divisor of `N`. -/
theorem core_eq (N : ℕ) :
    Thin.core N = (Cut.keep N \ (Q18.u N ∪ Exceptions.squares N)).filter
      (fun p ↦ rough N (N - p)) := by
  ext p
  constructor
  · intro h
    obtain ⟨hc, hr, hh⟩ := mem_filter.mp h
    obtain ⟨hp, hout⟩ := mem_sdiff.mp hc
    have hnd := (Exceptions.conditions hc hr).2.2.1
    have hk : p ∈ Cut.keep N := mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hr.1, hnd⟩, hh⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk, fun he ↦ hout (mem_union_left _ he)⟩, hr⟩
  · intro h
    obtain ⟨hk, hr⟩ := mem_filter.mp h
    obtain ⟨hm, hout⟩ := mem_sdiff.mp hk
    obtain ⟨hp, hh⟩ := mem_filter.mp hm
    obtain ⟨hpr, _, hnd⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpr, ?_⟩, hr, hh⟩
    exact fun he ↦ (mem_union.mp he).elim hout (fun hd ↦ hnd (Nat.dvd_of_mem_primeFactors hd))

/-- Non-rough remainders have zero weight, so only two exceptional sets contribute. -/
theorem remainder_sub_core (N : ℕ) :
    Cut.remainder N - (∑ p ∈ Thin.core N, W N (N - p)) =
      ∑ p ∈ Cut.keep N ∩ (Q18.u N ∪ Exceptions.squares N), W N (N - p) := by
  rw [Cut.remainder, core_eq, sum_filter_of_ne, sub_eq_iff_eq_add]
  · exact (sum_inter_add_sum_sdiff _ _ _).symm
  · intro p _ h
    exact by_contra fun hr ↦ h (by simp [W, hr])

/-- Each exceptional set has size at most `H N / 10^150` before weighting. -/
theorem remainder_error_sharp {N : ℕ} (hn : threshold ≤ N) :
    |Cut.remainder N - ∑ p ∈ Thin.core N, W N (N - p)| ≤ 2 * H N / 10^143 := by
  let s := Cut.keep N ∩ (Q18.u N ∪ Exceptions.squares N)
  have hc : (s.card : ℝ) ≤ ((Q18.u N).card : ℝ) + (Exceptions.squares N).card := by
    have hs : s ⊆ Q18.u N ∪ Exceptions.squares N := inter_subset_right
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hw : ∑ p ∈ s, |W N (N - p)| ≤ ∑ _p ∈ s, (10 : ℝ)^7 := by
    refine sum_le_sum fun p hp ↦ Joint.abs_weight (tower_facts.2.1.trans hn) ?_
    exact (mem_filter.mp (mem_filter.mp (mem_inter.mp hp).1).1).1
  rw [remainder_sub_core]
  refine (abs_sum_le_sum_abs _ _).trans (hw.trans ?_)
  rw [sum_const, nsmul_eq_mul]
  linarith only [hc, Q18.card_u_le hn, Exceptions.square_bound hn]

theorem remainder_error_102 {N : ℕ} (hn : threshold ≤ N) :
    |Cut.remainder N - ∑ p ∈ Thin.core N, W N (N - p)| ≤ H N / 10^102 := by
  linarith only [remainder_error_sharp hn, P13.hpos (above hn)]

theorem remainder_error {N : ℕ} (hn : threshold ≤ N) :
    |Cut.remainder N - ∑ p ∈ Thin.core N, W N (N - p)| ≤ H N / 10^100 := by
  linarith only [remainder_error_102 hn, P13.hpos (above hn)]

end Article169.F02
