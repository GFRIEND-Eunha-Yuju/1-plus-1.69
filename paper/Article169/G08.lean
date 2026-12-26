import Article169.Band
import Article169.F02

/-! Removing exceptional points from the retained pool for bounded weights. -/

set_option autoImplicit false
open scoped Classical

namespace Article169.G08
open Finset

/-- The pool already excludes prime divisors of N, independently of roughness. -/
theorem keep_clean_eq (N : ℕ) :
    Cut.keep N ∩ Exceptions.clean N = Cut.keep N \ (Q18.u N ∪ Exceptions.squares N) := by
  ext p
  rw [mem_inter, mem_sdiff]
  constructor
  · rintro ⟨hk, hc⟩
    exact ⟨hk, fun h => (mem_sdiff.mp hc).2 (mem_union_left _ h)⟩
  · rintro ⟨hk, hout⟩
    obtain ⟨hp, _, hnd⟩ := mem_filter.mp (mem_filter.mp hk).1
    exact ⟨hk, mem_sdiff.mpr ⟨hp, fun h => (mem_union.mp h).elim hout
      (fun hd => hnd (Nat.dvd_of_mem_primeFactors hd))⟩⟩

theorem core_eq (N : ℕ) :
    Thin.core N = (Cut.keep N ∩ Exceptions.clean N).filter (fun p => Tables.rough N (N-p)) := by
  rw [F02.core_eq, keep_clean_eq]

theorem discrepancy_eq (N : ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ Cut.keep N, w p) - (∑ p ∈ Cut.keep N ∩ Exceptions.clean N, w p) =
      ∑ p ∈ Cut.keep N ∩ (Q18.u N ∪ Exceptions.squares N), w p := by
  rw [keep_clean_eq, sub_eq_iff_eq_add]
  exact (sum_inter_add_sum_sdiff _ _ _).symm

/-- Each of the two exceptional sets costs at most 18 times its cardinality. -/
theorem clean_error {N : ℕ} (hn : threshold ≤ N) (w : ℕ → ℝ)
    (hw : ∀ p ∈ Cut.keep N, 0 ≤ w p ∧ w p ≤ 18) :
    0 ≤ (∑ p ∈ Cut.keep N, w p) - (∑ p ∈ Cut.keep N ∩ Exceptions.clean N, w p) ∧
    (∑ p ∈ Cut.keep N, w p) - (∑ p ∈ Cut.keep N ∩ Exceptions.clean N, w p) ≤
      36 * H N / 10^150 := by
  rw [discrepancy_eq]
  refine ⟨sum_nonneg fun p hp => (hw p (mem_inter.mp hp).1).1, ?_⟩
  let s := Cut.keep N ∩ (Q18.u N ∪ Exceptions.squares N)
  have hc : (s.card : ℝ) ≤ ((Q18.u N).card : ℝ) + (Exceptions.squares N).card := by
    have hs : s ⊆ Q18.u N ∪ Exceptions.squares N := inter_subset_right
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  refine (s.sum_le_card_nsmul w 18 fun p hp => (hw p (mem_inter.mp hp).1).2).trans ?_
  rw [nsmul_eq_mul]
  linarith only [hc, Q18.card_u_le hn, Exceptions.square_bound hn]

end Article169.G08
