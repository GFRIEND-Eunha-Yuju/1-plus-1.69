import Article169.Cut

/-! Transfer the pooled lower bound to the complement of the high sector. -/

set_option autoImplicit false
open scoped Classical

namespace Article169.R58
open Finset

variable {N : ℕ}

/-- The target after removing the high sector at its adjusted price. -/
def RemainderPooled (N : ℕ) (e : ℝ) : Prop :=
  (R - 18 * Pricing.adjusted * Real.log (500000 / 349999) - 18 * e) * H N ≤ Cut.remainder N

/-- Each removed point in the pool carries exactly eighteen units. -/
theorem pool_split (hn : threshold ≤ N) :
    (∑ p ∈ Sift.pool N, Tables.W N (N-p)) =
      (Cut.dead N).card * (18 : ℝ) + Cut.remainder N := by
  rw [← sum_filter_add_sum_filter_not (Sift.pool N) (fun p => Sector.high (N-p) N)]
  change (∑ p ∈ Cut.dead N, Tables.W N (N-p)) + Cut.remainder N = _
  congr 1
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun p hp =>
    Q13.full N (N-p) (tower_facts.2.1.trans hn) (mem_filter.mp hp).2

/-- The diagonal adds at most one part in 10^100 of H. -/
theorem highB_le (hn : threshold ≤ N) {eb : ℝ} (hb : Pricing.Upper N eb) :
    (Sector.highB N : ℝ) ≤
      (Pricing.adjusted * Real.log (500000 / 349999) + eb) * H N + H N / 10^100 := by
  have h : (Sector.highB N : ℝ) ≤ (OffDiagonal.count N : ℝ) + (Q06.diagonal N).card := by
    exact_mod_cast OffDiagonal.bound N
  exact h.trans (add_le_add hb (Q06.bound hn))

theorem of_pooled (hn : threshold ≤ N) {er eb : ℝ}
    (hr : Joint.Pooled N er) (hb : Pricing.Upper N eb) :
    RemainderPooled N (er + eb + 1 / 10^98) := by
  have h := (Joint.pooled_iff N er 0).mp hr
  rw [← Sift.euler, Joint.on_pool, pool_split hn] at h
  have hdead : ((Cut.dead N).card : ℝ) ≤ Sector.highB N := by
    apply Nat.cast_le.mpr
    exact card_le_card (filter_subset_filter _ (show Sift.pool N ⊆ primes N from filter_subset _ _))
  unfold RemainderPooled
  linarith only [h, hdead, highB_le hn hb, P13.hpos (above hn)]

end Article169.R58
