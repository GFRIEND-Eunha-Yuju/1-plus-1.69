import Route57.Anchor57
import Route57.G02

/-! Removing a single prime from the logarithmic debit. -/
set_option autoImplicit false

namespace Article169.BM02
open scoped Classical
open Finset Base57 Anchor57

variable {N : ℕ}

/-- Roughness limits the saving from omitting any one factor. -/
theorem cost_le_side {p : ℕ} (hp : p ∈ V20.survivors N) (r : ℕ) :
    cost N p ≤ side N p r + (y - 100 / 1149) := by
  have h0 : 0 ≤ y - 100 / 1149 := by norm_num [y]
  unfold cost side
  by_cases hr : r ∈ (N-p).primeFactors
  · have hs : 100 / 1149 ≤ V04.size N r := (mem_filter.mp hp).2.2 r hr
    exact (sum_erase_add _ (pay N) hr).symm.le.trans
      (add_le_add le_rfl (max_le h0 (sub_le_sub_left hs y)))
  · rw [erase_eq_of_notMem hr]
    exact le_add_of_nonneg_right h0

/-- At least four factors remain after the omission, even if the anchor is present. -/
theorem side_gt (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ Base57.clean N)
    (h : 5 ≤ (N-p).primeFactorsList.length) (r : ℕ) :
    0.178 + 100 / 1149 < side N p r := by
  have h5 : (5:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast h
  have hs := BG02.score_lt hn hp
  have hc := cost_le_side (mem_inter.mp hp).1 r
  unfold score at hs
  unfold y at hs hc
  linarith only [h5,hs,hc]

/-- Every anchor contributes a negative term once the complement has five factors. -/
theorem vanish (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ Base57.clean N)
    (h : 5 ≤ (N-p).primeFactorsList.length) : Anchor57.weight N p ≤ 0 := by
  exact sum_nonpos fun r _ => sub_nonpos.mpr
    ((by norm_num : (0.265:ℝ) ≤ 0.178 + 100 / 1149).trans (side_gt hn hp h r).le)

/-- Positive weight restricts the complement to at most four prime factors. -/
theorem late (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ Anchor57.survivors N) :
    (N-p).primeFactorsList.length ≤ 4 := by
  obtain ⟨hc,hw⟩ := mem_filter.mp hp
  exact Nat.le_of_not_gt fun h => hw.not_ge (vanish hn hc h)

end Article169.BM02
