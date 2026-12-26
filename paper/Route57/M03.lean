import Route57.Anchor57
import Route57.M04

/-! Sum the marked-pair estimate, keeping the error on distinct pairs only. -/
set_option autoImplicit false

namespace Article169.BM03
open Finset

/-- The first band contributes its reciprocal width, while the second retains
the logarithmic payment. Only the nonnegative main term gains a diagonal. -/
theorem paid {N : ℕ} (hn : threshold ≤ N) (he : Even N) {i : ℕ} (hi : i < 16)
    {f : ℝ} (hf : Kernel53.factor true N Sift.ordinary (Anchor57.levelD N i) ≤ f)
    (hf0 : 0 ≤ f) :
    Anchor57.paid N i ≤ (12.902353 * H N * f) * (BL09.width 0 : ℝ) *
      (∑ q ∈ J12a.band N i, Base57.pay N q / ((q : ℝ) - 1)) + Anchor57.loss N i := by
  let C := 12.902353 * H N * f
  let w := fun q : ℕ => Base57.pay N q / ((q : ℝ) - 1)
  let g := fun x : ℕ × ℕ => C * (1 / ((x.1 : ℝ) - 1)) * w x.2
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (P13.hpos (above hn)).le) hf0
  have hden {j q : ℕ} (hq : q ∈ J12a.band N j) : 0 ≤ (q : ℝ) - 1 := by
    have hp := (Prime55.facts hn (mem_filter.mp hq).1).1
    exact sub_nonneg.mpr (by exact_mod_cast hp.one_le)
  have hw (q : ℕ) (hq : q ∈ J12a.band N i) : 0 ≤ w q :=
    div_nonneg (le_max_left _ _) (hden hq)
  calc
    Anchor57.paid N i ≤ (∑ x ∈ Anchor57.pairs N i, g x) + Anchor57.loss N i := by
      rw [Anchor57.paid, Anchor57.loss, ← sum_add_distrib]
      exact sum_le_sum fun _ hx => BM04.point hn he hi hf hf0 hx
    _ ≤ (∑ x ∈ J12a.band N 0 ×ˢ J12a.band N i, g x) + Anchor57.loss N i := by
      refine add_le_add (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) le_rfl
      intro x hx _
      obtain ⟨hp, hq⟩ := mem_product.mp hx
      exact mul_nonneg (mul_nonneg hC (div_nonneg zero_le_one (hden hp))) (hw _ hq)
    _ = C * (∑ p ∈ J12a.band N 0, 1 / ((p : ℝ) - 1)) *
        (∑ q ∈ J12a.band N i, w q) + Anchor57.loss N i := by
      rw [sum_product, mul_sum (J12a.band N 0), sum_mul]
      simp only [g, mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (BL09.band_numeric hn (by decide : 0 < 16)) hC)
      (sum_nonneg hw)) le_rfl

end Article169.BM03
