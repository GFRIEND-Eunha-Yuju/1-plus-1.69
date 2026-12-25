import EKHolJoint051

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open Filter Topology Audit236 Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print (holo)

namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

/-- Shrinking the argument rescales both the leading coefficient and its uniform bound. -/
theorem leading_shrink {u : ℝ → ℝ → ℂ} {B : Weights false → ℝ} (hu : Leading u B) :
    Leading (fun x ↦ u ((1 / 8 : ℝ) * x)) (fun k ↦ (1 / 8 : ℝ) ^ (k.val - 1) * B k) := by
  let a : ℝ := 1 / 8
  have ha : 0 < a := by norm_num [a]
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hs : Tendsto (fun x : ℝ ↦ a * x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous (fun x : ℝ ↦ a * x) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (h.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos ha hx
  have scale (x : ℝ) (k : Weights false) :
      holo (u (a * x)) k.val / (x : ℂ) ^ (k.val - 1) =
        (a : ℂ) ^ (k.val - 1) * (holo (u (a * x)) k.val / ((a * x : ℝ) : ℂ) ^ (k.val - 1)) := by
    rw [Complex.ofReal_mul, mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ ha')]
  change Leading (fun x ↦ u (a * x)) (fun k ↦ a ^ (k.val - 1) * B k)
  constructor
  · intro k
    obtain ⟨c, hc, ht⟩ := hu.1 k
    refine ⟨(a : ℂ) ^ (k.val - 1) * c, mul_ne_zero (pow_ne_zero _ ha') hc, ?_⟩
    refine ((tendsto_const_nhds (x := (a : ℂ) ^ (k.val - 1))).mul (ht.comp hs)).congr' ?_
    exact Eventually.of_forall fun x ↦ (scale x k).symm
  · filter_upwards [hs.eventually hu.2] with x hx
    intro k
    rw [scale x k, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (hx k) (pow_nonneg ha.le _)

#print axioms leading_shrink
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
