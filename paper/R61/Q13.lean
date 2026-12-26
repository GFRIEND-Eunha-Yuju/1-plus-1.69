import R61.Base61

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.R61Q13

/-- Package the first Pool60 sufficient branch without changing its hypothesis. -/
theorem sufficient_of_first {N : ℕ}
    (h : Sharp54.bill N - 5.3207547 * Third58.refund N ≤
      60.91237722627 * H N) :
    Pool60.sufficient N := by
  unfold Pool60.sufficient
  exact Or.inl h

/-- Package the Window60 branch used by the existing Route60 consumer. -/
theorem sufficient_of_second {N : ℕ}
    (h : Shift59.shiftedNet N 0.2945 ≤ 0.73315721247 * H N) :
    Pool60.sufficient N := by
  unfold Pool60.sufficient
  exact Or.inr (Or.inl h)

/-- The stronger Q19 target threshold implies the third Pool60 branch. -/
theorem sufficient_of_q19 {N : ℕ} (hn : threshold ≤ N)
    (h : ((Base59.active N 3).card : ℝ) + ((Base59.active N 4).card : ℝ) ≤
      0.582912329372 * H N) :
    Pool60.sufficient N := by
  unfold Pool60.sufficient
  right
  right
  have hcoef : (0.582912329372 : ℝ) ≤ 0.58584621191 := by
    norm_num
  have hH : 0 ≤ H N := (P13.hpos (above hn)).le
  exact h.trans (mul_le_mul_of_nonneg_right hcoef hH)

end Article169.R61Q13
