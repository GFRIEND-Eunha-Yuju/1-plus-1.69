import Close88
import A88N05
import A85N12

/-! R89. Ordinary lower sieve for the actual primes in V20.survivors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Article169.C89N01
variable {N : ℕ}

/-- The corrected account covers both branches of the Page alternative.
The marked absolute error sum enters with a positive sign and can be dropped. -/
theorem survivors_lower_strong (hn : threshold ≤ N) (he : Even N) :
    12.89930042792842606211199999623 * H N ≤ ((V20.survivors N).card : ℝ) := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hroot := A85N12.root a hn he
  rw [Book52.sift, J11a.rough_eq hn] at hroot
  have hhard : 0 ≤ A85N12.hard a := by
    unfold A85N12.hard Bias79.hard
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.full at hroot
  linarith only [hroot, hhard, a.cost, BG08.base_lower hn he]

/-- The R89 lower bound, with strict inequality at the threshold as well. -/
theorem survivors_lower (hn : threshold ≤ N) (he : Even N) :
    12.87 * H N < ((V20.survivors N).card : ℝ) := by
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num) (P13.hpos (above hn)))
    (survivors_lower_strong hn he)

#print axioms survivors_lower_strong
#print axioms survivors_lower
end Article169.C89N01
