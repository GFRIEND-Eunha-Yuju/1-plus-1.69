import A99N20

/-! Deduct the already used portion of the four-factor credit exactly once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
namespace Article169.Score99
open Real Finset
variable {N : ℕ}

def savedCredit (N : ℕ) :=
  Score98.savedCredit N - 0.00000071362166666666666 * H N

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ savedCredit N := by
  have hp := P13.hpos (above hn)
  have h11 : 0 ≤ A97N20.refund11 N := A97N20.outside_nn _ _ _
  unfold savedCredit Score98.savedCredit Score98.raised Full96.savedCredit
  rw [A96N15.remainder_eq]
  linarith only [A97N15.loss hn he,A99N20.joint hn he,A95N17.extra_nn hn he,
    A95N20.gain_nn hn he,div_nonneg hp.le (log_natCast_nonneg N),A78N17.plus_nonneg N,hp,h11]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76685886780913648126938 * H N + savedCredit N < (D12 N:ℝ) := by
  unfold savedCredit
  linarith only [Score98.chen hn he]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76685886780913648126938 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (saved_nn hn he)) (chen hn he)

#print axioms saved_nn
#print axioms chen
#print axioms d12
end Article169.Score99
