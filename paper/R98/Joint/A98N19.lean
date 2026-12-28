import A97N19
import A97N11
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

namespace Article169.A98N19
variable {N : ℕ}

theorem joint_return (hn : threshold ≤ N) (he : Even N) :
    A97N19.earned N + A97N11.gain N <
      (D b170 N : ℝ) + 1.0151165e-26 * H N := by
  have h := A97N11.margin hn he
  unfold A97N11.increment at h
  have hu := (A97N19.residual_interval hn).2
  unfold A97N19.residual at hu
  linarith only [h, hu]

theorem zero_cap (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    A97N19.earned N + A97N11.gain N < 1.0151165e-26 * H N := by
  simpa only [hz, Nat.cast_zero, zero_add] using joint_return hn he

#print axioms joint_return
#print axioms zero_cap
end Article169.A98N19
