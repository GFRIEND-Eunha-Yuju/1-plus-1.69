import WideJoin
import Count102
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 7000000
namespace Article169.Wide102

def room (N : ℕ) : Prop :=
  A102N17.tally N + 40.5516649485492695855203206823921908964431 * H N ≤ credit N

theorem positive_of_margin
    (m : ∀ {N : ℕ}, threshold ≤ N → Even N →
      (3439258:ℝ)/10^12 * H N + (credit N - A102N17.tally N -
        40.5517268551932695855203206823921908964431 * H N) / 18 < (D b170 N:ℝ))
    (N : ℕ) (hn : threshold ≤ N) (he : Even N) (h : room N) : 0 < D b170 N := by
  apply Nat.cast_pos (α:=ℝ) |>.mp
  unfold room at h
  linarith only [m hn he,h]

theorem positive (N : ℕ) (hn : threshold ≤ N) (he : Even N) (h : room N) : 0 < D b170 N :=
  positive_of_margin (@net_margin) N hn he h

theorem existence (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) (h : room N) :
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  exact (Nero.positive b170 N).mp (positive N hn he h)

#print axioms positive_of_margin
#print axioms positive
#print axioms existence
end Article169.Wide102

