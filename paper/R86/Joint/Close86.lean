import Rank86
import B86N11
import B86N18
import A86N17

/-! The row lower bound, off-diagonal estimate and remaining signed costs.
All numerical bounds before 'point' are unconditional at the stated threshold.
The printed counting result still takes the displayed sufficient hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Close86
open Real Charge55
variable {N : ℕ}

theorem rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 66.841366575971383557 * H N < Budget64.S N ∧
    Joint.Pooled N 1.528057371883846143 ∧ Budget64.rowFee N < 1.528057371883846143 := by
  rw [← Nero.e] at hn
  exact ⟨Prime82.pooled N he hn,A86N17.positive hn he,A86N17.improved hn he⟩

def gap (N : ℕ) := (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N

theorem other_bound (hn : threshold ≤ N) (he : Even N) :
    15.460983344622625556 * H N < A85N05.other N + 18 * gap N := by
  have h := A86N17.count_floor hn he
  rw [A85N05.bill_eq hn] at h
  unfold gap
  linarith only [h,Product86.off_diagonal hn he]

def credit (N : ℕ) := Rank86.kept N + 6.189014563191332844 * (H N / log N) +
  A85N18.relief N + 1.39099 * A86N18.unused N 0.001248 +
  A86N18.spare N + A86N18.refund N

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N := by
  unfold credit
  linarith only [Rank86.kept_nn hn he,div_nonneg (P13.hpos (above hn)).le
    (log_natCast_nonneg N),A85N18.relief_nn N,A86N18.unused_nn N 0.001248,
    A86N18.spare_nn N,B86N18.refund_nn hn]

theorem cost_bound (hn : threshold ≤ N) (he : Even N) :
    0.09163238623605943 * H N + 0.178 * credit N <
      Rank86.openCost N + 0.178 * gap N := by
  unfold credit gap
  linarith only [Rank86.joint hn he,A86N18.residual_absolute hn he]

def thinCost (N : ℕ) := B86N11.due N - B86N11.refund N - 0.178 * credit N

theorem thin_bound (hn : threshold ≤ N) (he : Even N) :
    0.01267420923605943 * H N < thinCost N + 0.178 * gap N := by
  have h := cost_bound hn he
  unfold Rank86.openCost at h
  unfold thinCost
  linarith only [h,B86N11.net_cap hn he]

def Remaining (N : ℕ) : Prop :=
    thinCost N ≤ 0.01267420923605943 * H N ∨
    Rank86.openCost N ≤ 0.09163238623605943 * H N + 0.178 * credit N ∨
    A85N05.other N ≤ 15.460983344622625556 * H N ∨
    Close85.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sub_pos.mp
  change 0 < gap N
  rcases h with h|h|h|h
  · linarith only [h,thin_bound hn he]
  · linarith only [h,cost_bound hn he]
  · linarith only [h,other_bound hn he]
  exact sub_pos.mpr (Close85.point hn he h)

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : B86N11.due N ≤ 0.01267420923605943 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply point hn he
  left
  unfold thinCost
  linarith only [h,B86N11.refund_nn hn,credit_nn hn he]

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 :=
  fun N he hn ↦ point hn he (h N he hn)

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : Remaining N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h, ← Nero.d]
  have hd := point hn he h
  exact ⟨hd,(Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.01267420923605943 * H N < thinCost N ∧
    0.09163238623605943 * H N + 0.178 * credit N < Rank86.openCost N ∧
    15.460983344622625556 * H N < A85N05.other N ∧ ¬ Close85.Remaining N := by
  have h : ¬ Remaining N := fun h => (not_lt.mpr hd) (point hn he h)
  unfold Remaining at h
  push Not at h
  exact h

#print axioms rows
#print axioms cost_bound
#print axioms sufficient
#print axioms obstruction
#print axioms printed
#print axioms public_point
end Article169.Close86
