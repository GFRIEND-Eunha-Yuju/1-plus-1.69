import Correlation92
import A92N16
import A92N18
import A92N19

/-! The moving-cut score has an unconditional lower bound before counting
D12. Its upper comparison uses the genuinely clean two-factor rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Positive92
open Finset Real
open A90N18 (Y)
open Reverse92 (score)
open A92N19 (pool)
open A92N16 (recovery)
variable {N : ℕ}

def reserve (N : ℕ) :=
  2/3 * A78N17.plus00 N + pool N / 6 +
  recovery N (B90N16.tailS N) (Tail90.tailT N) / 6

theorem reserve_nn (hn : threshold ≤ N) : 0 ≤ reserve N := by
  unfold reserve
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))
    (div_nonneg (A92N19.pool_nn N) (by norm_num)))
    (div_nonneg (A92N16.recovery_nn hn _ _) (by norm_num))

theorem lower (hn : threshold ≤ N) (he : Even N) :
    1.528896392647453453738 * H N + 2 * reserve N + 2 * H N / 10^107 < score N := by
  unfold score reserve
  linarith only [A92N18.joint_lower hn he,A92N19.combined hn,B90N08.cross_lower hn he,
    A92N19.live_lower hn he,A92N19.net hn he,A92N16.wing_bound hn he,Fine91.core_cap hn he,
    A92N16.tail_bound hn he,(B89N19.moments hn he).2,P13.hpos (above hn)]

theorem fresh (hn : threshold ≤ N) (he : Even N) :
    0.764448196323726726869 * H N + reserve N < ((B90N16.fresh N).card:ℝ) := by
  have h := lower hn he
  unfold score at h
  linarith only [h,B90N16.fresh_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.764448196323726726869 * H N + reserve N + (B90N16.spare N).card < (D12 N:ℝ) := by
  rw [← B90N16.two_split N,Nat.cast_add,add_comm ((B90N16.spare N).card:ℝ)]
  exact add_lt_add_left (fresh hn he) _

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.764448196323726726869 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,reserve_nn hn,Nat.cast_nonneg (α:=ℝ) (B90N16.spare N).card]

theorem wave (hn : threshold ≤ N) (he : Even N) :
    0.051092594152384400869 * H N + reserve N + (B90N16.spare N).card <
      (D b170 N:ℝ) + A90N09.Coupled.pairWave N 4 / 8 := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,Ledger90.wave hn he]

#print axioms lower
#print axioms fresh
#print axioms signed
#print axioms chen
#print axioms wave
end Article169.Positive92

