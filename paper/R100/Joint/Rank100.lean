import A100N02
import A100N03
import A100N05
import A100N13

/-! Pay the high region of rank three by its actual AP estimate. Keep
the curvature residual, the upper-density reserve and the strip saving. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
namespace Article169.Rank100
open Finset Real Sift Charge55 Angle Tables Pricing
open A99N13 (gain diagonal tailDebt)
variable {N : ℕ}

def extra (N : ℕ) :=
  A100N13.reserve N + 5.8856815 * A100N03.residual N +
    0.000006097360129532472984 * (H N / log N)

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N := by
  unfold extra
  exact add_nonneg (add_nonneg (A100N13.reserve_nn hn he)
    (mul_nonneg (by norm_num) (A100N03.residual_nonneg hn he)))
    (mul_nonneg (by norm_num) (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)))

theorem joint (hn : threshold ≤ N) (he : Even N) :
    65.49530249307397419747298 * H N + A98N14.returned N + gain N + extra N <
      18 * (D12 N:ℝ) + Rows93.ranks N := by
  have h := J07a.pooled_upper N
  change (Budget64.S N + J07a.credit N - loss N (W N)) / 18 - (B b170 N:ℝ) ≤ _ at h
  have ht := V17.total_bound hn
  rw [A94N13.total_eq,A94N13.fees] at ht
  have hs := A100N03.signed_residual hn he
  unfold A94N09.Pool.gain A95N09.Pool.uplift A93N09.gain A94N09.scale at hs
  unfold extra gain A98N14.returned diagonal A94N09.scale
  rw [P01.split b170,Nat.cast_add]
  linarith only [h,ht,A100N13.fees hn,hs,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

def credits (N : ℕ) :=
  A98N14.credit N + gain N + extra N + 9 * B95N09.stripBonus N

theorem rank3 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
    (13.07837488425464620765080 * H N + credits N - tailDebt N - reduced N (charge N) 3) / 18 <
      (D b170 N:ℝ) := by
  have h := joint hn he
  rw [P01.split b170,Nat.cast_add,A99N13.rank_eq] at h
  unfold credits A98N14.credit
  linarith only [h,A100N05.two hn he,P13.hpos (above hn)]

def shortfall (N : ℕ) :=
  (reduced N (charge N) 3 +
    tailDebt N - credits N - 13.07837488425464620765080 * H N) / 18

theorem low_triples (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
    (7.43769688425464620765080 * H N + credits N - tailDebt N - A100N02.remainder N) / 18 <
      (D b170 N:ℝ) := by
  linarith only [rank3 hn he,A100N02.rank_bound hn he]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - shortfall N < (D b170 N:ℝ) := by
  unfold shortfall
  linarith only [rank3 hn he]

#print axioms joint
#print axioms rank3
#print axioms low_triples
#print axioms margin
end Article169.Rank100
