import Window80
import A80N20
import A80N16
import A80N08
import A80N06

/-! Retain the old row credits, select the side prices separately and
compare two net costs after subtracting the common off-diagonal term.
The left exclusion and the tilted prices are alternative bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.Select80
open Finset Real Charge55 Window78
open private Article169.A80N14.settle from A80N14
open private Article169.A77N16.exact0 from A77N16
open private Article169.A77N04.tailFee from A77N04
open private Article169.A80N16.before Article169.A80N16.floor from A80N16
variable {N : ℕ}

theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.9564587297969113416 * H N + 0.98963733527751033925 * (H N / log N) +
      0.356 * A78N17.plus00 N + 0.178 * (Window79.extra N + A80N13.uplift N) -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold Window79.extra A80N13.uplift A79N13.returned
  linarith only [A80N20.net_lower hn he,A79N04.reserve_identity hn,A80N13.original_fine hn he,hh,hp]

def refunds (N : ℕ) := credit N + Window79.extra N + A80N13.uplift N +
  Window79.pairGain N + A80N19.offGain80 N

theorem excluded (hn : threshold ≤ N) (he : Even N) :
    0.1993804375604887624 * H N + 6.18971045742329664 * (H N / log N) -
      4.00000000000005 * totalErr N - cost N + refunds N + A80N14.bonus N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold refunds cost credit shortCredit A78N16.saved A80N14.bonus A80N14.simultaneous
  linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,A80N14.Exclusion.raw_split hn he,
    Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,
    A80N14.pair_price hn he,A80N19.off_diagonal hn he,hp,hh]

theorem tilted (hn : threshold ≤ N) (he : Even N) :
    0.1989054529938687624 * H N + 6.18971045742329664 * (H N / log N) -
      (A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N) - cost N + refunds N <
      (D b170 N:ℝ) := by
  have h := Article169.A80N16.before hn he
  unfold Article169.A80N16.floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hl := le_max_left (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  have hr := le_max_right (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  unfold refunds A80N16.pairErr A80N16.pairBill cost credit shortCredit A78N16.saved
  unfold Window79.pairGain
  rcases max_choice (0.277 * A79N16.orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + A79N16.orient N + A79N08.returned N + A79N08.choice N -
      1.812721 * totalErr N) with hh'|hh' <;> rw [hh']
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,h,
      A79N16.lower_error hn he,A80N16.adaptive_pair hn he,A80N16.fixed_bill hn he,hl,hp,hh,
      A79N08.choice_nonneg N,A80N19.off_diagonal hn he]
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,h,
      A79N16.lower_error hn he,A80N16.adaptive_pair hn he,A80N16.moving_bill hn he,hr,hp,hh,
      Band55.total_nonneg N,A80N19.off_diagonal hn he]

def charge (N : ℕ) := min (4.00000000000005 * totalErr N - A80N14.bonus N)
  (A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N + 0.00047498456662 * H N)

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.1993804375604887624 * H N + 6.18971045742329664 * (H N / log N) -
      charge N - cost N + refunds N < (D b170 N:ℝ) := by
  unfold charge
  rcases min_choice (4.00000000000005 * totalErr N - A80N14.bonus N)
    (A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N + 0.00047498456662 * H N)
      with h|h <;> rw [h]
  · linarith only [excluded hn he]
  linarith only [tilted hn he]

theorem charge_le (hn : threshold ≤ N) (he : Even N) :
    charge N ≤ min (4.00000000000005 * totalErr N)
      (3.93113430000001 * totalErr N + 0.00047498456662 * H N) := by
  unfold charge
  exact min_le_min (sub_le_self _ (A80N14.bonus_nn hn he))
    (by linarith only [A80N16.pair_budget N,R70A12.marked_le N])

theorem count (hn : threshold ≤ N) (he : Even N)
    (h : cost N + charge N ≤ 0.1993769983024887624 * H N +
      6.18971045742329664 * (H N / log N) + refunds N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [effective hn he,h]

#print axioms effective
#print axioms count
end Article169.Select80
