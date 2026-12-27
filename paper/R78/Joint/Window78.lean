import Cover78
import A78N03
import A78N04
import A78N09
import A78N15
import A78N16
import A78N19

/-! Two costs on the same short interval. The first uses exact side
prices and the signed sum. The second keeps the earlier Pair77 cost.
The receipts in each estimate are combined before the error is bounded. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.Window78
open Finset Sift Charge55 Filter
open private Article169.A78N16.raw from A78N16
open private Article169.A77N16.shared_nn Article169.A77N16.shared Article169.A77N16.exact0 from A77N16
open private Article169.A77N04.tail_nn Article169.A77N04.tailFee from A77N04
variable {N : ℕ}

def shortCredit (N : ℕ) := A78N16.rebate N + A78N16.saved N
def credit (N : ℕ) := shortCredit N + A78N03.credit N 0.222 + 2 * A78N17.plus00 N
def shortNet (N : ℕ) := Strip77.rest N - shortCredit N - A78N03.credit N 0.22808
def cost (N : ℕ) := Pair77.rest N + (500/89) * (Balance78.charge N - Balance78.rebate N)

theorem credit_nonneg (N : ℕ) : 0 ≤ credit N :=
  add_nonneg (add_nonneg (add_nonneg (A78N16.rebate_nonneg N) (A78N16.saved_nonneg N))
    (A78N03.credit_nonneg N _)) (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.528529 * totalErr N - shortNet N < ((Band59.short N).card:ℝ) := by
  unfold shortNet shortCredit A78N16.saved
  linarith only [Article169.A78N16.raw hn he,Article169.A77N16.exact0 hn he,
    Article169.A77N16.shared_nn N,A78N15.lower_error hn he,A78N03.strip_price hn he,Band55.total_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.42828114731383161 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.983 * totalErr N - cost N + credit N - (OffDiagonal.count N:ℝ) <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold cost credit shortCredit A78N16.saved
  linarith only [Net78.lower hn he,Exact78.book hn,Balance78.separate hn,Cover78.upper hn he,
    Article169.A78N16.raw hn he,Article169.A77N16.exact0 hn he,A78N15.lower_error hn he,
    A78N03.pair_price hn he,ht,Article169.A77N04.tail_nn N,hp,R70A12.marked_le N,
    Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem earlier (hn : threshold ≤ N) (he : Even N) :
    5.36211431338125264 * H N + 6.04386807470544197 * (H N / Real.log N) -
      30.244 * totalErr N - Pair77.cost N + credit N - (OffDiagonal.count N:ℝ) <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := A78N04.book hn
  unfold A78N04.restored at h
  unfold Pair77.cost credit shortCredit A78N16.saved
  linarith only [A78N17.surplus_signed hn he,A78N04.refund_lower hn he,h,Pair77.separate hn,
    A78N13.upper hn he,Article169.A78N16.raw hn he,Article169.A77N16.exact0 hn he,
    A78N15.lower_error hn he,A78N03.pair_price hn he,ht,Article169.A77N04.tail_nn N,
    hp,R70A12.marked_le N,Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.17484273862846230 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.983 * totalErr N - cost N + credit N + A78N09.credit N - A78N09.net N <
      (D b170 N:ℝ) ∧
    0.10867590469588333 * H N + 6.04386807470544197 * (H N / Real.log N) -
      30.244 * totalErr N - Pair77.cost N + credit N + A78N09.credit N - A78N09.net N <
      (D b170 N:ℝ) := by
  constructor
  · linarith only [combined hn he,A78N09.optimized hn he,P13.hpos (above hn)]
  · linarith only [earlier hn he,A78N09.optimized hn he,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.17484273862846230 * H N + 6.16568954546229764 * (H N / Real.log N) -
      cost N + credit N + A78N19.improvement N < (D b170 N:ℝ) ∧
    0.10867590469588333 * H N + 6.04386807470544197 * (H N / Real.log N) -
      Pair77.cost N + credit N + A78N19.improvement N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A78N19.sharp]
    with N hn hb ho he
  constructor
  · linarith only [combined hn he,ho he,Band55.small_error hn hb,P13.hpos (above hn)]
  · linarith only [earlier hn he,ho he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms effective
#print axioms eventual
end Article169.Window78
