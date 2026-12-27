import A81N16
import A81N19
import A81N20

/-! Simultaneous use of the improved net lower bound, the off-diagonal
refund and the fourth moment estimate. The last two ways of pricing a
pair are alternatives, so their credits are never added together. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.Select81
open Finset Real Charge55 Window78
open A79N08 (choice returned)
open A79N16 (orient lower_error)
open A80N16 (pairBill)
open A81N16 (kept pairErr)
open private Article169.A80N14.settle from A80N14
open private Article169.A77N16.exact0 from A77N16
open private Article169.A77N04.tailFee from A77N04
open private Article169.A80N16.floor from A80N16
open private Article169.A81N16.pair_price from A81N16
variable {N : ℕ}

def refunds (N : ℕ) := A81N19.refunds81 N + A81N20.recovered N

theorem excluded (hn : threshold ≤ N) (he : Even N) :
    0.2000343956814999983 * H N + 6.19036441554430722 * (H N / log N) -
      4.00000000000005 * totalErr N - Window78.cost N + refunds N + A80N14.bonus N < (Article169.D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold refunds A81N19.refunds81 Window78.cost Window78.credit shortCredit A78N16.saved A80N14.bonus A80N14.simultaneous
  linarith only [A81N20.balance hn he,A79N04.book hn,Balance78.separate hn,A80N14.Exclusion.raw_split hn he,
    Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,
    A80N14.pair_price hn he,A81N19.off_diagonal hn he,hp,hh]

theorem tilted (hn : threshold ≤ N) (he : Even N) :
    0.1995594111148799983 * H N + 6.19036441554430722 * (H N / Real.log N) -
      pairErr N - cost N + refunds N + kept N < (D b170 N:ℝ) := by
  have h := A81N16.before hn he
  unfold Article169.A80N16.floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hl := le_max_left ((0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00054417634920 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  have hr := le_max_right ((0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00054417634920 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  unfold refunds A81N19.refunds81 pairErr pairBill cost credit shortCredit A78N16.saved kept
  unfold Window79.pairGain
  rcases max_choice (0.277 * orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + orient N + returned N + choice N -
      1.812721 * totalErr N) with hh'|hh' <;> rw [hh']
  · linarith only [A81N20.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      lower_error hn he,Article169.A81N16.pair_price hn he,A81N16.fixed hn he,hl,hp,hh,
      A79N08.choice_nonneg N,A81N19.off_diagonal hn he]
  · linarith only [A81N20.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      lower_error hn he,Article169.A81N16.pair_price hn he,A81N16.moving hn he,hr,hp,hh,
      Band55.total_nonneg N,A81N19.off_diagonal hn he]


def charge (N : ℕ) := min (4.00000000000005 * totalErr N - A80N14.bonus N)
  (pairErr N + 0.00047498456662 * H N - kept N)

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.2000343956814999983 * H N + 6.19036441554430722 * (H N / log N) -
      charge N - cost N + refunds N < (D b170 N:ℝ) := by
  unfold charge
  rcases min_choice (4.00000000000005 * totalErr N - A80N14.bonus N)
    (pairErr N + 0.00047498456662 * H N - kept N) with e|e <;> rw [e]
  · linarith only [excluded hn he]
  linarith only [tilted hn he]

theorem simplified (hn : threshold ≤ N) (he : Even N) :
    0.1995594111148799983 * H N + 6.19036441554430722 * (H N / log N) -
      3.50000000000005 * totalErr N - cost N + refunds N + kept N < (D b170 N:ℝ) := by
  linarith only [tilted hn he,A81N16.pair_budget hn]
