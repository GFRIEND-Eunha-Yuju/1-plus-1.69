import Close82
import B81N19
import B81N20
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
namespace Article169.Select83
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

def refunds (N : ℕ) := Window78.credit N + Window79.extra N + A80N13.uplift N + Window79.pairGain N + B81N19.combined N + B81N20.recovered N

theorem excluded (hn : threshold ≤ N) (he : Even N) :
    0.201648998011963809836547621716121422 * H N + 6.191978599049586524147227031460674157 * (H N / log N) -
      4.00000000000005 * totalErr N - Window78.cost N + refunds N + A80N14.bonus N < (Article169.D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold refunds Window78.cost Window78.credit shortCredit A78N16.saved A80N14.bonus A80N14.simultaneous
  linarith only [B81N20.balance hn he,A79N04.book hn,Balance78.separate hn,A80N14.Exclusion.raw_split hn he,
    Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,
    A80N14.pair_price hn he,B81N19.off_diagonal hn he,hp,hh]

theorem tilted (hn : threshold ≤ N) (he : Even N) :
    0.201174013445343809836547621716121422 * H N + 6.191978599049586524147227031460674157 * (H N / Real.log N) -
      pairErr N - cost N + refunds N + kept N < (D b170 N:ℝ) := by
  have h := A81N16.before hn he
  unfold Article169.A80N16.floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hl := le_max_left ((0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00054417634920 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  have hr := le_max_right ((0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00054417634920 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  unfold refunds pairErr pairBill cost credit shortCredit A78N16.saved kept
  unfold Window79.pairGain
  rcases max_choice (0.277 * orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + orient N + returned N + choice N -
      1.812721 * totalErr N) with hh'|hh' <;> rw [hh']
  · linarith only [B81N20.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      lower_error hn he,Article169.A81N16.pair_price hn he,A81N16.fixed hn he,hl,hp,hh,
      A79N08.choice_nonneg N,B81N19.off_diagonal hn he]
  · linarith only [B81N20.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      lower_error hn he,Article169.A81N16.pair_price hn he,A81N16.moving hn he,hr,hp,hh,
      Band55.total_nonneg N,B81N19.off_diagonal hn he]


def charge (N : ℕ) := min (4.00000000000005 * totalErr N - A80N14.bonus N)
  (pairErr N + 0.00047498456662 * H N - kept N)

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.201648998011963809836547621716121422 * H N + 6.191978599049586524147227031460674157 * (H N / log N) -
      charge N - cost N + refunds N < (D b170 N:ℝ) := by
  unfold charge
  rcases min_choice (4.00000000000005 * totalErr N - A80N14.bonus N)
    (pairErr N + 0.00047498456662 * H N - kept N) with e|e <;> rw [e]
  · linarith only [excluded hn he]
  linarith only [tilted hn he]

theorem simplified (hn : threshold ≤ N) (he : Even N) :
    0.201174013445343809836547621716121422 * H N + 6.191978599049586524147227031460674157 * (H N / log N) -
      3.50000000000005 * totalErr N - cost N + refunds N + kept N < (D b170 N:ℝ) := by
  linarith only [tilted hn he,A81N16.pair_budget hn]


theorem net_charge (N : ℕ) :
    charge N + A81N16.kept N + A80N14.unused N +
      A81N16.improvement N + 0.5 * A79N16.fee N 2 ≤
    max (4.00000000000005 * totalErr N - 0.00006919178258 * H N)
        (3 * totalErr N - 0.000001150378 * H N) := by
  have h : charge N ≤ A81N16.pairErr N +
      0.00047498456662 * H N - A81N16.kept N :=
    min_le_right _ _
  refine le_trans (b := A81N16.pairErr N +
    0.00047498456662 * H N + A80N14.unused N +
    A81N16.improvement N + 0.5 * A79N16.fee N 2)
    (by linarith only [h]) ?_
  unfold A81N16.pairErr A80N16.pairBill
    A79N16.debit A80N14.unused
  rw [add_max,max_add,max_add,max_add,max_add]
  apply max_le_max <;> linarith only [
    A79N16.split_marked N,R70A12.marked_le N,
    A79N16.fee_nn N 1,A79N16.fee_nn N 2,
    A79N16.fee_nn N 3,A79N16.fee_nn N 4,
    Band55.total_nonneg N]

#print axioms effective
#print axioms net_charge
