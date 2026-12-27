import Layers79
import A79N08
import A79N19

/-! Compare the strip estimates pointwise, keeping all costs in the original
window convention. The off-diagonal comparisons also overlap and use a max. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
open scoped Classical
namespace Article169.Window79
open Finset Charge55 Filter Window78
open private Article169.A77N16.exact0 Article169.A77N16.shared_nn from A77N16
open private Article169.A77N04.tail_nn Article169.A77N04.tailFee from A77N04
open A79N16 (raw_split orient lower_error settle fee_nn)
variable {N : ℕ}

def extra (N : ℕ) :=
  A79N13.returned N + A79N13.anchorErr N + A79N13.gain N +
    (500/89) * (A79N04.reserve N + 0.0788125 * A79N04.Estimate.newFee N)

theorem extra_nn (N : ℕ) : 0 ≤ extra N := by
  unfold extra
  linarith only [A79N13.returned_nonneg N,A79N13.anchorErr_nonneg N,A79N13.gain_nonneg N,
    A79N04.reserve_nonneg N,A79N04.Estimate.fee_nonneg N]

theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.9560909138388689906 * H N + 0.98927696014744859963 * (H N / Real.log N) +
      0.356 * A78N17.plus00 N + 0.178 * extra N -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold extra A79N13.gain
  rcases max_choice ((500/89) * (0.045 * (Next75A17.tripleErr N - A79N13.anchorErr N)))
    (0.02608133544911825 * H N - A79N13.shift N) with h|h <;> rw [h] <;> unfold A79N13.returned
  · linarith only [Layers79.net_lower hn he,A79N04.reserve_identity hn,A79N13.original_fine hn he,hh]
  unfold A79N13.shift
  linarith only [Layers79.net_lower hn he,A79N04.reserve_identity hn,A79N13.upper_fine hn he,hp,hh]

def pairGain (N : ℕ) := max
  (0.277 * orient N + 0.5 * A78N15.pairBudget N)
  (0.00006804140458 * H N + orient N + A79N08.returned N + A79N08.choice N -
    1.812721 * totalErr N)

def shortGain (N : ℕ) := max
  (0.277 * orient N + 0.5 * A78N15.pairBudget N + 0.723 * A79N16.fee N 2)
  (0.00009953196635 * H N + orient N + A79N08.returned N + A79N08.shortChoice N -
    1.812721 * totalErr N)

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - shortNet N + shortGain N <
      ((Band59.short N).card:ℝ) := by
  rw [shortGain,add_max]
  apply max_lt
  · linarith only [A79N16.short_gain hn he]
  unfold shortNet shortCredit A78N16.saved
  linarith only [raw_split hn he,Article169.A77N16.exact0 hn he,
    Article169.A77N16.shared_nn N,lower_error hn he,A79N08.strip_price hn he,A79N16.budget N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.45027747989248329 * H N + 6.18768587804092732 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - cost N + credit N + extra N - (OffDiagonal.count N:ℝ) +
      pairGain N < (Article169.D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold cost credit shortCredit A78N16.saved
  rw [pairGain,add_max]
  apply max_lt
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,raw_split hn he,
      Article169.A77N16.exact0 hn he,lower_error hn he,settle N,A79N16.pair_price hn he,hp,hh]
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,raw_split hn he,
      Article169.A77N16.exact0 hn he,lower_error hn he,settle N,A79N08.pair_price hn he,hp,hh,fee_nn N 2]

def offGain (N : ℕ) := max (A78N09.credit N - A79N19.net79 N)
  (A79N19.gain79 N 3.1692 26.15933 - A79N19.error N)

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.19683907120711399 * H N + 6.18768587804092732 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - cost N + credit N + extra N + pairGain N +
      offGain N < (Article169.D b170 N:ℝ) := by
  rw [offGain,add_max]
  apply max_lt
  · linarith only [combined hn he,A79N19.optimized hn he,P13.hpos (above hn)]
  · linarith only [combined hn he,A79N19.finite hn he,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.19690711261169399 * H N + 6.18831487804092732 * (H N / Real.log N) -
      cost N + credit N + extra N + orient N + A79N08.returned N + A79N08.choice N +
      A78N19.improvement N < (Article169.D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A79N19.additive]
    with N hn hb ho he
  have h := combined hn he
  unfold pairGain at h
  linarith only [h,le_max_right (0.277 * orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + orient N + A79N08.returned N + A79N08.choice N -
    1.812721 * totalErr N),ho he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms balance
#print axioms short
#print axioms combined
#print axioms effective
#print axioms eventual
end Article169.Window79
