import A80N04
import A80N13
import A80N14
import A80N19

/-! Combine the signed high-rank sieve, the selected side prices, the left
region exclusion, and the off-diagonal estimate. The overlap of the old
and new high-rank credits is paid for before taking their maximum. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Window80
open Real Finset Charge55 Window78
open private Article169.A80N14.settle from A80N14
open private Article169.A77N16.exact0 from A77N16
open private Article169.A77N04.tailFee from A77N04
variable {N : ℕ}

def credit80 (N : ℕ) := credit N + A80N04.bestExtra N + A80N13.uplift N +
  Window79.pairGain N + A80N14.bonus N + A80N19.offGain80 N

theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.9563730884028492416 * H N + 0.98955169388344832489 * (H N / log N) +
      0.356 * A78N17.plus00 N + 0.178 * (A80N04.extra N + A80N13.uplift N) -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold A80N04.extra A80N13.uplift A79N13.returned
  linarith only [A80N04.net_lower hn he,A80N04.reserve_identity hn,A80N13.original_fine hn he,hh,hp]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.45233771481854289 * H N + 6.18922932599598195 * (H N / log N) -
      4.00000000000005 * totalErr N - cost N + credit N + A80N04.bestExtra N + A80N13.uplift N -
      (OffDiagonal.count N:ℝ) + Window79.pairGain N + A80N14.bonus N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold cost credit shortCredit A78N16.saved A80N14.bonus A80N14.simultaneous A80N04.bestExtra
  rcases max_choice (A80N04.extra N)
    (Window79.extra N - 0.00154344795505617 * H N - 0.00154344795505463 * (H N / log N)) with h|h
  · rw [h]
    linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,A80N14.Exclusion.raw_split hn he,
      Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,A80N14.pair_price hn he,hp,hh]
  rw [h]
  linarith only [A80N13.balance hn he,A79N04.book hn,Balance78.separate hn,A80N14.Exclusion.raw_split hn he,
    Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,A80N14.pair_price hn he,hp,hh]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.19889930613317359242081728463746909 * H N + 6.18922932599598195 * (H N / log N) -
      4.00000000000005 * totalErr N - cost N + credit80 N < (D b170 N:ℝ) := by
  unfold credit80
  linarith only [combined hn he,A80N19.off_diagonal hn he]

theorem count (hn : threshold ≤ N) (he : Even N)
    (h : cost N + 4.00000000000005 * totalErr N ≤ 0.19889586687517359242081728463746909 * H N +
      6.18922932599598195 * (H N / log N) + credit80 N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [effective hn he,h]

#print axioms effective
#print axioms count
end Article169.Window80
