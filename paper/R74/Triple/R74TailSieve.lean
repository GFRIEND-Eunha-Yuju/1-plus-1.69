import Rows70
import Tail70
import R70A12
import R70A16
import R71A08
import R71A09
import R71A10
import R71A11
import R71A14

/-!
# A lower sieve with a smaller first-band triple multiplier

The switch to Tail70 changes all the prices. Rebuild the inequality before
substitution, including the full 2.1712685 charge on tri N 1 2 and the
fourth moment. The [2,4] estimate enters through Rows70.reserved.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.R74TailSieve
open Finset Sift Charge55 Real Duo55 Fine66
variable {N : ℕ}

theorem mixed (hn : threshold ≤ N) (he : Even N) :
    3.0792166 * BQ14.sideTriples N +
      3.5637923 * tri N 0 1 + 9.8855100 * tri N 1 0 +
      4.6163702 * cube N 1 + 2.1712685 * tri N 1 2 +
      7.9385194 * tri N 2 0 + 3.9004695 * tri N 2 1 ≤
    1.582725567573688290479082 * H N + 105.4654395 * totalErr N := by
  linarith only [R71A09.side_explicit hn he, R70A16.tri01 hn he, R70A16.tri10 hn he,
    R70A16.cube1 hn he, R70A16.tri12 hn he, R70A16.tri20 hn he, R70A16.tri21 hn he]

/-- Keep both triple moments until the normalization step. -/
theorem net (hn : threshold ≤ N) (he : Even N) :
    9.7486555215796982580302626 * H N +
      2.69673276694921499878 * (H N / log N) -
      5.2213660 * (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) -
      6.5195513 * Base58.triples N - 356.111867140004 * totalErr N ≤
      BP16.refund N - Base58.weighted N := by
  rw [R64A01.price hn]
  linarith only [Tail70.moments hn, Rows70.reserved hn he,
    R71A08.anchor_full_tight hn he, R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    mixed hn he, R71A14.bound_refined hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem sieve (hn : threshold ≤ N) (he : Even N) :
    63.8102895323633461794302626 * H N +
      234.88748245894921499878 * (H N / log N) +
      5.3207547 * Third58.refund N - 389.77596514000418 * totalErr N -
      11.840306 * Base58.triples N + 3.169811299999 * R70A12.markedErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [net hn he, R70A12.root_singles hn he, R71A11.explicit_all_refined hn he]

theorem sieve_explicit (hn : threshold ≤ N) (he : Even N) :
    63.5644980934957122686302626 * H N +
      234.88748245894921499878 * (H N / log N) +
      5.3207547 * Third58.refund N - 425.29688314000418 * totalErr N +
      3.169811299999 * R70A12.markedErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [sieve hn he, R71A10.explicit_sharp hn he]

#print axioms mixed
#print axioms net
#print axioms sieve
#print axioms sieve_explicit
end Article169.R74TailSieve
