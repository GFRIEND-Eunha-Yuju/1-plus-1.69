import FifthCheck
import FifthMargin
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 7000000
namespace Article169.FifthClosed
open Finset Real Sift Charge55 Angle Tables Pricing
open FifthMargin (limit tail)
variable {N : ℕ}
theorem bound (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 5 + FifthRows.refund N + FifthMargin.reserved N ≤
      10.476485306053 * H N := by
  have h := (FifthMargin.combined FifthFees.check hn he).trans (min_le_right _ _)
  linarith only [h]
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Rank101.available N - Rank101.lower N - limit N - FifthMargin.tail N) / 18 < (D b170 N:ℝ) :=
  FifthMargin.margin FifthFees.check hn he
#print axioms bound
#print axioms margin
end Article169.FifthClosed
