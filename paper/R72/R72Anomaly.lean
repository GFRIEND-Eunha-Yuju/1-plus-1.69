import R71A04
import R71A06
import R71A07

/-! R72 anomaly ledger.

The R71 actual-prime estimate carried markedSpill and the overlap charge
with opposite signs. This file performs the exact cancellation available
from the existing subset certificate. It also records the exact remaining
numerical budget needed for the target count.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.R72Anomaly
open Finset Filter Real Sift Base59 Finish67 Charge55
variable {N : ℕ}

theorem spill_minus_marked_nonneg (hn : threshold ≤ N) :
    0 ≤ Finish67.spill N - Article169.R70A15.markedSpill N := by
  have hm := Article169.R70A15.marked_le_outside hn
  have ho := Article169.R70A15.outside_le_spill hn
  linarith

theorem actual_prime_overlap_net (hn : threshold ≤ N) (he : Even N) :
    0.61310720108111 * H N - 197.814903 * Charge55.totalErr N -
      Article169.R70A04.independent N +
      (589 / 1698 : ℝ) * Article169.R70A04.lowHits N +
      Article169.R71A04.surplusSum N < (D b170 N : ℝ) := by
  have h := Article169.R71A04.actual_prime_overlap hn he
  have hs := spill_minus_marked_nonneg hn
  unfold Article169.R71A04.overlapCharge at h
  linarith

theorem target_of_overlap_budget (hn : threshold ≤ N) (he : Even N)
    (hb : Article169.R70A04.independent N -
      (589 / 1698 : ℝ) * Article169.R70A04.lowHits N -
      Article169.R71A04.surplusSum N +
      197.814903 * Charge55.totalErr N ≤
      (0.61310720108111 - (3439258 : ℝ) / 10^12) * H N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  have h := actual_prime_overlap_net hn he
  linarith

theorem target_of_overlap_charge_budget (hn : threshold ≤ N) (he : Even N)
    (hb : Article169.R71A04.overlapCharge N +
      Article169.R70A15.markedSpill N +
      197.814903 * Charge55.totalErr N ≤
      (0.61310720108111 - (3439258 : ℝ) / 10^12) * H N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  have h := Article169.R71A04.actual_prime_overlap hn he
  linarith

theorem charged_refund_nonneg :
    0 ≤ Article169.R71A06.actual_refund N :=
  Article169.R71A06.actual_refund_nonneg N

#print axioms spill_minus_marked_nonneg
#print axioms actual_prime_overlap_net
#print axioms target_of_overlap_budget
#print axioms target_of_overlap_charge_budget
#print axioms charged_refund_nonneg
end Article169.R72Anomaly
