import RefundFloorBarrier74
import RefundTailPooled74

open Filter
namespace Article169.RefundTailAudit74
open Sift

example : ∀ᶠ n : ℕ in atTop, Even n →
    63.574906780709701 * H n < sumAP n (small n ordinary) (Joint.combined n) ∧
    Joint.Pooled n 1.7095273605094952 ∧ Budget64.rowFee n ≤ 1.7095273605094952 :=
  RefundTailPooled74.eventual

example : RefundFloorProbe73.HasFloor Third58.refund ↔
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n →
      c * H n ≤ ∑ u ∈ (J12a.band n 0).powersetCard 4,
        V04.restricted n ordinary (fun _ => 1) (modulus u) :=
  RefundFloorBarrier74.refund_iff_restricted

#print axioms RefundTailPooled74.eventual
#print axioms RefundFloorBarrier74.refund_iff_restricted
#print axioms RefundFloorBarrier74.direct_factor_nonpos
#print axioms RefundFloorProbe73.third_cannot_force
end Article169.RefundTailAudit74

