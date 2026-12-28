import Rows97
import A94N18
import A93N02

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A98N03
open Finset Real Sift Charge55 Angle Tables Pricing
variable {N : ℕ}

def excess (N : ℕ) : ℝ :=
  (∑ i ∈ Ico 3 8, reduced N (charge N) i) - P * H N

def earned (N : ℕ) : ℝ :=
  66.842115437247089287 * (H N / log N) + 11.6595771 * A78N17.plus00 N +
  Rows94.retained N + R70A11.refund N + A94N18.refund N +
  18 * (B90N16.spare N).card + J07a.credit N + V17.saving N

theorem joint (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (14.885145401602220620 * H N + earned N - excess N -
        18 * (OffDiagonal.count N:ℝ))/18 < (D b170 N:ℝ) := by
  have hl := A94N18.ledger_full hn
  unfold Sharp54.bill at hl
  unfold earned excess P
  linarith only [hl, Rows97.shifted_full hn he, A93N02.total_upper hn he,
    P13.hpos (above hn)]

#print axioms joint
end Article169.A98N03
