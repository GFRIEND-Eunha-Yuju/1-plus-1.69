import Rows70
import R70A15

/-! The marked positive late-loss slice is independent of the three direct
rows. When the direct three-row ledger reaches its necessary residual
threshold, this slice makes the remaining signed obligation strictly larger
in magnitude. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.R71A17
open Finset Filter Real Sift Tables Book52 Charge55 R64A15 Rows68
variable {N : ℕ}

/-- The marked-positive late slice sharpens the necessary residual condition.
The term R70A15.markedSpill is a positive slice of the rows outside the
three direct groups, so it is subtracted from the signed residual obligation. -/
theorem remainder_minus_markedSpill
    (hn : threshold ≤ N) (he : Even N) (D F G : Finset ℕ → ℝ)
    (hd : ∀ t ∈ Scheme53.eligible N [0,4],
      (modulus t:ℝ) * Kernel53.level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ))
    (hf : ∀ t ∈ Scheme53.eligible N [2,4],
      (modulus t:ℝ) * F t ≤ (N:ℝ)^(0.4999:ℝ))
    (hg : ∀ t ∈ Scheme53.eligible N [4,6],
      (modulus t:ℝ) * G t ≤ (N:ℝ)^(0.4999:ℝ))
    (h : Rows68.remainder N false +
      Rows68.gap N (R66A04.direct N D) (Barrier67.directCredit N F)
        (R66A06.directCredit N G) ≤ 0.00613919354727 * H N) :
    Rows68.remainder N false - R70A15.markedSpill N <
      -0.618180077618385586795 * H N + 1.005057 * totalErr N := by
  have hr := Rows68.necessary hn he D F G hd hf hg h
  have hm := R70A15.marked_lower hn he
  linarith only [hr, hm]

#print axioms remainder_minus_markedSpill
end Article169.R71A17
