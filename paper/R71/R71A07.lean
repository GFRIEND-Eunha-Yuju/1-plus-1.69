import R70A11
import R70A12

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical

namespace Article169.R71A07

open Real Sift Charge55 Duo55 GoldbachBelowTwo.Sieve

variable {N : ℕ}

/-- The marked error is a sub-sum of the total error, so the root error
splits into the disjoint marked component and its complement. -/
theorem marked_complement_nonneg (N : ℕ) :
    0 ≤ Charge55.totalErr N - R70A12.markedErr N := by
  exact sub_nonneg.mpr (R70A12.marked_le N)

/-- Root minus the singleton contribution, with the marked error separated
from the complementary error budget. -/
theorem root_minus_singles_split (hn : threshold ≤ N) (he : Even N) :
    55.756884337294 * H N + 232.190749692 * (H N / log N) -
        18.00000000000018 * (Charge55.totalErr N - R70A12.markedErr N) -
        14.83018870000118 * R70A12.markedErr N <
      18 * Book52.sift N ordinary - Duo55.singles N := by
  have h := R70A12.root_singles hn he
  linarith only [h]

/-- Integrated root-minus-singles bound after charging the first AP fee.
The first fee and its omitted-incidence credit are added as a separate charge,
while the marked error remains in its own component. -/
theorem root_minus_singles_with_first_fee (hn : threshold ≤ N) (he : Even N) :
    55.756884337294 * H N + 232.190749692 * (H N / log N) -
        18.00000000000018 * (Charge55.totalErr N - R70A12.markedErr N) -
        14.83018870000118 * R70A12.markedErr N -
        (0.859978141 * H N + 4.7547168 * Charge55.totalErr N) <
      18 * Book52.sift N ordinary - Duo55.singles N - Top.feeAP N 0 -
        1.5849056 * R66A17.omitted N := by
  have hr := root_minus_singles_split hn he
  have hf := R70A11.first_fee hn he
  linarith only [hr, hf]

end Article169.R71A07
