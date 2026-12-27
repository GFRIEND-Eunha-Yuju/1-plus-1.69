import LowSpillAudit72
import R72Anomaly

/-! R72 overlap and low-spill audit.

This file separates a genuine positive marked slice from a usable positive
net margin.  The former is available under the uniform prefix estimate.  The
latter cannot be obtained by adding the marked slice to the overlap account,
because the same slice is already contained in the spill term.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.R72OverlapLowMargin
open Finset Filter Sift Base59 Finish67 Charge55 R70A15 R71A15
variable {N : ℕ}

/-- The marked slice has the printed quantitative lower bound. -/
theorem marked_quantitative
    (hn : threshold ≤ N) (he : Even N) :
    0.00383009723009 * H N - 1.005057 * totalErr N <
      R70A15.markedSpill N :=
  R70A15.marked_lower hn he

/-- Under the uniform prefix estimate, the marked slice is strictly positive. -/
theorem marked_strict_positive
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0 < R70A15.markedSpill N :=
  LowSpillAudit72.markedSpill_positive_of_uniform hn he hb

/-- The exact overlap identity.  The marked slice is paid from the spill
account already present in . -/
theorem overlap_marked_identity (N : ℕ) :
    R71A04.overlapCharge N + R70A15.markedSpill N =
      R70A04.independent N - (589 / 1698 : ℝ) * R70A04.lowHits N -
        R71A04.surplusSum N -
        (Finish67.spill N - R70A15.markedSpill N) := by
  unfold R71A04.overlapCharge
  ring

/-- The residual spill-minus-marked term is nonnegative. -/
theorem spill_minus_marked_nonnegative
    (hn : threshold ≤ N) :
    0 ≤ Finish67.spill N - R70A15.markedSpill N :=
  R72Anomaly.spill_minus_marked_nonneg hn

/-- The positive marked slice cannot be counted as an additional overlap
credit.  Its exact net contribution is at most zero after the existing spill
account is retained. -/
theorem no_extra_marked_credit
    (hn : threshold ≤ N) :
    R71A04.overlapCharge N + R70A15.markedSpill N ≤
      R70A04.independent N - (589 / 1698 : ℝ) * R70A04.lowHits N -
        R71A04.surplusSum N := by
  rw [overlap_marked_identity]
  linarith [spill_minus_marked_nonnegative hn]

/-- The exact signed amount discarded when the previous inequality is used. -/
theorem marked_net_residual (N : ℕ) :
    (R71A04.overlapCharge N + R70A15.markedSpill N) -
      (R70A04.independent N - (589 / 1698 : ℝ) * R70A04.lowHits N -
        R71A04.surplusSum N) =
      -(Finish67.spill N - R70A15.markedSpill N) := by
  rw [overlap_marked_identity]
  ring

/-- The proposed low term is definitionally empty on its summation domain. -/
theorem low_spill_identically_zero (N : ℕ) :
    R71A15.lowSpill N = 0 :=
  LowSpillAudit72.lowSpill_eq_zero N

/-- Consequently no positive constant can be extracted uniformly from the
current  definition. -/
theorem low_spill_no_uniform_positive :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, c ≤ R71A15.lowSpill N :=
  LowSpillAudit72.no_uniform_strict_positive_lower

end Article169.R72OverlapLowMargin

#print axioms Article169.R72OverlapLowMargin.marked_quantitative
#print axioms Article169.R72OverlapLowMargin.marked_strict_positive
#print axioms Article169.R72OverlapLowMargin.overlap_marked_identity
#print axioms Article169.R72OverlapLowMargin.spill_minus_marked_nonnegative
#print axioms Article169.R72OverlapLowMargin.no_extra_marked_credit
#print axioms Article169.R72OverlapLowMargin.marked_net_residual
#print axioms Article169.R72OverlapLowMargin.low_spill_identically_zero
#print axioms Article169.R72OverlapLowMargin.low_spill_no_uniform_positive
