import R70A04
import R70A15

/-! A combined actual-prime inequality.  The rank-three overlap refund is
kept as an explicit support credit, while the mixed-support spill is retained
on the actual-prime side of the estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000
open scoped Classical
namespace Article169.R71A04
open Finset Filter Sift Base59 Finish67 R66A11
variable {N : ℕ}

def surplusSum (N : ℕ) : ℝ :=
  ∑ p ∈ active N 4, Article169.R70A04.surplus N p

def overlapCharge (N : ℕ) : ℝ :=
  Article169.R70A04.independent N -
    (589 / 1698 : ℝ) * Article169.R70A04.lowHits N -
    surplusSum N - Finish67.spill N

theorem overlap_charge (hn : threshold ≤ N) :
    Finish67.charge N ≤ overlapCharge N := by
  have hj := Article169.R70A04.joint hn
  have ho := Article169.R70A04.overlap_lower hn
  have hs : 0 ≤ surplusSum N := by
    unfold surplusSum
    exact sum_nonneg fun _ hp =>
      (Article169.R70A04.surplus_pos hp).le
  unfold Article169.R70A04.gain at hj
  unfold overlapCharge surplusSum Finish67.charge
  linarith

/-- The actual short-prime count sees the combined rank charge and the
mixed-support spill separately. -/
theorem actual_prime (hn : threshold ≤ N) (he : Even N) :
    0.61310720108111 * H N - 197.814903 * Charge55.totalErr N -
      Article169.R70A15.markedSpill N - Article169.R70A04.best N <
      (D b170 N : ℝ) := by
  have hs := Article169.R70A15.short_with_remainder hn he
  have hb := (Article169.R70A04.charge_bound hn).1
  unfold Finish67.charge at hs hb
  have hshort :
      0.61310720108111 * H N - 197.814903 * Charge55.totalErr N -
        Article169.R70A15.markedSpill N - Article169.R70A04.best N <
        ((Band59.short N).card : ℝ) := by
    linarith
  exact lt_of_lt_of_le hshort
    (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index, b170])))

/-- The explicit overlap version of the actual-prime inequality, before
choosing between the two charge bounds. -/
theorem actual_prime_overlap (hn : threshold ≤ N) (he : Even N) :
    0.61310720108111 * H N - 197.814903 * Charge55.totalErr N -
      Article169.R70A15.markedSpill N - Article169.R71A04.overlapCharge N <
      (D b170 N : ℝ) := by
  have hs := Article169.R70A15.short_with_remainder hn he
  have hc := overlap_charge hn
  unfold Finish67.charge at hs hc
  have hshort :
      0.61310720108111 * H N - 197.814903 * Charge55.totalErr N -
        Article169.R70A15.markedSpill N - overlapCharge N <
        ((Band59.short N).card : ℝ) := by
    linarith
  exact lt_of_lt_of_le hshort
    (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index, b170])))

#print axioms Article169.R71A04.overlap_charge
#print axioms Article169.R71A04.actual_prime
#print axioms Article169.R71A04.actual_prime_overlap
end Article169.R71A04
