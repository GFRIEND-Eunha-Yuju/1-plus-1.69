import Q07
import Route59.Window59
import Route60.Q15

/-! R62-Q05.

This file isolates the second branch of the shifted route.  The first theorem
is the exact producer interface consumed by the Q07 bridge.  The last theorem
is an interface-level obstruction: it records, in Lean, that the currently
available scalar upper estimates do not imply that producer.  The obstruction
is an abstract real-data witness and says nothing about the actual prime sums.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000
open scoped Classical
open Finset

namespace Article169.R62Q05

/-- The exact weighted actual-prime estimate still needed by Q07. -/
def actualPrimeBound (N : ℕ) : Prop :=
  0.5775 * ((Shift59.long N).card : ℝ) - Q07.longMidDebit N ≤
    0.73315721247 * H N

/-- A genuine producer of this proposition closes the shifted-net branch. -/
theorem shiftedNet_of_actualPrimeBound {N : ℕ}
    (hactual : actualPrimeBound N) :
    Shift59.shiftedNet N 0.2945 ≤ 0.73315721247 * H N := by
  exact Q07.shifted_upper_of_actual_prime_estimate hactual

/-- The transposed form is exactly the same missing estimate. -/
theorem shiftedNet_of_weightedActualPrimeBound {N : ℕ}
    (hactual :
      0.5775 * ((Shift59.long N).card : ℝ) -
          ∑ q ∈ BQ12.strip N,
            Base57.pay N q *
              ((Shift59.long N).filter (fun p => q ∣ N - p)).card ≤
        0.73315721247 * H N) :
    Shift59.shiftedNet N 0.2945 ≤ 0.73315721247 * H N := by
  exact Q07.shifted_upper_of_weighted_actual_prime_estimate hactual

/-- The long anchors are a subset of the single anchors. -/
theorem long_card_le_single (N : ℕ) :
    ((Shift59.long N).card : ℝ) ≤ ((Base59.single N).card : ℝ) := by
  apply Nat.cast_le.mpr
  exact card_le_card (by
    unfold Shift59.long
    exact filter_subset _ _)

/-- The middle-strip debit is nonnegative. -/
theorem longMidDebit_nonneg (N : ℕ) : 0 ≤ Q07.longMidDebit N := by
  unfold Q07.longMidDebit
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by
    unfold Base57.pay Base57.y
    exact le_max_left _ _))

/-- What the current single-card estimate proves without a new debit lower
bound.  It is strictly weaker than the required 0.73315721247 coefficient. -/
theorem current_scalar_bound {N : ℕ}
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.5775 * ((Shift59.long N).card : ℝ) - Q07.longMidDebit N <
      (0.5775 * 2.0692325365) * H N := by
  have hcard := long_card_le_single N
  have hsingle := Window59.upper hn he hb
  have hdebit := longMidDebit_nonneg N
  have hscale :
      0.5775 * ((Shift59.long N).card : ℝ) ≤
        0.5775 * ((Base59.single N).card : ℝ) := by
    exact mul_le_mul_of_nonneg_left hcard (by norm_num)
  have hstrict :
      0.5775 * ((Base59.single N).card : ℝ) <
        0.5775 * (2.0692325365 * H N) := by
    exact mul_lt_mul_of_pos_left hsingle (by norm_num)
  calc
    0.5775 * ((Shift59.long N).card : ℝ) - Q07.longMidDebit N ≤
        0.5775 * ((Shift59.long N).card : ℝ) := by linarith
    _ ≤ 0.5775 * ((Base59.single N).card : ℝ) := hscale
    _ < 0.5775 * (2.0692325365 * H N) := hstrict
    _ = (0.5775 * 2.0692325365) * H N := by ring

/-- The numerical gap left by that inherited scalar bound. -/
theorem current_scalar_constant_gap :
    (0.73315721247 : ℝ) < 0.5775 * 2.0692325365 := by
  norm_num

/-- The present scalar interfaces are insufficient on their own.  Here S is
an upper-bound proxy for the single-card count, L for the long-card count, D
for the middle debit, T for the existing paid estimate, and E for its error.
This is an abstract interface witness, not an assertion about any actual N. -/
theorem scalar_interfaces_do_not_produce :
    ∃ S L D T E h : ℝ,
      0 ≤ h ∧ 0 ≤ D ∧ 0 ≤ T ∧ 0 ≤ E ∧ L ≤ S ∧
      S < 2.0692325365 * h ∧
      T ≤ 0.45839597092 * h + 19.916928 * E ∧
      ¬ (0.5775 * L - D ≤ 0.73315721247 * h) := by
  refine ⟨2, 2, 0, 0, 0, 1, ?_⟩
  norm_num

end Article169.R62Q05
#print axioms Article169.R62Q05.shiftedNet_of_actualPrimeBound
#print axioms Article169.R62Q05.shiftedNet_of_weightedActualPrimeBound
#print axioms Article169.R62Q05.current_scalar_bound
#print axioms Article169.R62Q05.scalar_interfaces_do_not_produce
