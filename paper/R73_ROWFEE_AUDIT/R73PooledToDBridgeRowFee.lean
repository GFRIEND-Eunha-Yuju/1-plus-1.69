import Budget64

/-!
# R73 corrected Pooled-to-D bridge through Budget64.rowFee

`Budget64.exact_joint` fixes the fee assignment produced by the joint ledger.
The pooled error is `Budget64.rowFee N`, the group error is
`Budget64.balance N`, and the pricing error is `Budget64.edgeFee N`.

The decimal `1.699998` is a separate requested target for the `Joint.Pooled`
parameter. It is not supplied by `Budget64.exact_joint`. A target theorem using
that decimal therefore needs either the explicit row-fee equality
`Budget64.rowFee N = 1.699998` or an independent target-fee certificate.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open scoped Classical

namespace Article169.R73PooledToDBridgeRowFee
open Article169

/-- `Budget64.exact_rows` supplies the pooled ledger at its exact row fee. -/
theorem pooled_at_rowFee {N : ℕ} (hn : threshold ≤ N) :
    Joint.Pooled N (Budget64.rowFee N) := by
  exact (Budget64.exact_rows hn (Budget64.rowFee N)).mpr le_rfl

/-- `Budget64.exact_edge` supplies the pricing ledger at its exact edge fee. -/
theorem upper_at_edgeFee {N : ℕ} (hn : threshold ≤ N) :
    Pricing.Upper N (Budget64.edgeFee N) := by
  exact (Budget64.exact_edge hn (Budget64.edgeFee N)).mpr le_rfl

/-- The exact row-fee assignment, together with `Test`, closes the budget. -/
theorem d_b170_of_budget64_test
    {N : ℕ} (hn : threshold ≤ N)
    (hTest : Budget64.Test N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  rcases hTest with ⟨hE, hG⟩
  have hP : Joint.Pooled N (Budget64.rowFee N) := pooled_at_rowFee hn
  have hU : Pricing.Upper N (Budget64.edgeFee N) := upper_at_edgeFee hn
  have hFee :
      Budget64.rowFee N + Budget64.balance N + Budget64.edgeFee N + 1 / 10^98
        ≤ 1 / 25000 := by
    unfold Budget64.balance
    linarith
  exact Joint.from_groups hn hP hG hU hE hFee

/-- `Budget64.exact_joint` feeds its exact row-fee assignment into the D bridge. -/
theorem d_b170_of_joint46
    {N : ℕ} (hJ : Joint46) (he : Even N) (hn : threshold ≤ N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  exact d_b170_of_budget64_test hn ((Budget64.exact_joint.mp hJ) N he hn)

/-- A target pooled parameter is obtained from `rowFee` only with its own
explicit comparison. This is the parameter connection used by the target
specialization. -/
theorem target_er_1p699998_of_rowFee
    {N : ℕ} (hn : threshold ≤ N)
    (hRow : Budget64.rowFee N ≤ (1.699998 : ℝ)) :
    Joint.Pooled N (1.699998 : ℝ) := by
  exact (Budget64.exact_rows hn (1.699998 : ℝ)).mpr hRow

/-- The target-decimal bridge remains conditional on the target fee ledger. -/
theorem target_er_1p699998_to_D_b170_of_rowFee
    {N : ℕ} (hn : threshold ≤ N)
    {ea eb : ℝ}
    (hRow : Budget64.rowFee N ≤ (1.699998 : ℝ))
    (hG : Joint.Groups N ea)
    (hU : Pricing.Upper N eb)
    (hE : 1 / 10^98 ≤ ea)
    (hFee :
      (1.699998 : ℝ) + ea + eb + 1 / 10^98 ≤ 1 / 25000) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  exact Joint.from_groups hn (target_er_1p699998_of_rowFee hn hRow)
    hG hU hE hFee

/-- If the exact row fee equals the target decimal, `Budget64.Test` supplies
both the pooled witness and the matching fee inequality. -/
theorem target_er_1p699998_to_D_b170_of_exact_rowFee
    {N : ℕ} (hn : threshold ≤ N)
    (hTest : Budget64.Test N)
    (hEq : Budget64.rowFee N = (1.699998 : ℝ)) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  rcases hTest with ⟨hE, hG⟩
  have hP : Joint.Pooled N (1.699998 : ℝ) := by
    rw [← hEq]
    exact pooled_at_rowFee hn
  have hU : Pricing.Upper N (Budget64.edgeFee N) := upper_at_edgeFee hn
  have hFee :
      (1.699998 : ℝ) + Budget64.balance N + Budget64.edgeFee N + 1 / 10^98
        ≤ 1 / 25000 := by
    rw [← hEq]
    unfold Budget64.balance
    linarith
  exact Joint.from_groups hn hP hG hU hE hFee

#print axioms pooled_at_rowFee
#print axioms upper_at_edgeFee
#print axioms d_b170_of_budget64_test
#print axioms d_b170_of_joint46
#print axioms target_er_1p699998_of_rowFee
#print axioms target_er_1p699998_to_D_b170_of_rowFee
#print axioms target_er_1p699998_to_D_b170_of_exact_rowFee
end Article169.R73PooledToDBridgeRowFee
