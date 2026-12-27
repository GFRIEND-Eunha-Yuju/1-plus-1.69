import R72PooledMono
import E70

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical

namespace Article169.CorrectedLedgerAssembly73
open Article169 Filter Finset Sift Charge55

/-- Exact real coefficient recorded by the corrected R71 ledger.
This is the numerator from `RationalLedger71.final_correct_value`. -/
def correctedLedgerCoeff : ℝ :=
  318086877197383169608027973 / 5000000000000000000000000

/-- Exact residual between the target lower-sieve coefficient and the corrected
ledger coefficient. -/
def correctedLedgerGap : ℝ :=
  4517094064139306786295839 / 35000000000000000000000000

 theorem target_coefficient_identity :
    R - 18 * (1.699998 : ℝ) = correctedLedgerCoeff + correctedLedgerGap := by
  norm_num [R, correctedLedgerCoeff, correctedLedgerGap]

 theorem corrected_gap_positive : 0 < correctedLedgerGap := by
  norm_num [correctedLedgerGap]

 theorem corrected_ledger_below_target :
    correctedLedgerCoeff < R - 18 * (1.699998 : ℝ) := by
  rw [target_coefficient_identity]
  linarith [corrected_gap_positive]

/-- The current analytic `Tail70.moments` source uses the larger mixed-term
coefficient.  The corrected scalar ledger uses the smaller transcription value.
This arithmetic discrepancy must be resolved by a new analytic producer before
that scalar can be used as a proof of the target margin. -/
theorem source_vs_corrected_mixed_term :
    (2.1712685 : ℝ) - 0.21712685 = 1.95414165 := by
  norm_num

/-- Exact target assembly from the corrected ledger.  `C` is the additional
analytic credit.  This theorem contains no unproved analytic estimate. -/
theorem pooled_of_corrected_ledger
    {N : ℕ} (hn : threshold ≤ N) (C : ℝ)
    (hcredit : correctedLedgerGap * H N ≤ C)
    (hledger : correctedLedgerCoeff * H N + C ≤
      sumAP N (small N ordinary) (Joint.combined N)) :
    Joint.Pooled N 1.699998 := by
  have hsum : (R - 18 * (1.699998 : ℝ)) * H N ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
    rw [target_coefficient_identity]
    linarith
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  exact hsum

/-- A scalar witness showing that the corrected coefficient by itself does not
reach the target coefficient.  This is a ledger audit, not an arithmetic
counterexample to the Goldbach statement. -/
theorem corrected_ledger_alone_insufficient :
    ∃ h s : ℝ,
      0 < h ∧ correctedLedgerCoeff * h ≤ s ∧
      ¬ (R - 18 * (1.699998 : ℝ)) * h ≤ s := by
  refine ⟨1, correctedLedgerCoeff, by norm_num, by norm_num, ?_⟩
  have hg := corrected_gap_positive
  rw [target_coefficient_identity]
  linarith

/-- The 0.5004 tail-price improvement is strictly smaller than the corrected
ledger gap.  It cannot close the target by itself. -/
theorem tail_gain_below_corrected_gap :
    Article169.E70.tailParameterGain < correctedLedgerGap := by
  have ht := Article169.E70.tail_parameter_gain_tight
  norm_num [correctedLedgerGap] at ht ⊢
  linarith

/-- Correct monotonicity direction for `Joint.Pooled`. -/
theorem pooled_target_implies_current
    {N : ℕ} (hH : 0 ≤ H N)
    (h : Joint.Pooled N 1.699998) :
    Joint.Pooled N 1.710929119554 :=
  Article169.R72PooledMono.target_implies_current hH h

#print axioms source_vs_corrected_mixed_term
#print axioms target_coefficient_identity
#print axioms pooled_of_corrected_ledger
#print axioms corrected_ledger_alone_insufficient
#print axioms tail_gain_below_corrected_gap
#print axioms pooled_target_implies_current
end Article169.CorrectedLedgerAssembly73
