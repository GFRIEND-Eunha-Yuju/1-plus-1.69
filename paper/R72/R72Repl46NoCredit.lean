import R72ExactReplacement46

set_option autoImplicit false

namespace Article169.R72ExactReplacement46

/-- The one-stage source field of the shipped [4,6] row is exactly zero. -/
theorem source_one_stage_credit_eq_zero : (T : ℝ) = 0 := by
  norm_num [T]

/-- A transfer envelope records a nonnegative error charge and an optional
credit that is claimed to reach the Track-G target. -/
def transferEnvelope (error credit : ℝ) : Prop :=
  0 ≤ error ∧ target ≤ rowValue - etaIntFix - error + credit

/-- Any credit below the exact deficit plus the charged error is insufficient. -/
theorem no_credit_below_deficit_plus_error {error credit : ℝ}
    (hcredit : credit < replacementDeficit + error) :
    ¬ transferEnvelope error credit := by
  intro h
  rcases h with ⟨_, htarget⟩
  unfold replacementDeficit at hcredit
  linarith

/-- The shipped source value T = 0 cannot pay the replacement deficit. -/
theorem source_credit_cannot_pay_deficit :
    (T : ℝ) < replacementDeficit := by
  rw [source_one_stage_credit_eq_zero]
  exact replacementDeficit_pos

/-- Zero extra credit cannot satisfy the replacement envelope, for any
nonnegative transfer error. -/
theorem zero_credit_transfer_fails {error : ℝ} (herror : 0 ≤ error) :
    ¬ transferEnvelope error 0 := by
  apply no_credit_below_deficit_plus_error
  have hsum : 0 < replacementDeficit + error :=
    add_pos_of_pos_of_nonneg replacementDeficit_pos herror
  simpa using hsum

/-- Every nonpositive credit fails the same envelope. -/
theorem nonpositive_credit_transfer_fails {error credit : ℝ}
    (herror : 0 ≤ error) (hcredit : credit ≤ 0) :
    ¬ transferEnvelope error credit := by
  apply no_credit_below_deficit_plus_error
  have hsum : 0 < replacementDeficit + error :=
    add_pos_of_pos_of_nonneg replacementDeficit_pos herror
  linarith

/-- The signed progression remainder appearing in idealTable1H_eq. -/
def signedTransferRemainder (ePar eChild eGrand : ℝ) : ℝ :=
  ePar - eChild + eGrand

/-- Three absolute remainder bounds imply the standard lower envelope
-3 delta for the signed combination. -/
theorem signedTransferRemainder_lower {δ ePar eChild eGrand : ℝ}
    (hPar : |ePar| ≤ δ)
    (hChild : |eChild| ≤ δ)
    (hGrand : |eGrand| ≤ δ) :
    -3 * δ ≤ signedTransferRemainder ePar eChild eGrand := by
  have hPar' := abs_le.mp hPar
  have hChild' := abs_le.mp hChild
  have hGrand' := abs_le.mp hGrand
  unfold signedTransferRemainder
  linarith

/-- The absolute-error interface can only lower the usable row value. -/
theorem absolute_transfer_lower_envelope_fails {δ : ℝ} (hδ : 0 ≤ δ) :
    rowValue - etaIntFix - 3 * δ < target := by
  have h3 : 0 ≤ 3 * δ := by
    exact mul_nonneg (by norm_num) hδ
  exact no_nonneg_error_fills_target h3

/-- If the absolute-error lower envelope reaches the target after an
additional credit, that credit must pay the exact deficit and the full
3 delta charge. -/
theorem absolute_transfer_credit_must_cover {δ credit : ℝ}
    (hδ : 0 ≤ δ)
    (hreach : target ≤ rowValue - etaIntFix - 3 * δ + credit) :
    replacementDeficit + 3 * δ ≤ credit := by
  have h3 : 0 ≤ 3 * δ := by
    exact mul_nonneg (by norm_num) hδ
  unfold replacementDeficit
  linarith [h3]

#print axioms Article169.R72ExactReplacement46.source_one_stage_credit_eq_zero
#print axioms Article169.R72ExactReplacement46.no_credit_below_deficit_plus_error
#print axioms Article169.R72ExactReplacement46.nonpositive_credit_transfer_fails
#print axioms Article169.R72ExactReplacement46.signedTransferRemainder_lower
#print axioms Article169.R72ExactReplacement46.absolute_transfer_lower_envelope_fails
#print axioms Article169.R72ExactReplacement46.absolute_transfer_credit_must_cover

end Article169.R72ExactReplacement46
