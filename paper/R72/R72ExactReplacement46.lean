import Mathlib

set_option autoImplicit false

namespace Article169.R72ExactReplacement46

/-- The exact integer certificate values in the existing split row [4,6]. -/
def SC : ℕ := 2 ^ 64
def P : ℕ := 1335620762689461160985335500968638941796443411705410249089
def N : ℕ := 913684087620778822566623292754381357345353760690223431761
def T : ℕ := 0

/-- The exact lower value produced by the current R_4_6 kernel certificate. -/
noncomputable def rowValue : ℝ := ((P : ℝ) + T - N) / (SC : ℝ) ^ 3

/-- The Track-G replacement price for [4,6]. -/
noncomputable def target : ℝ := (16892263231 : ℝ) / 250000000000

/-- The fixed outward integral error used by the row-transfer chain. -/
noncomputable def etaIntFix : ℝ := 5 / 10 ^ 7

/-- The exact value of the current certificate. -/
theorem rowValue_eq :
    rowValue =
      (26371042191792646151169513013391099028193103188449176083 : ℝ) /
        392318858461667547739736838950479151006397215279002157056 := by
  unfold rowValue SC P N T
  norm_num

/-- The exact pre-error shortfall against the Track-G price. -/
theorem preErrorGap_eq :
    target - rowValue =
      (33586796554451564294448739132395347001156765943345237555425789 : ℝ) /
        95780971304118053647396689196894323976171195136475136000000000000 := by
  rw [rowValue_eq]
  unfold target
  norm_num

theorem preErrorGap_pos : 0 < target - rowValue := by
  rw [preErrorGap_eq]
  positivity

theorem rowValue_lt_target : rowValue < target := by
  linarith [preErrorGap_pos]

theorem etaIntFix_nonneg : 0 ≤ etaIntFix := by
  unfold etaIntFix
  positivity

/-- The exact deficit after paying the fixed integral error. -/
noncomputable def replacementDeficit : ℝ := target - (rowValue - etaIntFix)

theorem replacementDeficit_eq :
    replacementDeficit =
      (33634687040103623321272437476993794163144851540913475123425789 : ℝ) /
        95780971304118053647396689196894323976171195136475136000000000000 := by
  unfold replacementDeficit etaIntFix
  rw [rowValue_eq]
  unfold target
  norm_num

theorem replacementDeficit_pos : 0 < replacementDeficit := by
  rw [replacementDeficit_eq]
  positivity

theorem replacementDeficit_lower :
    (3511625 : ℝ) / 10 ^ 10 < replacementDeficit := by
  rw [replacementDeficit_eq]
  norm_num

/-- The required main-term lower bound before the fixed error is paid. -/
noncomputable def requiredIntegral : ℝ := target + etaIntFix

theorem requiredIntegral_eq :
    requiredIntegral = (16892388231 : ℝ) / 250000000000 := by
  unfold requiredIntegral target etaIntFix
  norm_num

/-- Any genuine nonnegative error in the transfer chain decreases the usable lower bound. -/
theorem no_nonneg_error_fills_target {e : ℝ} (he : 0 ≤ e) :
    rowValue - etaIntFix - e < target := by
  have hrow : rowValue < target := rowValue_lt_target
  have heta : 0 ≤ etaIntFix := etaIntFix_nonneg
  linarith

/-- Any proposed extra credit must at least cover the exact replacement deficit. -/
theorem credit_must_cover_deficit {c : ℝ}
    (hc : target ≤ rowValue - etaIntFix + c) :
    replacementDeficit ≤ c := by
  unfold replacementDeficit
  linarith

/-- The exact replacement budget before any additional error is paid. -/
theorem exact_replacement_budget :
    rowValue + replacementDeficit = requiredIntegral := by
  unfold replacementDeficit requiredIntegral
  linarith

/-- With an additional nonnegative error, the credit must cover both the exact
    deficit and that error. -/
theorem credit_must_cover_deficit_plus_error {e c : ℝ}
    (_he : 0 ≤ e)
    (hc : target ≤ rowValue - etaIntFix - e + c) :
    replacementDeficit + e ≤ c := by
  unfold replacementDeficit
  linarith

/-- The existing certificate plus its fixed error cannot itself instantiate the
    [4,6] replacement at the Track-G target. -/
theorem existing_row_budget_fails :
    rowValue - etaIntFix < target := by
  simpa using no_nonneg_error_fills_target (e := 0) (by norm_num)

end Article169.R72ExactReplacement46
