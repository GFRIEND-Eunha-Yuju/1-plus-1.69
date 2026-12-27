import Strong66

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical

namespace Article169.G4StageAudit

/-- The credit function recorded by the R73 reference assembly. -/
def r73StageCredit (k : ℕ) : ℝ :=
  (if k = 0 then 31489324427750 else if k = 1 then 22151785559228 else
    if k = 2 then 7498788642322 else if k = 3 then 880630758098 else
    if k = 4 then -1 else 0) / 10 ^ (15 : ℕ)

/-- The k=3 value in FinalBinders.G4Stages, copied from G4FreeWitness.rank7Rounded. -/
def finalRank7Rounded (k : ℕ) : ℝ :=
  if k = 3 then 44 / 10000 else
    if k = 0 then 31489324427750 / 10 ^ (15 : ℕ) else
    if k = 1 then 22151785559228 / 10 ^ (15 : ℕ) else
    if k = 2 then 7498788642322 / 10 ^ (15 : ℕ) else
    if k = 4 then -(1 : ℝ) / 10 ^ (15 : ℕ) else 0

theorem r73_stage_credit_three :
    r73StageCredit 3 = 880630758098 / 10 ^ (15 : ℕ) := by
  norm_num [r73StageCredit]

theorem final_rank7_rounded_three :
    finalRank7Rounded 3 = 44 / 10000 := by
  norm_num [finalRank7Rounded]

/-- Exact gap between the R73 assembly credit and the final binder credit at k=3. -/
theorem r73_to_final_k3_gap :
    finalRank7Rounded 3 - r73StageCredit 3 =
      3519369241902 / 10 ^ (15 : ℕ) := by
  norm_num [finalRank7Rounded, r73StageCredit]

/-- The two credit functions are different, so the R73 assembly cannot be
plugged into the final binder by definitional equality. -/
theorem r73_credit_ne_final_credit :
    r73StageCredit ≠ finalRank7Rounded := by
  intro h
  have h3 := congrFun h 3
  norm_num [finalRank7Rounded, r73StageCredit] at h3

theorem r73_credit_three_lt_final :
    r73StageCredit 3 < finalRank7Rounded 3 := by
  norm_num [finalRank7Rounded, r73StageCredit]

#print axioms r73_stage_credit_three
#print axioms final_rank7_rounded_three
#print axioms r73_to_final_k3_gap
#print axioms r73_credit_ne_final_credit
#print axioms r73_credit_three_lt_final

end Article169.G4StageAudit
