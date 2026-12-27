# R73 rows weighted error and Fast8 budget

This release adds a certificate constructor and two kernel-checked components for the 190-row certificate.

## Added files and theorems

RowsFast8From190.lean provides the parameterized constructor Rows170Certificate190 and assembleRows170PremisesEv. It consumes the four existing analytic certificate objects and introduces no witness values.

GoldbachBelowTwo.Lower170.Wire.rows190_amp_sum_exact

    sum (Rows170.rows.map Rows170.Row.amp) = 1755773289 / 2500000

GoldbachBelowTwo.Lower170.Wire.rows190_weighted_error_le

A rough-error bound and a pointwise bound on every shipped row imply the exact weighted charge bound using the 190-row amplitude total.

GoldbachBelowTwo.Rows170G.rowsG_amp_sum_fast8_replay

    sum (rowsG.map Row.amp) = 3747960713 / 5000000

GoldbachBelowTwo.Rows170G.rowsFast8_budget_of_rows190_bounds

Pointwise shipped-row bounds on Rows170.rows, a rough bound, and explicit bounds for the three replacement errors imply

    18 * R.eRough + sum (rowsG.map (amp * selectedError)) ≤ 18 * (21323 / 10^9)

The three keys are copied from the formal replS_eq declaration in GoldbachBelowTwo/Farm/rows_drop_singles/RowsDropSinglesStatement.lean. The component repeats the key list so it can be compiled in isolation.

## Verification

The sources were compiled on ZhangLabCQMU-3 with Lean 4.36.0. The audit output is in RowsWeightedFast8Audit.log.

The four audited declarations depend only on propext, Classical.choice, and Quot.sound.

No sorry or admit occurs in the three proof files. The #print axioms commands in the separate audit file are intentional audit commands.

## Scope

This closes the weighted-error arithmetic and the Fast8 budget implication. It does not create a closed Rows170PremisesEv. The theorem still requires the rough bound, the 190 pointwise row bounds, and the three replacement-error bounds as hypotheses.

The analytic producers for those hypotheses, the replacement row lower bounds, and the remaining root binders are still separate obligations. This release therefore records a verified component and does not claim that 1+1.699998 has reached unconditional full closure.
