import R61.Base61

/-!
R61 Q14. An independent exact-rational LP certificate for the remaining
continuous analytic-budget model. This file states only an abstract finite
model. It does not assert that the model bounds hold for the actual primes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

namespace Article169.BQ14R61

/-- The three interval lengths used by the dual certificate. -/
def leftLength : Rat := 9 / 200
def middleLength : Rat := 1 / 10
def rightLength : Rat := 9 / 200

/-- A finite LP objective for the three paired-cost panels. -/
def panelObjective (left middle right : Rat) : Rat :=
  leftLength * left + middleLength * middle + rightLength * right

theorem panel_lengths_exact :
    leftLength * 43 + middleLength * 32 + rightLength * 15 = 581 / 100 := by
  norm_num [leftLength, middleLength, rightLength]

/-- The interval lengths form a feasible dual multiplier. -/
theorem dual_certificate {left middle right : Rat}
    (hleft : 43 <= left) (hmiddle : 32 <= middle) (hright : 15 <= right) :
    581 / 100 <= panelObjective left middle right := by
  unfold panelObjective
  rw [show leftLength = 9 / 200 by rfl,
    show middleLength = 1 / 10 by rfl,
    show rightLength = 9 / 200 by rfl]
  linarith

/-- An abstract feasible point for the exact rational obstruction model. -/
structure FeasibleModel where
  root : Rat
  expense : Rat
  left : Rat
  middle : Rat
  right : Rat
  root_cap : root < 533 / 100
  expense_nonneg : 0 <= expense
  left_panel : 43 <= left
  middle_panel : 32 <= middle
  right_panel : 15 <= right

/-- The certified model gap is strictly below -12/25. -/
theorem feasible_gap (m : FeasibleModel) :
    m.root - panelObjective m.left m.middle m.right - m.expense < -12 / 25 := by
  have hcost := dual_certificate m.left_panel m.middle_panel m.right_panel
  have hroot := m.root_cap
  have hexp := m.expense_nonneg
  linarith

/-- In particular, the model cannot have a nonnegative remaining margin. -/
theorem no_nonnegative_margin (m : FeasibleModel) :
    Not (0 <= m.root - panelObjective m.left m.middle m.right - m.expense) := by
  intro hmargin
  have hgap := feasible_gap m
  linarith

/-- The exact rational gap between the dual lower bound and the root cap. -/
theorem exact_gap : (581 : Rat) / 100 - 533 / 100 = 12 / 25 := by
  norm_num

/-- The certificate uses no rounding: all three dual weights are positive. -/
theorem dual_weights_positive :
    And (0 < leftLength) (And (0 < middleLength) (0 < rightLength)) := by
  norm_num [leftLength, middleLength, rightLength]

end Article169.BQ14R61
