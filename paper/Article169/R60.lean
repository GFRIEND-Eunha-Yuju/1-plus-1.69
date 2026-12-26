import Article169.Cut

/-! Transfer the separate remainder and angular budgets to the counting bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Article169.R60

/-- Retain the adjusted price before rounding the final coefficient. -/
theorem adjusted_margin :
    (3439258746544 : ℝ)/10^18 <
      (R-P-A)/18 - 1/25000 - Pricing.adjusted * Real.log (500000/349999) ∧
    (R-P-A)/18 - 1/25000 - Pricing.adjusted * Real.log (500000/349999) <
      (3439258746545 : ℝ)/10^18 := by
  unfold R P A Pricing.adjusted
  rw [P15.prelog, Pricing.rounding.1]
  constructor
  · linarith only [P05.log_cap]
  · linarith only [P05.log_floor]

variable {N : ℕ} {er ea : ℝ}

/-- The two fees are charged once each. The logarithmic cost is already in the remainder. -/
theorem budget_lower (hn : threshold ≤ N) (hf : er+ea+3/10^99 ≤ 1/25000)
    (hr : (R-18*Pricing.adjusted*Real.log (500000/349999)-18*er)*H N ≤ Cut.remainder N)
    (ha : Five.total N ≤ (P+A+18*ea)*H N) :
    (3439258746544 : ℝ)/10^18 * H N <
      Cut.remainder N/18 - Five.total N/18 - 2*H N/10^99 := by
  have hp := P13.hpos (above hn)
  linarith only [hr, ha, hp, mul_le_mul_of_nonneg_right hf hp.le,
    mul_lt_mul_of_pos_right adjusted_margin.1 hp]

/-- Quantitative transfer under the scalar reduction, with the sharper coefficient. -/
theorem count_sharp (hn : threshold ≤ N) (hf : er+ea+3/10^99 ≤ 1/25000)
    (hr : (R-18*Pricing.adjusted*Real.log (500000/349999)-18*er)*H N ≤ Cut.remainder N)
    (ha : Five.total N ≤ (P+A+18*ea)*H N)
    (hd : Cut.remainder N/18 - Five.total N/18 - 2*H N/10^99 < (D b170 N : ℝ)) :
    (3439258746544 : ℝ)/10^18 * H N < (D b170 N : ℝ) :=
  (budget_lower hn hf hr ha).trans hd

/-- The coefficient used in the article. -/
theorem count (hn : threshold ≤ N) (hf : er+ea+3/10^99 ≤ 1/25000)
    (hr : (R-18*Pricing.adjusted*Real.log (500000/349999)-18*er)*H N ≤ Cut.remainder N)
    (ha : Five.total N ≤ (P+A+18*ea)*H N)
    (hd : Cut.remainder N/18 - Five.total N/18 - 2*H N/10^99 < (D b170 N : ℝ)) :
    (3439258 : ℝ)/10^12 * H N < (D b170 N : ℝ) :=
  lt_trans (mul_lt_mul_of_pos_right (by norm_num) (P13.hpos (above hn)))
    (count_sharp hn hf hr ha hd)

end Article169.R60
