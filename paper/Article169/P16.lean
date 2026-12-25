import Article169.Basic
import Article169.P08
import Article169.P09

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P16

def price (d L : ℝ) : ℝ :=
  (d*(1-bAll)/bAll + 1.000001*2.51012*Real.exp (-L/100)/L)/(0.372*0.65*0.245^2) +
    L^2 / 0.65 * (Real.exp (-0.755 * L) + Real.exp (-(1-0.245*(1+1/bAll))*L))

private theorem price_le (d : ℝ) {a L u : ℝ} (ha : 980 ≤ a) (h : a ≤ L)
    (hu : Real.exp (-a / 100) ≤ u) :
    price d L ≤
      (d*(1-bAll)/bAll + 1.000001*2.51012*u/a)/(0.372*0.65*0.245^2) + 1/10^16 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have he : Real.exp (-L / 100) ≤ u :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) (by norm_num))).trans hu
  unfold price
  refine add_le_add ?_ (P09.tail (ha.trans h))
  refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (by norm_num)
  exact (div_le_div_of_nonneg_left (by positivity) ha0 h).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) ha0.le)

theorem middle {L : ℝ} (h : 980 ≤ L) :
    price 0.2501 L < 0.010849562275 - 0.003944384343 := by
  refine lt_of_le_of_lt (price_le 0.2501 le_rfl h P08.exp_short) ?_
  norm_num [bAll]

theorem large {L : ℝ} (h : 4600 ≤ L) :
    price 0.501 L < 0.0420627 - 0.02824985926 := by
  refine lt_of_le_of_lt (price_le 0.501 (by norm_num) h P08.exp_long) ?_
  norm_num [bAll]

end Article169.P16
