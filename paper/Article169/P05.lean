import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P05

set_option maxHeartbeats 1000000 in
private theorem log_bounds :
    35667780108567116219 / 10 ^ 20 < Real.log ((500000 : ℝ) / 349999) ∧
    Real.log ((500000 : ℝ) / 349999) < 35667780108567116220 / 10 ^ 20 := by
  have h := Real.sum_range_sub_log_div_le (x := 150001 / 849999) (by norm_num) 14
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor
  · linarith only [hl]
  · linarith only [hu]

theorem log_cap :
    Real.log ((500000 : ℝ) / 349999) < 35667780108567116220 / 10 ^ 20 :=
  log_bounds.2

theorem log_floor :
    35667780108567116219 / 10 ^ 20 < Real.log ((500000 : ℝ) / 349999) :=
  log_bounds.1

end Article169.P05
