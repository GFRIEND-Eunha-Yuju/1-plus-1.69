import EKHolJoint051

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open MeasureTheory

namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

/-- A nonnegative profile positive at the midpoint has nonzero holomorphic moments. -/
theorem moment_ne (m : ℕ) {η : ℝ → ℝ} (hc : Continuous η) (hp : ∀ y, 0 ≤ η y)
    (he : 0 < η (3/2)) :
    (∫ y in Set.Icc (1:ℝ) 2, (((y/2:ℝ):ℂ)^m / (m.factorial:ℂ)) * ((η y:ℂ) / (y:ℂ))) ≠ 0 := by
  let f : ℝ → ℝ := fun y ↦ (y / 2) ^ m / (m.factorial : ℝ) * (η y / y)
  have hm : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hf : ContinuousOn f (Set.Icc (1:ℝ) 2) := by
    have hw : Continuous (fun y : ℝ ↦ (y / 2) ^ m / (m.factorial : ℝ)) := by fun_prop
    exact hw.continuousOn.mul (hc.continuousOn.div continuousOn_id fun _ hy ↦
      (lt_of_lt_of_le zero_lt_one hy.1).ne')
  have hpos : 0 < ∫ y in Set.Icc (1:ℝ) 2, f y := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
    refine intervalIntegral.integral_pos (by norm_num) hf ?_ ?_
    · intro y hy
      have hy0 : 0 < y := lt_trans zero_lt_one hy.1
      exact mul_nonneg (div_nonneg (pow_nonneg (by positivity) m) hm.le)
        (div_nonneg (hp y) hy0.le)
    · refine ⟨3/2, by norm_num [Set.mem_Icc], ?_⟩
      exact mul_pos (div_pos (pow_pos (by norm_num) m) hm) (div_pos he (by norm_num))
  have hcast : (∫ y in Set.Icc (1:ℝ) 2, (f y : ℂ)) ≠ 0 := by
    rw [integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  simpa only [f, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast] using hcast

#print axioms moment_ne
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
