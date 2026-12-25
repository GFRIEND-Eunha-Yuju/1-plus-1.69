import EKTail051

/-! A common square-integrable envelope for the transferred tests, with respect to dx. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open MeasureTheory Set
namespace GoldbachBelowTwo.Hydra051.EKLimit

/-- Absorb the three monomials with one exponential: `1 + 2 * 4! + 8! = 40369`. -/
private theorem poly_sq_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (1 + x ^ 4) ^ 2 ≤ 40369 * Real.exp x := by
  have h0 := Real.exp_le_exp.mpr hx
  rw [Real.exp_zero] at h0
  have h4 := Real.pow_div_factorial_le_exp x hx 4
  have h8 := Real.pow_div_factorial_le_exp x hx 8
  norm_num [Nat.factorial] at h4 h8
  nlinarith only [h0, h4, h8]

/-- The other exponential is an integrable majorant independent of `b`. -/
private theorem envelope_sq_le_exp (b A : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (A * Real.exp (-x * Real.cosh b) * (1 + x ^ 4)) ^ 2 ≤
      40369 * A ^ 2 * Real.exp (-x) := by
  have hd : Real.exp (-x * Real.cosh b) ≤ Real.exp (-x) := by
    rw [Real.exp_le_exp]
    simpa only [mul_one] using mul_le_mul_of_nonpos_left (Real.one_le_cosh b) (neg_nonpos.mpr hx)
  rw [mul_pow, mul_pow]
  calc
    _ ≤ A ^ 2 * Real.exp (-x) ^ 2 * (40369 * Real.exp x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hd 2)
        (sq_nonneg _)) (poly_sq_le_exp hx) (sq_nonneg _) (by positivity)
    _ = 40369 * A ^ 2 * Real.exp (-x) * (Real.exp (-x) * Real.exp x) := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- A single square-mass bound for every `k`, without assumptions at `x = 0`. -/
theorem tailTests_of_envelope (b A : ℝ) (h : ℕ → ℝ → ℂ)
    (hc : ∀ k, ContinuousOn (h k) (Set.Ioi 0))
    (he : ∀ k x, 0 < x → ‖h k x‖ ≤ A * Real.exp (-x * Real.cosh b) * (1 + x ^ 4)) :
    ∃ B, tailTestsL2 h B := by
  have hi : IntegrableOn (fun x : ℝ ↦ 40369 * A ^ 2 * Real.exp (-x)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).integrable.const_mul (40369 * A ^ 2)
  refine ⟨40369 * A ^ 2, ?_⟩
  intro k
  have hm (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      ‖h k x‖ ^ 2 ≤ 40369 * A ^ 2 * Real.exp (-x) :=
    (pow_le_pow_left₀ (norm_nonneg _) (he k x hx) 2).trans
      (envelope_sq_le_exp b A (mem_Ioi.mp hx).le)
  have hc2 : ContinuousOn (fun x ↦ ‖h k x‖ ^ 2) (Ioi (0 : ℝ)) := by
    simp only [pow_two]
    exact (hc k).norm.mul (hc k).norm
  have hk : IntegrableOn (fun x ↦ ‖h k x‖ ^ 2) (Ioi (0 : ℝ)) := by
    refine Integrable.mono' hi (hc2.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hm x hx
  refine ⟨hk, ?_⟩
  calc
    _ ≤ ∫ x in Ioi (0 : ℝ), 40369 * A ^ 2 * Real.exp (-x) :=
      setIntegral_mono_on hk hi measurableSet_Ioi hm
    _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

end GoldbachBelowTwo.Hydra051.EKLimit
