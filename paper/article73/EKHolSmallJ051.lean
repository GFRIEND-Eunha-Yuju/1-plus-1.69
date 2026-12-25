import EKHolJoint051

/-! Small-argument limit and a simultaneous factorial majorant for the actual J series. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
open Filter Topology GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

/-- After cancellation this is polynomial in `x`, including at the origin. -/
private def smallJTerm (m : ℕ) (y x : ℝ) (k : ℕ) : ℂ :=
  (-1 : ℂ)^k * ((x : ℂ) * ((y/2 : ℝ) : ℂ))^(2*k) * ((y/2 : ℝ) : ℂ)^m /
    ((k.factorial : ℂ) * ((k+m).factorial : ℂ))

private theorem smallJ_series (m : ℕ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    besselJ (m : ℂ) (x*y) / (x : ℂ)^m = ∑' k, smallJTerm m y x k := by
  rw [besselJ, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  have he : 2 * (k : ℂ) + (m : ℂ) = ((2*k+m : ℕ) : ℂ) := by push_cast; rfl
  have hg : Complex.Gamma ((k : ℂ) + (m : ℂ) + 1) = ((k+m).factorial : ℂ) := by
    simpa only [Nat.cast_add] using Complex.Gamma_nat_eq_factorial (k+m)
  have hp : ((x*y/2 : ℝ) : ℂ) = (x : ℂ) * ((y/2 : ℝ) : ℂ) := by
    rw [mul_div_assoc, Complex.ofReal_mul]
  rw [he, Complex.cpow_natCast, hg, hp, pow_add, mul_pow _ _ m, div_right_comm, smallJTerm]
  congr 1
  apply (div_eq_iff (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hx.ne'))).mpr
  ac_rfl

private theorem smallJ_major (m : ℕ) :
    HasSum (fun k : ℕ ↦ 1 / ((k.factorial : ℝ) * (m.factorial : ℝ)))
      (Real.exp 1 / (m.factorial : ℝ)) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [one_pow, div_div] using
    (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).div_const (m.factorial : ℝ)

private theorem smallJ_term_bound (m : ℕ) {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hy : y ∈ Set.Icc (1 : ℝ) 2) (k : ℕ) :
    ‖smallJTerm m y x k‖ ≤ 1 / ((k.factorial : ℝ) * (m.factorial : ℝ)) := by
  have hy0 : 0 ≤ y/2 := by linarith [hy.1]
  have hy1 : y/2 ≤ 1 := by linarith [hy.2]
  have hxy : x * (y/2) ≤ 1 := (mul_le_of_le_one_right hx.le hy1).trans hx'
  have nx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have ny : ‖((y/2 : ℝ) : ℂ)‖ = y/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
  simp only [smallJTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    nx, ny, Complex.norm_natCast]
  calc
    _ ≤ 1 / ((k.factorial : ℝ) * ((k+m).factorial : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy0 hy1)).trans
        (pow_le_one₀ (by positivity) hxy)
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_add_left m k)

/-- The degree-zero term of the normalized series is its right limit. -/
theorem smallJ_lim (m : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2) :
    Tendsto (fun x : ℝ ↦ besselJ (m : ℂ) (x*y) / (x : ℂ)^m) (𝓝[>] 0)
      (𝓝 (((y/2 : ℝ) : ℂ)^m / (m.factorial : ℂ))) := by
  have lim (k : ℕ) : Tendsto (fun x ↦ smallJTerm m y x k) (𝓝[>] 0)
      (𝓝 (smallJTerm m y 0 k)) := by
    have hc : Continuous (fun x ↦ smallJTerm m y x k) := by unfold smallJTerm; fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have dom : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ k : ℕ,
      ‖smallJTerm m y x k‖ ≤ 1 / ((k.factorial : ℝ) * (m.factorial : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx hx'
    exact smallJ_term_bound m hx (le_of_lt hx') hy
  have lt := tendsto_tsum_of_dominated_convergence (smallJ_major m).summable lim dom
  have hs : (∑' k, smallJTerm m y 0 k) = ((y/2 : ℝ) : ℂ)^m / (m.factorial : ℂ) := by
    rw [tsum_eq_single 0]
    · simp [smallJTerm]
    · intro k hk
      have hp : 2*k ≠ 0 := Nat.mul_ne_zero (by decide) hk
      simp [smallJTerm, zero_pow hp]
  rw [hs] at lt
  refine lt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using (smallJ_series m hx y).symm

/-- One majorant for every support point and all nonnegative integral orders. -/
theorem smallJ_bound (m : ℕ) {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hy : y ∈ Set.Icc (1 : ℝ) 2) :
    ‖besselJ (m : ℂ) (x*y) / (x : ℂ)^m‖ ≤ Real.exp 1 / (m.factorial : ℝ) := by
  rw [smallJ_series m hx y]
  exact tsum_of_norm_bounded (smallJ_major m) (smallJ_term_bound m hx hx' hy)

end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
