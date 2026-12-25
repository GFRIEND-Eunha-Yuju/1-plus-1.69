import EKHolJoint051

/-! A uniform real lower bound for the normalized integer-order J kernel at scale 1/2. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
open Filter Topology GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

/-- After cancellation this is polynomial in `x`, including at the origin. -/
private def lowerJTerm (m : ℕ) (y x : ℝ) (k : ℕ) : ℂ :=
  (-1 : ℂ)^k * ((x : ℂ) * ((y/2 : ℝ) : ℂ))^(2*k) * ((y/2 : ℝ) : ℂ)^m /
    ((k.factorial : ℂ) * ((k+m).factorial : ℂ))

private theorem lowerJ_series (m : ℕ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    besselJ (m : ℂ) (x*y) / (x : ℂ)^m = ∑' k, lowerJTerm m y x k := by
  rw [besselJ, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  have he : 2 * (k : ℂ) + (m : ℂ) = ((2*k+m : ℕ) : ℂ) := by push_cast; rfl
  have hg : Complex.Gamma ((k : ℂ) + (m : ℂ) + 1) = ((k+m).factorial : ℂ) := by
    simpa only [Nat.cast_add] using Complex.Gamma_nat_eq_factorial (k+m)
  have hp : ((x*y/2 : ℝ) : ℂ) = (x : ℂ) * ((y/2 : ℝ) : ℂ) := by
    rw [mul_div_assoc, Complex.ofReal_mul]
  rw [he, Complex.cpow_natCast, hg, hp, pow_add, mul_pow _ _ m, div_right_comm, lowerJTerm]
  congr 1
  apply (div_eq_iff (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hx.ne'))).mpr
  ac_rfl

/-- Retain the entire leading factor, rather than bounding it by one. -/
private theorem lowerJ_term_le (m : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2) (k : ℕ) :
    ‖lowerJTerm m y (1/2) k‖ ≤ (1/4 : ℝ)^k * ((y/2)^m / (m.factorial : ℝ)) := by
  have hy0 : 0 ≤ y/2 := by linarith [hy.1]
  have hx : (0 : ℝ) ≤ 1/2 := by norm_num
  have hs : ((1/2 : ℝ) * (y/2))^2 ≤ 1/4 := by
    calc
      _ ≤ (1/2 : ℝ)^2 := pow_le_pow_left₀ (mul_nonneg hx hy0)
        (mul_le_of_le_one_right hx (by linarith [hy.2])) 2
      _ = _ := by norm_num
  have hd : (m.factorial : ℝ) ≤ (k.factorial : ℝ) * ((k+m).factorial : ℝ) := by
    have hk : (1 : ℝ) ≤ k.factorial := by
      exact_mod_cast (show 1 ≤ k.factorial from Nat.factorial_pos k)
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hk)
    exact_mod_cast Nat.factorial_le (Nat.le_add_left m k)
  have nx : ‖((1/2 : ℝ) : ℂ)‖ = 1/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  have ny : ‖((y/2 : ℝ) : ℂ)‖ = y/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
  simp only [lowerJTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    nx, ny, Complex.norm_natCast]
  rw [pow_mul]
  calc
    _ ≤ (1/4 : ℝ)^k * (y/2)^m / (m.factorial : ℝ) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hs k) (pow_nonneg hy0 m))
        (by positivity) hd
    _ = _ := mul_div_assoc _ _ _

private theorem lowerJ_geom (a : ℝ) :
    HasSum (fun k : ℕ ↦ (1/4 : ℝ)^(k+1) * a) (a/3) := by
  have hg := hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1/4 by norm_num) (by norm_num)
  have hs := (hg.mul_right (1/4 : ℝ)).mul_right a
  rw [show (1 - (1/4 : ℝ))⁻¹ * (1/4) * a = a/3 by ring] at hs
  simpa only [pow_succ] using hs

/-- At scale 1/2 the tail has norm at most one third of the zeroth term. -/
private theorem lowerJ_error (m : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2) :
    ‖besselJ (m : ℂ) ((1/2 : ℝ)*y) / ((1/2 : ℝ) : ℂ)^m -
      (((y/2)^m / (m.factorial : ℝ) : ℝ) : ℂ)‖ ≤ ((y/2)^m / (m.factorial : ℝ)) / 3 := by
  let a : ℝ := (y/2)^m / (m.factorial : ℝ)
  let t := lowerJTerm m y (1/2)
  have hd (k : ℕ) : ‖t (k+1)‖ ≤ (1/4 : ℝ)^(k+1) * a := lowerJ_term_le m hy (k+1)
  have ht : Summable (fun k : ℕ ↦ t (k+1)) :=
    Summable.of_norm_bounded (lowerJ_geom a).summable hd
  have h0 : t 0 = (a : ℂ) := by simp [t, lowerJTerm, a]
  rw [lowerJ_series m (show (0 : ℝ) < 1/2 by norm_num) y]
  change ‖(∑' k, t k) - (a : ℂ)‖ ≤ a/3
  rw [tsum_eq_zero_add' (f := t) ht, h0, add_sub_cancel_left]
  exact tsum_of_norm_bounded (lowerJ_geom a) hd

/-- Positive lower bound, uniform on the closed support and valid also for order zero. -/
theorem smallJ_lower (m : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2) :
    (1/2 : ℝ) * (1/2 : ℝ)^m / (m.factorial : ℝ) ≤
      (besselJ (m : ℂ) ((1/2 : ℝ)*y) / ((1/2 : ℝ) : ℂ)^m).re := by
  have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans (lowerJ_error m hy))).1
  rw [Complex.sub_re, Complex.ofReal_re] at hr
  have hmin : (1/2 : ℝ)^m / (m.factorial : ℝ) ≤ (y/2)^m / (m.factorial : ℝ) :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by linarith [hy.1]) m) (by positivity)
  rw [mul_div_assoc]
  linarith only [hr, hmin, show 0 ≤ (1/2 : ℝ)^m / (m.factorial : ℝ) by positivity]

end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
