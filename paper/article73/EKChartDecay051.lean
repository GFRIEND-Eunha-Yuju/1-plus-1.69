import RayInvert051
import Decay208
/-! Absolute horizontal derivative of an actual principal-series Fourier row.
    Neither the second chart nor a uniform spectral bound is needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Filter GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.FoldPairs.RaySum

theorem chartKernel_norm (σ : ℝ) (k : ℝ → ℂ) (v : ℍ) (n : ℕ) :
    ‖chartKernel σ k v n‖ = Real.sqrt v.im * ‖k (2 * Real.pi * n * v.im)‖ := by
  simp [chartKernel, norm_mul, Complex.norm_exp, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem chart_degree {c : ℕ → ℂ} {C M : ℝ}
    (h : ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2)) :
    ∃ d : ℕ, ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ |C| * (n : ℝ) ^ d := by
  obtain ⟨d,hd⟩ := exists_nat_gt (M + 1/2)
  refine ⟨d,fun n hn => (h n hn).trans ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hp := Real.rpow_le_rpow_of_exponent_le hn1 hd.le
  rw [Real.rpow_natCast] at hp
  exact mul_le_mul (le_abs_self C) hp (by positivity) (abs_nonneg _)

theorem chart_weighted_imag {c : ℕ → ℂ} {C M : ℝ}
    (h : ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2))
    (σ t : ℝ) (v : ℍ) :
    Summable (fun i : ℕ => ((i+1:ℕ):ℝ) *
      ‖c (i+1) * chartKernel σ (besselK (Complex.I * t)) v (i+1)‖) := by
  obtain ⟨d,hd⟩ := chart_degree h
  let a := 2 * Real.pi * v.im
  let r := Real.exp (-(a/2))
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hs := (summable_pow_mul_geometric_of_norm_lt_one (d+1) hr).mul_left
    (|C| * Real.sqrt v.im * (2/a))
  apply (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ) *
    ‖c n * chartKernel σ (besselK (Complex.I * t)) v n‖) 1).mpr
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_of_nonneg (by positivity), norm_mul, chartKernel_norm,
    show 2 * Real.pi * (n:ℝ) * v.im = a * n by unfold a; ring]
  have hk := Review208.bessel_decay t ha hn
  calc
    _ ≤ (n:ℝ) * (|C| * (n:ℝ)^d * (Real.sqrt v.im * (r^n * (2/a)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hd n hn.ne')
        (mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _)) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by rw [pow_succ]; ring

#print axioms chart_weighted_imag
end GoldbachBelowTwo.Hydra051.FoldPairs.RaySum
