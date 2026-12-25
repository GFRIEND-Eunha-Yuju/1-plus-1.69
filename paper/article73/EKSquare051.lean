import EKPlancherel051
import EKQuadrants051
import EKLinear051
import EKSech051
import EKTail051
/-! Exact dx square integral for the actual real-axis kernel. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section
namespace GoldbachBelowTwo.Hydra051.EKLimit
open MeasureTheory Set Filter Topology GoldbachBelowTwo.V7Port.Spectral

private def plane (t : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (2 * Complex.I * t * (p.1 + p.2)) / ((Real.cosh p.1 + Real.cosh p.2 : ℝ) : ℂ)
private def lineK (z : ℂ) (y : ℝ) : ℂ := Complex.exp (z * y) / (Real.cosh y : ℂ)

private theorem plane_change (t : ℝ) (q : ℝ × ℝ) :
    plane t (q.1+q.2,q.1-q.2) = (2:ℂ)⁻¹ * (lineK (4*Complex.I*t) q.1 * lineK 0 q.2) := by
  have e : Real.cosh (q.1+q.2) + Real.cosh (q.1-q.2) = 2 * Real.cosh q.1 * Real.cosh q.2 := by
    rw [Real.cosh_add, Real.cosh_sub]; ring
  simp only [plane, lineK, e, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add,
    Complex.ofReal_sub, zero_mul, Complex.exp_zero]
  rw [show 2 * Complex.I * (t : ℂ) * ((q.1 + q.2 : ℂ) + (q.1 - q.2 : ℂ)) =
    4 * Complex.I * t * q.1 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

private theorem plane_eval (t : ℝ) : Integrable (plane t) ∧
    (∫ p, plane t p) = ((Real.pi^2 / Real.cosh (2*(Real.pi*t)) : ℝ) : ℂ) := by
  have ht : |(4*Complex.I*(t:ℂ)).re| < 1 := by norm_num [Complex.mul_re, Complex.mul_im]
  have hz : |(0:ℂ).re| < 1 := by norm_num
  have h1 : Integrable (lineK (4*Complex.I*t)) := integrable_exp_div_cosh ht
  have h2 : Integrable (lineK 0) := integrable_exp_div_cosh hz
  constructor
  · rw [← integrable_sum_diff_iff]; simp_rw [plane_change]; exact (h1.mul_prod h2).const_mul _
  rw [integral_sum_diff_real]; simp_rw [plane_change]
  rw [integral_const_mul, Complex.real_smul, Complex.ofReal_ofNat,
      mul_inv_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
  change (∫ p : ℝ × ℝ, lineK (4*Complex.I*t) p.1 * lineK 0 p.2 ∂volume.prod volume) = _
  rw [integral_prod_mul]
  unfold lineK
  rw [integral_exp_div_cosh ht,integral_exp_div_cosh hz,
    show (Real.pi:ℂ) * (4 * Complex.I * t) / 2 = ((2*(Real.pi*t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.cos_mul_I, mul_zero,zero_div,Complex.cos_zero,div_one,
    Complex.ofReal_div, Complex.ofReal_pow,Complex.ofReal_cosh]
  ring

theorem square_identity (t : ℝ) :
    4 * (∫ x in Ioi (0 : ℝ), ‖besselK (2 * Complex.I * t) x‖ ^ 2) =
      Real.pi^2 / Real.cosh (2*(Real.pi*t)) := by
  obtain ⟨hi,he⟩ := plane_eval t
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,integral_besselK_norm_sq,← he]
  exact (integral_exp_quadrants t hi).symm

theorem kernel_l2 : tailKernelL2 := by
  intro t
  simp only [tailKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
  have hi := besselK_norm_sq_integrable t
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  have he := square_identity t
  have hpos := Real.cosh_pos (2*(Real.pi*t))
  have hmono : Real.cosh (Real.pi*t)^2 ≤ Real.cosh (2*(Real.pi*t)) := by
    rw [Real.cosh_two_mul]; exact le_add_of_nonneg_right (sq_nonneg _)
  calc
    _ ≤ Real.cosh (2*(Real.pi*t)) * (∫ x in Ioi (0 : ℝ), ‖besselK (2 * Complex.I * t) x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hmono (integral_nonneg fun _ => sq_nonneg _)
    _ = _ := by linarith [(eq_div_iff hpos.ne').mp he]
end GoldbachBelowTwo.Hydra051.EKLimit
