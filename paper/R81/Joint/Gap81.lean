import Lower81
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Finset Real LeanLab.PNTPort.DirichletZF
open scoped Classical
namespace Article169.Gap81

variable {b : ℕ} {χ : DirichletCharacter ℂ b}

open Metric DirichletCharacter

lemma derivative [NeZero b] (hc : χ ≠ 1) {z : ℂ}
    (hz : z ∈ closedBall (1:ℂ) (1/2)) :
    ‖deriv (LFunction χ) z‖ ≤ 28 * (b:ℝ) := by
  rw [mem_closedBall,dist_eq_norm] at hz
  have hd := differentiable_LFunction hc
  have t : ∀ u ∈ sphere z (1/4), ‖LFunction χ u‖ ≤ 7*(b:ℝ) := by
    intro u hu
    rw [mem_sphere, dist_eq_norm] at hu
    have a : ‖u - 1‖ ≤ 3/4 := by
      have l := dist_triangle u z 1
      simp only [dist_eq_norm] at l
      linarith
    have p : (1:ℝ)/4 ≤ u.re := by
      have l := Complex.re_le_norm (1-u)
      rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at l
      linarith
    have d : ‖u‖ ≤ 7/4 := by
      have l := norm_le_norm_sub_add u 1
      rw [norm_one] at l
      linarith
    have pr : 0 < u.re := by linarith
    apply (LeanLab.PNTPort.DirichletZF.norm_LFunction_le hc pr).trans
    rw [div_le_iff₀ pr]
    nlinarith [mul_le_mul_of_nonneg_left (show ‖u‖ ≤ 7*u.re by linarith) (Nat.cast_nonneg b)]
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
    hd.diffContOnCl t).trans (by linarith)

lemma near [NeZero b] (hc : χ ≠ 1) {β : ℝ} (hl : 1/2 ≤ β) (hu : β ≤ 1)
    (hz : LFunction χ β = 0) :
    (LFunction χ 1).re ≤ 28 * b * (1 - β) := by
  have d : ‖(1:ℂ)-(β:ℂ)‖ = 1-β := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hu)]
  have m : (β:ℂ) ∈ closedBall (1:ℂ) (1/2) := by
    rw [mem_closedBall,dist_eq_norm,norm_sub_rev,d];linarith
  have a := (convex_closedBall (1:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le
    (𝕜:=ℂ) (f:=LFunction χ) (fun x _ => differentiable_LFunction hc x)
    (fun _ h => derivative hc h) m (mem_closedBall_self (by norm_num))
  rw [hz,sub_zero,d] at a
  exact (Complex.re_le_norm _).trans a

theorem gap [NeZero b] (hc : χ ≠ 1) (hq : χ^2 = 1)
    {β : ℝ} (hl : 1/2 ≤ β) (hu : β ≤ 1) (hz : LFunction χ β = 0) :
    1 / (5880 * (b:ℝ)^2 * (1 + log b)) ≤ 1 - β := by
  have h0 : 0 < (b:ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have a := (lower hc hq).trans (near hc hl hu hz)
  rw [show 5880 * (b:ℝ)^2 * (1 + log b) = 210*b*(1+log b)*(28*b) by ring,
    ← div_div, div_le_iff₀ (by positivity)]
  linarith

theorem small [NeZero b] (hc : χ ≠ 1) (hq : χ^2 = 1)
    {β : ℝ} (hl : 1/2 ≤ β) (hu : β ≤ 1) (hz : LFunction χ β = 0)
    (hb : b < 10^20) : 1 / 10^100 ≤ 1 - β := by
  refine le_trans ?_ (gap hc hq hl hu hz)
  have hm : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b from NeZero.one_le)
  have hp : 0 < (b:ℝ) := by linarith
  have l := log_nonneg hm
  apply one_div_le_one_div_of_le (by positivity)
  have a : (b:ℝ) ≤ 10^20 := by exact_mod_cast hb.le
  calc
    _ ≤ 5880 * (10^20:ℝ)^2 * 10^20 := by
      have t : 1+log b ≤ 10^20 := by linarith [log_le_sub_one_of_pos hp]
      gcongr
    _ ≤ _ := by norm_num

