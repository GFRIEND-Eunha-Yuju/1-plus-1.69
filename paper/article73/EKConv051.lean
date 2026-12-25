import EKLimit051

/-! Fubini for a complex weighted average of translates on the real line. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open MeasureTheory Set Filter
namespace GoldbachBelowTwo.Hydra051.EKLimit

variable {f g : ℝ → ℂ} {s : Set ℝ}

/-- Pull back the integrable tensor `g ⊗ f` by `(y, v) ↦ (v, y + v)`.
Only the full-line measure is translated, not the restricted one. -/
theorem conv_joint_integrable (hf : Integrable f) (hg : IntegrableOn g s) :
    Integrable (fun p : ℝ × ℝ ↦ g p.2 * f (p.1 + p.2)) (volume.prod (volume.restrict s)) := by
  have hg' : Integrable g (volume.restrict s) := hg
  have hm := measurePreserving_prod_add_swap_right volume (volume.restrict s)
  exact hm.integrable_comp_of_integrable (hg'.mul_prod hf)

/-- The weighted average is itself integrable in the translation variable. -/
theorem conv_integrable (hf : Integrable f) (hg : IntegrableOn g s) :
    Integrable (fun y : ℝ ↦ ∫ v in s, g v * f (y + v)) :=
  (conv_joint_integrable hf hg).integral_prod_left

/-- Exchange the integrals by absolute integrability, then translate on the full line. -/
theorem conv_integral (hf : Integrable f) (hg : IntegrableOn g s) :
    (∫ y : ℝ, ∫ v in s, g v * f (y + v)) = (∫ v in s, g v) * (∫ y : ℝ, f y) := by
  rw [integral_integral_swap (f := fun y v ↦ g v * f (y + v)) (conv_joint_integrable hf hg),
    ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [integral_const_mul, integral_add_right_eq_self]

/-- The symmetric half-open window, including the empty case `b ≤ 0`.
There is no continuity hypothesis and no global integrability requirement on `g`. -/
theorem conv_fubini {b : ℝ} (hf : Integrable f) (hg : IntegrableOn g (Ioc (-b) b)) :
    (∫ y : ℝ, ∫ v in Ioc (-b) b, g v * f (y + v)) =
        (∫ v in Ioc (-b) b, g v) * (∫ y : ℝ, f y) ∧
      Integrable (fun y : ℝ ↦ ∫ v in Ioc (-b) b, g v * f (y + v)) :=
  ⟨conv_integral hf hg, conv_integrable hf hg⟩

end GoldbachBelowTwo.Hydra051.EKLimit
