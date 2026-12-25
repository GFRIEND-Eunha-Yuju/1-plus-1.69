import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Algebra of a *single* spectral block. No independence or orthogonality of the
    two sets of rows is needed. Analytic separation is a separate input. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace GoldbachBelowTwo.Hydra051.Calibration
open Module Submodule
variable {W ι κ : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- A family of coefficients that detects every nonzero actual function spans the dual. -/
theorem dual_span (P : ι → Dual ℂ W) (h : ∀ w : W, (∀ i, P i w = 0) → w = 0) :
    span ℂ (Set.range P) = ⊤ := by
  let D := span ℂ (Set.range P)
  have hD : D.dualCoannihilator = ⊥ := by
    refine D.dualCoannihilator.eq_bot_iff.mpr fun w hw ↦ h w fun i ↦ ?_
    exact ((Submodule.mem_dualCoannihilator w).mp hw) (P i) (subset_span (Set.mem_range_self i))
  change D = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D), hD,
      Submodule.dualAnnihilator_bot]

/-- Opposite-sign data on separating families determine the full pairing,
    with complex conjugation in the first variable. -/
theorem extend_pair (P : ι → Dual ℂ W) (M : κ → Dual ℂ W)
    (hp : ∀ w : W, (∀ i, P i w = 0) → w = 0)
    (hm : ∀ w : W, (∀ j, M j w = 0) → w = 0)
    (A B : Dual ℂ W →ₛₗ[starRingEnd ℂ] Dual ℂ W →ₗ[ℂ] ℂ)
    (mixed : ∀ i j, A (P i) (M j) = B (P i) (M j)) : A = B := by
  apply LinearMap.ext_on (dual_span P hp)
  rintro _ ⟨i, rfl⟩
  apply LinearMap.ext_on (dual_span M hm)
  rintro _ ⟨j, rfl⟩
  exact mixed i j

#print axioms dual_span
#print axioms extend_pair
end GoldbachBelowTwo.Hydra051.Calibration
