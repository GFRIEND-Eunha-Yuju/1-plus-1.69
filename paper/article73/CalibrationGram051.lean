import CalibrationBlocks051

/-! Compare Gram sums of two finite families in a common space. The index types and
    cardinalities can be different. In particular this works for pooled ±t rows. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace GoldbachBelowTwo.Hydra051.Calibration
open Module
open scoped ComplexConjugate
variable {W ι κ X Y : Type*} [AddCommGroup W] [Module ℂ W]
variable [Fintype X] [Fintype Y]

/-- Gram form on the dual of a space of actual functions, first variable conjugated. -/
noncomputable def gram (u : X → W) : Dual ℂ W →ₛₗ[starRingEnd ℂ] Dual ℂ W →ₗ[ℂ] ℂ where
  toFun l := {
    toFun := fun m ↦ ∑ a, conj (l (u a)) * m (u a)
    map_add' := by intro m n; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by intro c m; simp [Finset.mul_sum, mul_left_comm] }
  map_add' := by
    intro l m
    apply LinearMap.ext
    intro n
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c l
    apply LinearMap.ext
    intro n
    simp [Finset.mul_sum, mul_assoc]

/-- The measured sums agree for any new pair of observations. No identification of
    corresponding rows and no measurable choice of a change of basis is assumed. -/
theorem gram_transfer [FiniteDimensional ℂ W] (u : X → W) (v : Y → W)
    (P : ι → Dual ℂ W) (M : κ → Dual ℂ W)
    (hp : ∀ w : W, (∀ i, P i w = 0) → w = 0)
    (hm : ∀ w : W, (∀ j, M j w = 0) → w = 0)
    (h : ∀ i j, ∑ a, conj (P i (u a)) * M j (u a) =
        ∑ b, conj (P i (v b)) * M j (v b))
    (l m : Dual ℂ W) :
    ∑ a, conj (l (u a)) * m (u a) = ∑ b, conj (l (v b)) * m (v b) := by
  change gram u l m = gram v l m
  rw [extend_pair P M hp hm (gram u) (gram v) h]

#print axioms gram_transfer
end GoldbachBelowTwo.Hydra051.Calibration
