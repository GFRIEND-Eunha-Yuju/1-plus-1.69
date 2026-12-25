import CalibrationParity051
/-! A nonempty reference block cannot disappear under a rectangular calibration.
    This is a finite-dimensional implication, not a gap theorem for automorphic forms. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace GoldbachBelowTwo.Hydra051.Calibration
open Module
open scoped ComplexConjugate
variable {W ι X Y : Type*} [AddCommGroup W] [Module ℂ W] [Fintype X] [Fintype Y]

theorem detected_row (u : X → W) (v : Y → W) (eq : gram u = gram v)
    (a : X) (d : Dual ℂ W) (ha : d (u a) = 1) (hz : ∀ b, b ≠ a → d (u b) = 0) :
    ∃ b, d (v b) ≠ 0 := by
  classical
  by_contra bad
  have h : ∀ b, d (v b) = 0 := fun b => Classical.byContradiction (fun hb => bad ⟨b, hb⟩)
  have e := common_coefficients u v eq a d ha hz d
  simp [h, ha] at e

/-- The comparison need only see the printed sign pairs. In particular no
    independent completeness or equal cardinality of the second list is needed. -/
theorem block_bound [FiniteDimensional ℂ W] (u : X → W) (v : Y → W)
    (P M : ι → Dual ℂ W) (eu : rowParity u P M) (ev : rowParity v P M)
    (sep : ∀ w : W, (∀ i, P i w = 0) → (∀ i, M i w = 0) → w = 0)
    (pp : ∀ i j, gram u (P i) (P j) = gram v (P i) (P j))
    (pm : ∀ i j, gram u (P i) (M j) = gram v (P i) (M j))
    (a : X) (d : Dual ℂ W) (ha : d (u a) = 1) (hz : ∀ b, b ≠ a → d (u b) = 0)
    (t : ℝ) (bound : ∀ b, v b ≠ 0 → t ≤ 7/64) : t ≤ 7/64 := by
  obtain ⟨b,hb⟩ := detected_row u v (parity_transfer u v P M eu ev sep pp pm) a d ha hz
  exact bound b (fun hv => hb (by rw [hv, map_zero]))

#print axioms detected_row
#print axioms block_bound
end GoldbachBelowTwo.Hydra051.Calibration
