import R75
import R75.Tail
set_option autoImplicit false
open Set MeasureTheory
namespace R75
/-- Leaves only a stationary phase strip certificate and the exact integration by
    parts identity. No Euler L¹ estimates are taken as assumptions. -/
theorem toEulerData {s X Y t : ℝ} {V g v w : ℝ → ℂ} {u : ℂ}
    (hs : s = 1 ∨ s = -1) (hx : 0 < X) (hy : 0 < Y) (ht : 16 * max X 1 < t)
    (hg : ∀ x : ℝ, 0 < x → ‖g x‖ ≤ 1 ∧ ‖v x‖ ≤ 1/Y ∧ ‖w x‖ ≤ 1/Y^2)
    (hv : ∀ x ∈ Icc X (8*X), Strip t x ‖V x‖)
    (hu : u = -(∫ x in X..8*X, integrand s t V g v w x)) : EulerData X Y t ‖u‖ := by
  refine ⟨fun x => ‖V x‖, 3, 7*(X/Y), 7*(X/Y) + 63*(X/Y)^2/2, hv,
    le_rfl, le_rfl, le_rfl, ?_⟩
  intro B hb hk
  rw [hu,norm_neg]
  exact jet_integral hs hx hy ht hb hk hg
#print axioms toEulerData
end R75
