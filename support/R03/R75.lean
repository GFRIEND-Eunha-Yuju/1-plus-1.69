import R75.Fourier
import R75.Strip
import R75.Scale
set_option autoImplicit false
open Set
namespace R75
/-- Remaining analytic input: pointwise oscillatory estimates and a twice
integrated Euler identity bounded by three L¹ masses. Not a proof of the ODE. -/
def EulerData (X Y t U : ℝ) := ∃ (K : ℝ → ℝ) (a b c : ℝ),
  (∀ x ∈ Icc X (8*X), Strip t x (K x)) ∧ a ≤ 3 ∧ b ≤ 7*(X/Y) ∧
  c ≤ 7*(X/Y) + 63*(X/Y)^2/2 ∧
  ∀ B : ℝ, 0 ≤ B → (∀ x ∈ Icc X (8*X), K x ≤ B) → U ≤ B * (8/t^2) * (a + 2*b + c)

theorem estimates {X Y t U : ℝ} (hy : 0 < Y) (hxy : Y ≤ X)
    (hg : FourierCut Y U) (he : 16 * max X 1 < t → EulerData X Y t U) :
    U ≤ 128 * ((1 + |Real.log Y|) / (1 + Y)) ∧
    (16 * max X 1 < t → U ≤ 13000 * (X/Y)^2 * (1/t^(5/2:ℝ) + X/t^3)) := by
  refine ⟨global_bound hy hg, ?_⟩
  intro ht
  obtain ⟨K,a,b,c,hK,ha,hb,hc,hu⟩ := he ht
  have ht16 : 16 ≤ t := by linarith [le_max_right X (1:ℝ)]
  have ht0 : 0 < t := by linarith
  have hx := hy.trans_le hxy
  have hq : 1 ≤ X/Y := (one_le_div hy).mpr hxy
  have hk : ∀ x ∈ Icc X (8*X), K x ≤ 28/Real.sqrt t := by
    intro x h
    exact strip_bound ht16 (hx.le.trans h.1) (by linarith [h.2, le_max_left X (1:ℝ)]) (hK x h)
  exact (hu _ (by positivity : 0 ≤ 28/Real.sqrt t) hk).trans
    ((mul_le_mul_of_nonneg_left (mass hq ha hb hc) (by positivity)).trans (scale hx hy ht0))
#print axioms estimates
end R75
