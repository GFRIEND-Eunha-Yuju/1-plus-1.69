import R75.Product
import R75.Denominator
import R75.Strip
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace R75

def integrand (s t : ℝ) (V g v w : ℝ → ℂ) (x : ℝ) :=
  V x * jet x (h0 s t x) (h1 s t x) (h2 s t x) (g x) (v x) (w x)

theorem jet_integral {s X Y t B : ℝ} {V g v w : ℝ → ℂ}
    (hs : s = 1 ∨ s = -1) (hx : 0 < X) (hy : 0 < Y) (ht : 16 * max X 1 < t)
    (hb : 0 ≤ B) (hk : ∀ x ∈ Icc X (8*X), ‖V x‖ ≤ B)
    (hg : ∀ x : ℝ, 0 < x → ‖g x‖ ≤ 1 ∧ ‖v x‖ ≤ 1/Y ∧ ‖w x‖ ≤ 1/Y^2) :
    ‖∫ x in X..8*X, integrand s t V g v w x‖ ≤
      B * (8/t^2) * (3 + 2*(7*(X/Y)) + (7*(X/Y) + 63*(X/Y)^2/2)) := by
  apply major_norm hx hy (by positivity)
  intro x h
  have hxp := hx.trans_le h.1
  have htp : 0 < t := by linarith [le_max_right X (1:ℝ)]
  obtain ⟨a,b,c⟩ := reciprocal hs htp hxp.le (by linarith [h.2,le_max_left X (1:ℝ)])
  obtain ⟨u,v',w'⟩ := hg x hxp
  rw [integrand,norm_mul,mul_assoc B]
  exact mul_le_mul (hk x h) (jet_norm hxp hy a b c u v' w') (norm_nonneg _) hb
end R75
