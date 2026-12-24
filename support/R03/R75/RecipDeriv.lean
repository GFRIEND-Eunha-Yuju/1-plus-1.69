import R75.Denominator
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
namespace R75

theorem pole_deriv (s t x : ℝ) : HasDerivAt (pole s t) (2*s*x) x := by
  have d := (((hasDerivAt_id' x).pow 2).const_mul s).const_add (4*t^2)
  convert d using 1
  · rfl
  · norm_num; ring

theorem recip_deriv {s t x : ℝ} (hx : x ≠ 0) (hp : pole s t x ≠ 0) :
    HasDerivAt (h0 s t) (h1 s t x / x) x ∧ HasDerivAt (h1 s t) (h2 s t x / x) x := by
  have dp := pole_deriv s t x
  have ds : HasDerivAt (slope s t) ((4*s*x*pole s t x - 2*s*x^2*(2*s*x))/pole s t x^2) x := by
    convert ((((hasDerivAt_id' x).pow 2).const_mul (2*s)).div dp hp) using 1
    · rfl
    · norm_num; ring
  constructor
  · convert (hasDerivAt_const x (1:ℝ)).div dp hp using 1
    · rfl
    unfold h1 slope
    field_simp; ring
  · convert ds.neg.div dp hp using 1
    · rfl
    simp only [Pi.neg_apply]
    unfold h2 slope
    field_simp; ring
end R75
