import R75.RecipDeriv
import R75.Tail
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace R75

def wr (s t : ℝ) (V W g v : ℝ → ℂ) (x : ℝ) :=
  V x * ((x:ℂ) * v x * h0 s t x + g x * h1 s t x) - W x * (g x * h0 s t x)

/-- W is the first Euler derivative of V. The second line is the Bessel equation. -/
def Equation (s t x : ℝ) (V W : ℝ → ℂ) : Prop :=
  HasDerivAt V (W x / x) x ∧ HasDerivAt W (-(pole s t x:ℂ) * V x / x) x

theorem wr_deriv {s t x : ℝ} {V W g v w : ℝ → ℂ}
    (hx : x ≠ 0) (hp : pole s t x ≠ 0) (he : Equation s t x V W)
    (dg : HasDerivAt g (v x) x) (dv : HasDerivAt v (w x) x) :
    HasDerivAt (wr s t V W g v) (V x * g x / x + integrand s t V g v w x) x := by
  obtain ⟨da,db⟩ := recip_deriv hx hp
  have dx := (hasDerivAt_id' x).ofReal_comp
  have hh := (he.1.mul (((dx.mul dv).mul da.ofReal_comp).add (dg.mul db.ofReal_comp))).sub
    (he.2.mul (dg.mul da.ofReal_comp))
  have hx' := Complex.ofReal_ne_zero.mpr hx
  have hp' := Complex.ofReal_ne_zero.mpr hp
  convert hh using 1
  · rfl
  · simp only [Pi.mul_apply, Pi.add_apply, Complex.ofReal_div, Complex.ofReal_one,
      integrand, jet, h0]
    field_simp
    ring
end R75
