import R75.EulerMass
import Mathlib.Tactic.GCongr
set_option autoImplicit false
noncomputable section
namespace R75
/-- D²(g·h) / x, expressed through derivatives of g and Euler derivatives of h. -/
def jet (x a b c : ℝ) (u v w : ℂ) : ℂ :=
  (a:ℂ) * (v + (x:ℂ)*w) + (2:ℂ)*b*v + (c:ℂ)*(u/x)

theorem jet_norm {x Y a b c H : ℝ} {u v w : ℂ} (hx : 0 < x) (_hy : 0 < Y)
    (ha : |a| ≤ H) (hb : |b| ≤ H) (hc : |c| ≤ H)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1/Y) (hw : ‖w‖ ≤ 1/Y^2) :
    ‖jet x a b c u v w‖ ≤ H * major Y x := by
  have hH := (abs_nonneg a).trans ha
  have h1 : ‖v + (x:ℂ)*w‖ ≤ 1/Y + x*(1/Y^2) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.le]
    gcongr
  have h2 : ‖u/(x:ℂ)‖ ≤ 1/x := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le]
    gcongr
  unfold jet
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ H * (1/Y + x*(1/Y^2)) + 2*H*(1/Y) + H*(1/x) := by gcongr
    _ = _ := by unfold major; ring
end R75
