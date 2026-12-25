import SeedPacket60
import ThetaMellin60
import HeatMellin60
import ThetaSmall60
import ThetaLarge60
import JointHeat60
/-! The residue theta is defined by its nonzero modes plus the zero mode.
No exponent or bound on a vertical strip is postulated. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical UpperHalfPlane
open Real Filter Asymptotics Review208 GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.ThetaBase60
open SeedMeasure60 PairGcd60
variable {q : ℕ} [NeZero q]

abbrev Rows (r : Res q) := ↥((fun u : Nonzero ↦ reduce q u.val) ⁻¹' {r})

def form (z : ℍ) (v : ℤ × ℤ) : ℝ := ‖(v.1:ℂ) * (z:ℂ) + v.2‖ ^ 2 / z.im

def lam (r : Res q) (z : ℍ) (v : Rows r) := form z v.val.val

def modes (r : Res q) (z : ℍ) (t : ℝ) : ℝ := ∑' v : Rows r, Real.exp (-π * t * lam r z v)

def const0 (r : Res q) : ℝ := if r = 0 then 1 else 0

def theta (r : Res q) (z : ℍ) (t : ℝ) : ℝ := modes r z t + const0 r

def dual (r : Res q) (z : ℍ) (t : ℝ) : ℝ := theta r z (1/t) / t

def res (q : ℕ) : ℝ := 1 / (q:ℝ)^2

def line (k : ℕ) (x : ℝ) : ℍ := (1:SL2R) • horizontal k x

end GoldbachBelowTwo.Hydra051.ThetaBase60
