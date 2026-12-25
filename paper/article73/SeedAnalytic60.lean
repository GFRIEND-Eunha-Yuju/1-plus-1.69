import TraceRoot60
/-! Standalone discharges: the height continuation and the half-plane formula use
no GRH. Only passage to the normalized aggregate bound uses Dirichlet GRH. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
open scoped UpperHalfPlane Classical
open DirichletCharacter
namespace GoldbachBelowTwo.Hydra051.Cut59

theorem orbit60 : OrbitRead59.OrbitData := by
  apply Projective59.orbit_of_chart
  intro q inst i
  exact Moments60.chart_of_entire i (SeedMeasure60.extension i ThetaBase60.epstein)
    (Group60.projection i)

theorem half60 : RawBridge59.HalfData :=
  EulerCut59.half_of_unfold (OrbitRead59.unfold_of_orbit orbit60)

theorem raw60 (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
    0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2) : Axis53.RawInput :=
  RawBridge59.raw_of_half grh half60

#print axioms orbit60
#print axioms half60
#print axioms raw60
end GoldbachBelowTwo.Hydra051.Cut59
