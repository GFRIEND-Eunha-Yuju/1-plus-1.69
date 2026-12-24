import R75.Wronskian
import R75.Boundary
import R75.Transfer
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace R75

theorem green {s t X : ℝ} {V W g : ℝ → ℂ}
    (hs : s = 1 ∨ s = -1) (hx : 0 < X) (ht : 16 * max X 1 < t)
    (hc : ContDiff ℝ ∞ g) (hsu : tsupport g ⊆ Icc X (8*X))
    (he : ∀ x ∈ Icc X (8*X), Equation s t x V W) :
    (∫ x in Ioi (0:ℝ), V x * g x / (x:ℂ)) =
      -(∫ x in X..8*X, integrand s t V g (deriv g) (iteratedDeriv 2 g) x) := by
  have hab : X ≤ 8*X := by linarith
  have htp : 0 < t := by linarith [le_max_right X (1:ℝ)]
  have nz (x : ℝ) (h : x ∈ Icc X (8*X)) : pole s t x ≠ 0 := by
    have low := pole_bounds hs htp (hx.trans_le h.1).le (by linarith [h.2, le_max_left X (1:ℝ)])
    exact ((sq_pos_of_pos htp).trans_le low.1).ne'
  have dg : Differentiable ℝ g := hc.differentiable (by simp)
  have dv : Differentiable ℝ (deriv g) := by
    simpa using hc.differentiable_iteratedDeriv 1 (by simp)
  have cv : Continuous (deriv g) := dv.continuous
  have cw := hc.continuous_iteratedDeriv 2 (by simp)
  have i1 : IntervalIntegrable (fun x : ℝ => V x * g x / (x:ℂ)) volume X (8*X) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro x h
    have cV := (he x h).1.continuousAt
    have nzx := Complex.ofReal_ne_zero.mpr (hx.trans_le h.1).ne'
    apply ContinuousAt.continuousWithinAt
    have cg := hc.continuous.continuousAt (x := x)
    fun_prop (disch := assumption)
  have i2 : IntervalIntegrable (integrand s t V g (deriv g) (iteratedDeriv 2 g)) volume X (8*X) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro x h
    have cV := (he x h).1.continuousAt
    have nzx := Complex.ofReal_ne_zero.mpr (hx.trans_le h.1).ne'
    have np := nz x h
    have cp := (pole_deriv s t x).continuousAt
    have cg := hc.continuous
    apply ContinuousAt.continuousWithinAt
    unfold integrand jet h0 h1 h2 slope
    fun_prop (disch := assumption)
  rw [restrict_test hx hc.continuous hsu, eq_neg_iff_add_eq_zero, ← intervalIntegral.integral_add i1 i2]
  have hd (x : ℝ) (h : x ∈ uIcc X (8*X)) : HasDerivAt (wr s t V W g (deriv g))
      (V x * g x / x + integrand s t V g (deriv g) (iteratedDeriv 2 g) x) x := by
    rw [uIcc_of_le hab] at h
    apply wr_deriv (hx.trans_le h.1).ne' (nz x h) (he x h) (dg x).hasDerivAt
    simpa [iteratedDeriv_succ] using (dv x).hasDerivAt
  obtain ⟨a,b⟩ := ends hc.continuous hsu
  obtain ⟨c,d⟩ := ends cv (tsupport_deriv_subset.trans hsu)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.add i2)]
  simp [wr,a,b,c,d]

/-- Integration by parts and the entire Euler mass estimate from a local ODE. -/
theorem ode_tail {s t X Y : ℝ} {V W g : ℝ → ℂ}
    (hs : s = 1 ∨ s = -1) (hx : 0 < X) (hy : 0 < Y) (ht : 16 * max X 1 < t)
    (hc : ContDiff ℝ ∞ g) (hsu : tsupport g ⊆ Icc X (8*X))
    (hg : ∀ ν : ℕ, ν ≤ 2 → ∀ x : ℝ, 0 < x → ‖iteratedDeriv ν g x‖ ≤ 1 / Y^ν)
    (he : ∀ x ∈ Icc X (8*X), Equation s t x V W)
    (hv : ∀ x ∈ Icc X (8*X), Strip t x ‖V x‖) :
    EulerData X Y t ‖∫ x in Ioi (0:ℝ), V x * g x / (x:ℂ)‖ := by
  refine toEulerData hs hx hy ht ?_ hv (green hs hx ht hc hsu he)
  intro x h
  exact ⟨by simpa using hg 0 (by decide) x h,by simpa using hg 1 (by decide) x h,hg 2 le_rfl x h⟩
#print axioms ode_tail
end R75
