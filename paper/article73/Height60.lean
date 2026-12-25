import Regular60
/-! Pointwise height independence. Use the actual entire numerator, not an
unspecified meromorphic choice or an a.e. assertion at height one. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.Height60
open Projective59 Axis53 Moments60 Regular60 OrbitRead59
variable {q m k l : ℕ} [NeZero q] (i : IndexB q)

theorem moment (m k : ℕ) : Differentiable ℂ (A (Regular60.N i) m k) := by
  let F : ℝ → ℂ → ℂ := fun x s => Regular60.N i ((1:SL2R) • horizontal k x) s * eAdd (-((m:ℤ):ℝ)*x)
  have hc : Continuous F.uncurry := by
    apply ((numerator i).choose_spec.2.1 k).mul
    unfold eAdd
    fun_prop
  exact integral_entire hc (fun x => ((numerator i).choose_spec.1 _).mul_const (eAdd (-((m:ℤ):ℝ)*x)))

theorem ordinary (hm : 0 < m) (hk : 0 < k) {s : ℂ} (hs : 1 < s.re) :
    A (Regular60.E i) m k s = coefficient i m s * W m k s := by
  refine Eq.trans ?_ (Group60.projection i m hm k hk ⟨s,hs⟩)
  unfold A Regular60.E quotient Regular60.N
  simp_rw [fun z => (numerator i).choose_spec.2.2 z ⟨s,hs⟩]

theorem cross_all (hm : 0 < m) (hk : 0 < k) (hl : 0 < l) (t : ℝ) :
    A (Regular60.E i) m k (spectral t) * Wzero t l m = A (Regular60.E i) m l (spectral t) * Wzero t k m := by
  let U := Metric.ball (spectral t) 1
  have h0 : spectral t ∈ U := Metric.mem_ball_self one_pos
  let z := spectral t + (3:ℂ)/4
  have hz : z ∈ U := by
    change dist (spectral t + (3:ℂ)/4) (spectral t) < 1
    rw [dist_eq_norm, add_sub_cancel_left, norm_div]; norm_num
  have hr : 1 < z.re := by norm_num [z, spectral]
  have ha (a b : ℕ) (hb : 0 < b) : AnalyticOnNhd ℂ (A (Regular60.N i) m a * W m b) U :=
    fun s hs => ((moment i m a).analyticAt s).mul (disk hm hb t s hs)
  have eq : (A (Regular60.N i) m k * W m l) =ᶠ[𝓝 z] (A (Regular60.N i) m l * W m k) := by
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds hr] with s hs
    have hx := ordinary i hm hk (s:=s) hs
    have hy := ordinary i hm hl (s:=s) hs
    rw [Regular60.E,moment_div,Pi.div_apply,div_eq_iff (Packet60.D_ne q hs)] at hx hy
    rw [Pi.mul_apply,Pi.mul_apply,hx,hy]; ring
  have H := (ha k l hl).eqOn_of_preconnected_of_eventuallyEq (ha l k hk)
    (convex_ball (spectral t) 1).isPreconnected hz eq h0
  rw [← evalW,← evalW,Regular60.E,moment_div,moment_div,Pi.div_apply,Pi.div_apply,
    div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact congrArg (fun a : ℂ => a / Packet60.D q (spectral t)) H

/-- This holds also at zero and at the zeros of the radial factor at k. -/
theorem at_height (hm : 0 < m) (hk : 0 < k) (t : ℝ) :
    A (Regular60.E i) m k (spectral t) = measuredW (Regular60.E i) 1 m t * Wzero t k m := by
  have hs := (signed_W (Int.natCast_ne_zero.mpr hm.ne') t).1
  rw [Int.natAbs_natCast] at hs
  rw [measuredW,as_printed,Int.natAbs_natCast,div_mul_eq_mul_div,eq_div_iff hs]
  exact cross_all i hm hk (testHeight_pos t) t

#print axioms cross_all
#print axioms at_height
end GoldbachBelowTwo.Hydra051.Height60
