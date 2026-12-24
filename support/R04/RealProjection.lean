import RealMode
import RealContinuity
import RealRadial

/-! Real-height moments of the fixed incoming rows. The auxiliary height alone
requires a nonvanishing K-value. The requested height may be any positive real. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.Independent.RealProjection
open Projective59 Moments60 Regular60 OrbitRead59
variable {q m : ℕ} {k l : ℝ} [NeZero q] (i : IndexB q)

def coeff (E : Review208.Series) (d : ℤ) (hk : 0 < k) (s : ℂ) : ℂ :=
  ∫ x in (0:ℝ)..1, E (upperLine k hk x) s * eAdd (-(d:ℝ)*x)

theorem entire (d : ℤ) (hk : 0 < k) : Differentiable ℂ (coeff (Regular60.N i) d hk) := by
  let F : ℝ → ℂ → ℂ := fun x s => Regular60.N i (upperLine k hk x) s * eAdd (-(d:ℝ)*x)
  have hc : Continuous F.uncurry := by
    apply (regular_N_continuous_upperLine i k hk).mul
    unfold eAdd
    fun_prop
  exact integral_entire hc (fun x => ((numerator i).choose_spec.1 _).mul_const (eAdd (-(d:ℝ)*x)))

theorem div (d : ℤ) (hk : 0 < k) (s : ℂ) :
    coeff (Regular60.E i) d hk s = coeff (Regular60.N i) d hk s / Packet60.D q s := by
  simp only [coeff, Regular60.E, quotient, div_mul_eq_mul_div, intervalIntegral.integral_div]

theorem ordinary (hm : 0 < m) (hk : 0 < k) {s : ℂ} (hs : 1 < s.re) :
    coeff (Regular60.E i) m hk s = coefficient i m s * RealRadial.W m k s := by
  refine Eq.trans ?_ (RealMode.projection i m hm hk ⟨s,hs⟩ (w := RealRadial.W m k s)
    (RealRadial.line_W hm hk (s := s) (by linarith)))
  unfold coeff Regular60.E quotient Regular60.N
  simp_rw [one_smul,fun z => (numerator i).choose_spec.2.2 z ⟨s,hs⟩]

theorem cross_all (hm : 0 < m) (hk : 0 < k) (hl : 0 < l) (t : ℝ) :
    coeff (Regular60.E i) m hk (spectral t) * Wzero t l m =
    coeff (Regular60.E i) m hl (spectral t) * Wzero t k m := by
  let U := Metric.ball (spectral t) 1
  have h0 : spectral t ∈ U := Metric.mem_ball_self one_pos
  let z := spectral t + (3:ℂ)/4
  have hz : z ∈ U := by
    change dist (spectral t + (3:ℂ)/4) (spectral t) < 1
    rw [dist_eq_norm, add_sub_cancel_left, norm_div]; norm_num
  have hr : 1 < z.re := by norm_num [z, spectral]
  have ha {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      AnalyticOnNhd ℂ (coeff (Regular60.N i) m ha * RealRadial.W m b) U :=
    fun s hs => ((entire i m ha).analyticAt s).mul (RealRadial.disk hm hb t s hs)
  have eq : (coeff (Regular60.N i) m hk * RealRadial.W m l) =ᶠ[𝓝 z]
      (coeff (Regular60.N i) m hl * RealRadial.W m k) := by
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds hr] with s hs
    have hx := ordinary i hm hk (s:=s) hs
    have hy := ordinary i hm hl (s:=s) hs
    rw [div,div_eq_iff (Packet60.D_ne q hs)] at hx hy
    rw [Pi.mul_apply,Pi.mul_apply,hx,hy]; ring
  have H := (ha hk hl).eqOn_of_preconnected_of_eventuallyEq (ha hl hk)
    (convex_ball (spectral t) 1).isPreconnected hz eq h0
  rw [← RealRadial.evalW,← RealRadial.evalW,div,div,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact congrArg (fun a : ℂ => a / Packet60.D q (spectral t)) H

theorem positive (hm : 0 < m) (hk : 0 < k) (t : ℝ) :
    coeff (Regular60.E i) m hk (spectral t) = measuredW (Regular60.E i) 1 m t * Wzero t k m := by
  have hs := (signed_W (Int.natCast_ne_zero.mpr hm.ne') t).1
  rw [Int.natAbs_natCast] at hs
  rw [measuredW,Int.natAbs_natCast,div_mul_eq_mul_div,eq_div_iff hs]
  have H := cross_all i hm hk (Nat.cast_pos.mpr (testHeight_pos t) : (0:ℝ) < _) t
  simpa only [coeff,line_nat (testHeight_pos t),signedIntegral,one_smul] using H

#print axioms entire
#print axioms ordinary
#print axioms cross_all
#print axioms positive
end GoldbachBelowTwo.Hydra051.Independent.RealProjection
