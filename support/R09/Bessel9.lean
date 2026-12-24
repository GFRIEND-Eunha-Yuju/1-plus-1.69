import F15
import F16
import F17
import Finish8
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Radial
open F16
theorem balance {x : ℝ} (hx : 0 < x) {ν : ℂ} (hν : |ν.re| ≤ 1) :
    (x:ℂ)^2 * F16.moment ν 2 x + x * F16.moment ν 1 x - (x:ℂ)^2 * F16.moment ν 0 x =
      ν^2 * besselK ν x := by
  rw [← F17.parts hx ν hν]
  have m0 := (int_moment hν 0 hx).integrable.const_mul ((x:ℂ)^2)
  have m1 := (int_moment hν 1 hx).integrable.const_mul (x:ℂ)
  have m2 := (int_moment hν 2 hx).integrable.const_mul ((x:ℂ)^2)
  have mp : IntegrableOn (fun u => (x:ℂ)^2 * integrand ν 2 x u + (x:ℂ) * integrand ν 1 x u)
      (Ioi (0:ℝ)) := m2.add m1
  unfold F16.moment
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,
    ← integral_add m2 m1,← integral_sub mp.integrable m0]
  apply integral_congr_ae
  filter_upwards with u
  have e : (Real.sinh u : ℂ)^2 = (Real.cosh u : ℂ)^2 - 1 := by
    exact_mod_cast (show Real.sinh u ^ 2 = Real.cosh u ^ 2 - 1 by
      linarith [Real.cosh_sq_sub_sinh_sq u])
  simp only [integrand,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,e]
  ring

theorem equation {ν : ℂ} (hν : |ν.re| ≤ 1) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (besselK ν) (deriv (besselK ν) x) x ∧
    HasDerivAt (deriv (besselK ν))
      ((((x:ℂ)^2 + ν^2) * besselK ν x - x * deriv (besselK ν) x)/(x:ℂ)^2) x := by
  have step {y : ℝ} (hy : 0 < y) : HasDerivAt (besselK ν) (F16.moment ν 1 y) y := by
    rw [←moment_zero]
    exact deriv_moment hν 0 hy
  refine ⟨(step hx).differentiableAt.hasDerivAt,?_⟩
  have dv : deriv (besselK ν) =ᶠ[𝓝 x] F16.moment ν 1 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (step hy).deriv
  have dd : HasDerivAt (deriv (besselK ν)) (F16.moment ν 2 x) x :=
    (deriv_moment hν 1 hx).congr_of_eventuallyEq dv
  have eq := balance hx hν
  rw [moment_zero] at eq
  convert dd using 1
  rw [dv.eq_of_nhds, div_eq_iff (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx.ne'))]
  linear_combination -eq

theorem equation_row {a : ℝ} {n : ℤ} (ha : 0 < a) (hn : n ≠ 0) :
    ODE (pot a n) (radial a n) := by
  apply F15.radial_ode a hn
  apply equation
  unfold spec
  split
  · simp [Complex.mul_re,Complex.mul_im, Review207.Scalar216.theta]
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num;linarith⟩
  · simp
#print axioms equation_row
end Radial

end R9
end GoldbachBelowTwo.Hydra051.Independent
