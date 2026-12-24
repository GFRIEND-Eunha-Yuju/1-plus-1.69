import Wave9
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

namespace F15

/-- Differentiate a complex-valued function along real dilation. -/
private theorem dilate {K : ℝ → ℂ} {c y : ℝ} {z : ℂ} (h : HasDerivAt K z (c * y)) :
    HasDerivAt (fun t ↦ K (c * t)) ((c : ℂ) * z) y := by
  have hc : HasDerivAt (fun t : ℝ ↦ c * t) c y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul c
  simpa only [Function.comp_def, Complex.real_smul] using
    h.scomp y (h := fun t : ℝ ↦ c * t) hc

/-- Express the derivative of the square-root factor without a root in the denominator. -/
private theorem root_deriv (d : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ d * (Real.sqrt t : ℂ))
      (d * (Real.sqrt y : ℂ) / (2 * (y : ℂ))) y := by
  have e : 1 / (2 * Real.sqrt y) = Real.sqrt y / (2 * y) := by
    have hs := Real.sqrt_pos.2 hy
    field_simp
    nlinarith [Real.sq_sqrt hy.le]
  refine ((Real.hasDerivAt_sqrt hy.ne').ofReal_comp.const_mul d).congr_deriv ?_
  rw [e]
  push_cast
  ring

/-- The cross terms in the second derivative cancel the first derivative term of K. -/
private theorem cancel_terms (c y s k u v : ℂ) (hc : c ≠ 0) (hy : y ≠ 0) :
    (-s / (4 * y ^ 2) * k + s / (2 * y) * (c * u)) +
      (s / (2 * y) * (c * u) +
       s * (c * (c * ((((c * y) ^ 2 + (1 / 4 - v)) * k - c * y * u) / (c * y) ^ 2)))) =
      (c ^ 2 - v / y ^ 2) * (s * k) := by
  field_simp
  ring

private theorem scaled_ode (a c : ℝ) (hc : 0 < c) (d : ℂ) (K : ℝ → ℂ)
    (hK : ∀ x : ℝ, 0 < x →
      HasDerivAt K (deriv K x) x ∧
      HasDerivAt (deriv K)
        ((((x : ℂ) ^ 2 + (Complex.I * spec a) ^ 2) * K x - x * deriv K x) / (x : ℂ) ^ 2) x) :
    ODE (fun y : ℝ ↦ (c : ℂ) ^ 2 - (a : ℂ) / (y : ℂ) ^ 2)
      (fun y ↦ d * (Real.sqrt y : ℂ) * K (c * y)) := by
  let S (t : ℝ) := d * (Real.sqrt t : ℂ)
  let D (t : ℝ) := S t / (2 * (t : ℂ))
  let G (t : ℝ) := K (c * t)
  let H (t : ℝ) := (c : ℂ) * deriv K (c * t)
  have hS : ∀ t : ℝ, 0 < t → HasDerivAt S (D t) t := fun _ ht ↦ root_deriv d ht
  have hG : ∀ t : ℝ, 0 < t → HasDerivAt G (H t) t :=
    fun t ht ↦ dilate (hK (c * t) (mul_pos hc ht)).1
  have hfirst : ∀ t : ℝ, 0 < t →
      HasDerivAt (S * G) (D t * G t + S t * H t) t :=
    fun t ht ↦ (hS t ht).mul (hG t ht)
  intro y hy
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hD : HasDerivAt D (-S y / (4 * (y : ℂ) ^ 2)) y := by
    have h₂ : HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ)) (2 : ℂ) y := by
      simpa only [Complex.ofReal_one, mul_one] using
        (hasDerivAt_id' y).ofReal_comp.const_mul (2 : ℂ)
    refine ((hS y hy).fun_div h₂ (mul_ne_zero two_ne_zero hy')).congr_deriv ?_
    dsimp only [D]
    field_simp
    ring
  have hH := (dilate (c := c) (y := y) (hK (c * y) (mul_pos hc hy)).2).const_mul (c : ℂ)
  have hν : (Complex.I * spec a) ^ 2 = 1 / 4 - (a : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    linear_combination -(spec_sq a)
  rw [Complex.ofReal_mul, hν] at hH
  refine ⟨(hfirst y hy).differentiableAt.hasDerivAt, ?_⟩
  have hsecond := (hD.mul (hG y hy)).add ((hS y hy).mul hH)
  refine (hsecond.congr_deriv ?_).congr_of_eventuallyEq ?_
  · exact cancel_terms c y (S y) (G y) (deriv K (c * y)) a
      (Complex.ofReal_ne_zero.mpr hc.ne') hy'
  · filter_upwards [lt_mem_nhds hy] with t ht
    exact (hfirst t ht).deriv

/-- The modified Bessel equation implies the radial equation for either sign of n. -/
theorem radial_ode (a : ℝ) {n : ℤ} (hn : n ≠ 0)
    (hK : let K := besselK (Complex.I * spec a)
          ∀ x : ℝ, 0 < x →
            HasDerivAt K (deriv K x) x ∧
            HasDerivAt (deriv K)
              ((((x : ℂ) ^ 2 + (Complex.I * spec a) ^ 2) * K x - x * deriv K x) /
                (x : ℂ) ^ 2) x) :
    ODE (pot a n) (radial a n) := by
  have hn' : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hc : 0 < frequency n := by unfold frequency; positivity
  have he : radial a n = fun y ↦
      (Real.sqrt (4 * (n.natAbs : ℝ)) : ℂ) * (Real.sqrt y : ℂ) *
        besselK (Complex.I * spec a) (frequency n * y) := by
    funext y
    have ep : 4 * Real.pi * n.natAbs * y / Real.pi = 4 * (n.natAbs : ℝ) * y := by
      field_simp
    have ef : 4 * Real.pi * n.natAbs * y / 2 = frequency n * y := by
      unfold frequency
      ring
    rw [radial, W0, ep, ef, Real.sqrt_mul (by positivity), Complex.ofReal_mul]
  rw [he]
  exact scaled_ode a (frequency n) hc (Real.sqrt (4 * (n.natAbs : ℝ)))
    (besselK (Complex.I * spec a)) hK

#check @radial_ode
#print axioms radial_ode

end F15
end R9
end GoldbachBelowTwo.Hydra051.Independent
