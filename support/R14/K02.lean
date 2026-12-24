import Printed13
import I14
import H13
import H18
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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace K02

open BesselPort214.Ord.T17Paper (Test)

variable {X Y : ℝ} {g : ℝ → ℂ} {d : ℂ}

/-- Exponential transform on the positive half-line. -/
def L (g : ℝ → ℂ) (d : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * d) * (g x / (x : ℂ))

private theorem exp_bound {x : ℝ} (hx : 0 < x) (hd : 0 ≤ d.re) :
    ‖Complex.exp (-(x : ℂ) * d)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, neg_mul, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact neg_nonpos.mpr (mul_nonneg hx.le hd)

theorem L_interval (hx : 0 < X) (hg : Test X Y g) (d : ℂ) :
    L g d = ∫ x in X..8*X, Complex.exp (-(x : ℂ) * d) * (g x / (x : ℂ)) := by
  simpa only [L, mul_div_assoc] using hg.interval hx (fun x ↦ Complex.exp (-(x : ℂ) * d))

theorem norm_L_le (hx : 0 < X) (hg : Test X Y g) (hd : 0 ≤ d.re) :
    ‖L g d‖ ≤ 8 := by
  have hab : X ≤ 8*X := by linarith
  rw [L_interval hx hg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / X) ?_).trans ?_
  · intro x h
    rw [uIoc_of_le hab] at h
    have hp := hx.trans h.1
    have hg0 : ‖g x‖ ≤ 1 := by simpa using hg.derivs 0 (by decide) x hp
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact (mul_le_of_le_one_left (by positivity) (exp_bound hp hd)).trans
      (div_le_div₀ zero_le_one hg0 hx h.1.le)
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    field_simp
    linarith

/-- Integration by parts, with no restriction on the complex frequency. -/
theorem ibp24 (hx : 0 < X) (hg : Test24 X Y g) (d : ℂ) :
    d * L g d = ∫ x in X..8*X, Complex.exp (-(x : ℂ) * d) *
      ((deriv g x * (x : ℂ) - g x) / (x : ℂ)^2) := by
  have hab : X ≤ 8*X := by linarith
  have dg : Differentiable ℝ g := hg.1.differentiable (by simp)
  have cg := hg.1.continuous
  have cv : Continuous (deriv g) := by
    simpa using hg.1.continuous_iteratedDeriv 1 (by simp)
  let F := fun x : ℝ ↦ Complex.exp (-(x : ℂ) * d) * (g x / (x : ℂ))
  let G := fun x : ℝ ↦ Complex.exp (-(x : ℂ) * d) *
    ((deriv g x * (x : ℂ) - g x) / (x : ℂ)^2)
  have deq (x : ℝ) (h : x ∈ uIcc X (8*X)) :
      HasDerivAt F (G x - d * F x) x := by
    rw [uIcc_of_le hab] at h
    have nz := Complex.ofReal_ne_zero.mpr (hx.trans_le h.1).ne'
    have dr := Complex.hasDerivAt_ofReal x
    have hh := (dr.neg.mul_const d).cexp.mul ((dg x).hasDerivAt.div dr nz)
    convert hh using 1
    simp only [F, G, Pi.div_apply, Pi.neg_apply]
    ring
  have i1 : IntervalIntegrable (fun x ↦ d * F x) volume X (8*X) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro x h
    have nz := Complex.ofReal_ne_zero.mpr (hx.trans_le h.1).ne'
    apply ContinuousAt.continuousWithinAt
    unfold F
    fun_prop (disch := assumption)
  have i2 : IntervalIntegrable G volume X (8*X) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro x h
    have nz := Complex.ofReal_ne_zero.mpr (hx.trans_le h.1).ne'
    have nz2 := pow_ne_zero 2 nz
    apply ContinuousAt.continuousWithinAt
    unfold G
    fun_prop (disch := assumption)
  have hL : L g d = ∫ x in X..8*X, F x := by
    simpa only [L, F, mul_div_assoc] using
      R75.restrict_test hx cg hg.2.2.1 (fun x ↦ Complex.exp (-(x : ℂ) * d))
  rw [hL, ← intervalIntegral.integral_const_mul]
  symm
  change (∫ x in X..8*X, G x) = _
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub i2 i1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt deq (i2.sub i1)]
  obtain ⟨a,b⟩ := R75.ends cg hg.2.2.1
  simp [F, a, b]

/-- On the integration domain the zero extension agrees with the original test. -/
theorem L_extend (g : ℝ → ℂ) (d : ℂ) :
    L (BesselPort214.Ord.T17Paper.extend g) d = L g d := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [BesselPort214.Ord.T17Paper.extend, indicator_of_mem hx]

/-- The integration-by-parts identity for the original positive-axis test. -/
theorem ibp (hx : 0 < X) (hg : Test X Y g) (d : ℂ) :
    d * L g d = ∫ x in X..8*X, Complex.exp (-(x : ℂ) * d) *
      ((deriv g x * (x : ℂ) - g x) / (x : ℂ)^2) := by
  rw [← L_extend g d, ibp24 hx (hg.extend24 hx)]
  apply intervalIntegral.integral_congr
  intro x h
  rw [uIcc_of_le (show X ≤ 8*X by linarith)] at h
  have he : BesselPort214.Ord.T17Paper.extend g =ᶠ[𝓝 x] g := by
    filter_upwards [Ioi_mem_nhds (hx.trans_le h.1)] with z hz
    exact indicator_of_mem hz g
  simp only [he.deriv_eq, he.eq_of_nhds]

private theorem quotient_bound (hy : 0 < Y) (hyx : Y ≤ X)
    (hg : Test24 X Y g) {x : ℝ} (hx : X ≤ x) :
    ‖(deriv g x * (x : ℂ) - g x) / (x : ℂ)^2‖ ≤ 2 / (X * Y) := by
  have hX := hy.trans_le hyx
  have hp := hX.trans_le hx
  have hg0 : ‖g x‖ ≤ 1 := by simpa using hg.2.2.2 0 (by decide) x hp
  have hg1 : ‖deriv g x‖ ≤ 1 / Y := by simpa using hg.2.2.2 1 (by decide) x hp
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (sq_nonneg _)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  refine (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hg1 hp.le) hg0) (sq_nonneg _)).trans ?_
  calc
    _ ≤ 2 / (x * Y) := by
      field_simp
      linarith
    _ ≤ 2 / (X * Y) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right hx hy.le)

/-- One integration by parts costs at most two terms of size 1/(X Y) on a length 7X. -/
theorem norm_mul_norm_L_le_fourteen (hy : 0 < Y) (hyx : Y ≤ X)
    (hg : Test X Y g) (hd : 0 ≤ d.re) : ‖d‖ * ‖L g d‖ ≤ 14 / Y := by
  have hx := hy.trans_le hyx
  have hab : X ≤ 8*X := by linarith
  have he := hg.extend24 hx
  rw [← norm_mul, ← L_extend g d, ibp24 hx he]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / (X * Y)) ?_).trans_eq ?_
  · intro x h
    rw [uIoc_of_le hab] at h
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_bound (hx.trans h.1) hd)).trans
      (quotient_bound hy hyx he h.1.le)
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    field_simp
    ring

theorem norm_mul_norm_L_le (hy : 0 < Y) (hyx : Y ≤ X)
    (hg : Test X Y g) (hd : 0 ≤ d.re) : ‖d‖ * ‖L g d‖ ≤ 32 / Y :=
  (norm_mul_norm_L_le_fourteen hy hyx hg hd).trans
    (div_le_div_of_nonneg_right (by norm_num) hy.le)

theorem bounds (hx : 0 < X) (hy : 0 < Y) (hyx : Y ≤ X)
    (hg : Test X Y g) (hd : 0 ≤ d.re) : ‖L g d‖ ≤ 8 ∧ ‖d‖ * ‖L g d‖ ≤ 32 / Y :=
  ⟨norm_L_le hx hg hd, norm_mul_norm_L_le hy hyx hg hd⟩

#print axioms L_interval
#print axioms norm_L_le
#print axioms ibp24
#print axioms ibp
#print axioms L_extend
#print axioms norm_mul_norm_L_le_fourteen
#print axioms norm_mul_norm_L_le
#print axioms bounds
end K02
end R14
end GoldbachBelowTwo.Hydra051.Independent
