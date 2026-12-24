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

namespace F12
variable {a y : ℝ} {n : ℤ}

/-- The same integrable majorant covers both branches of the spectral parameter. -/
theorem bessel_exp {ν : ℂ} (hν : |ν.re| ≤ 1) {x : ℝ} (hx : 4 ≤ x) :
    ‖besselK ν x‖ ≤ Real.exp (4 - x) := by
  have hi := (integrableOn_exp_neg_Ioi 0).integrable.const_mul (Real.exp (4 - x))
  unfold besselK
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (Review200.strip_cosh hν (le_of_lt ht))
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hc : t ≤ 2 * Real.cosh t := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp t, Real.exp_pos (-t)]
    linarith only [hc, mul_le_mul_of_nonneg_left (Real.one_le_cosh t) (sub_nonneg.mpr hx)]
  · rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-- Uniform in the positive eigenvalue and in either sign of the nonzero mode. -/
theorem radial_bound (ha : 0 < a) (hx : 4 ≤ frequency n * y) :
    ‖radial a n y‖ ≤ Real.sqrt (4 * n.natAbs) * Real.sqrt y *
      Real.exp (4 - frequency n * y) := by
  have hs : |(Complex.I * spec a).re| ≤ 1 := by linarith [spec_order_bound ha]
  have hsqrt : 4 * Real.pi * (n.natAbs : ℝ) * y / Real.pi = 4 * n.natAbs * y := by
    field_simp
  have harg : 4 * Real.pi * (n.natAbs : ℝ) * y / 2 = frequency n * y := by
    unfold frequency
    ring
  rw [radial, W0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    hsqrt, harg, Real.sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (bessel_exp hs hx) (by positivity)

/-- Every fixed real power is dominated by the exponential tail. -/
theorem rpow_decay (ha : 0 < a) (hn : n ≠ 0) (s : ℝ) :
    Tendsto (fun y : ℝ ↦ ((y ^ s : ℝ) : ℂ) * radial a n y) atTop (𝓝 0) := by
  have hf : 0 < frequency n := by
    have h := Int.natAbs_pos.mpr hn
    unfold frequency
    positivity
  have htop : Tendsto (fun y : ℝ ↦ frequency n * y) atTop atTop :=
    tendsto_id.const_mul_atTop hf
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s + 1/2)
    (frequency n) hf).const_mul (Real.sqrt (4 * n.natAbs) * Real.exp 4)
  rw [mul_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ), htop.eventually (eventually_ge_atTop 4)]
    with y hy hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
  refine (mul_le_mul_of_nonneg_left (radial_bound ha hx)
    (Real.rpow_nonneg hy.le s)).trans_eq ?_
  rw [Real.sqrt_eq_rpow y, Real.rpow_add hy, sub_eq_add_neg, Real.exp_add, neg_mul]
  ring

/-- Decay at the cusp, including the transition eigenvalue and the exceptional spectrum. -/
theorem decay (ha : 0 < a) (hn : n ≠ 0) : Tendsto (radial a n) atTop (𝓝 0) := by
  simpa only [Real.rpow_zero, Complex.ofReal_one, one_mul] using rpow_decay ha hn 0

theorem pow_decay (ha : 0 < a) (hn : n ≠ 0) (k : ℕ) :
    Tendsto (fun y : ℝ ↦ (y : ℂ)^k * radial a n y) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast, Complex.ofReal_pow] using rpow_decay ha hn k

/-- A polynomial of any degree, with arbitrary complex coefficients. -/
theorem polynomial_decay (ha : 0 < a) (hn : n ≠ 0) (p : Polynomial ℂ) :
    Tendsto (fun y : ℝ ↦ p.eval (y : ℂ) * radial a n y) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, add_mul, add_zero] using hp.add hq
  | monomial k c =>
    simpa only [Polynomial.eval_monomial, mul_assoc, mul_zero] using
      (pow_decay ha hn k).const_mul c

#print axioms bessel_exp
#print axioms radial_bound
#print axioms rpow_decay
#print axioms decay
#print axioms pow_decay
#print axioms polynomial_decay

end F12
end R9
end GoldbachBelowTwo.Hydra051.Independent
