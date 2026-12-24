import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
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
namespace R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

namespace R01

/-- Shift a horizontal contour of an entire function using both vanishing vertical sides. -/
theorem horizontal_shift {F : ℂ → ℂ} {θ : ℝ}
    (hd : Differentiable ℂ F)
    (h₀ : Integrable (fun t : ℝ => F (t : ℂ)))
    (hθ : Integrable (fun t : ℝ => F ((t : ℂ) + θ * Complex.I)))
    (hr : Tendsto (fun R : ℝ => ∫ y : ℝ in 0..θ, F ((R : ℂ) + y * Complex.I))
      atTop (𝓝 0))
    (hl : Tendsto (fun R : ℝ => ∫ y : ℝ in 0..θ, F (((-R : ℝ) : ℂ) + y * Complex.I))
      atTop (𝓝 0)) :
    (∫ t : ℝ, F ((t : ℂ) + θ * Complex.I)) = ∫ t : ℝ, F (t : ℂ) := by
  have hbot := intervalIntegral_tendsto_integral h₀ tendsto_neg_atTop_atBot tendsto_id
  have htop := intervalIntegral_tendsto_integral hθ tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hbot.sub htop).add (hr.const_smul Complex.I)).sub (hl.const_smul Complex.I)
  have hz : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop
      (𝓝 ((∫ t : ℝ, F (t : ℂ)) - (∫ t : ℝ, F ((t : ℂ) + θ * Complex.I)) +
        Complex.I • (0 : ℂ) - Complex.I • (0 : ℂ))) := by
    refine hlim.congr fun R => ?_
    simpa using Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      (((-R : ℝ) : ℂ)) ((R : ℂ) + θ * Complex.I) hd.differentiableOn
  have he := tendsto_nhds_unique hz (tendsto_const_nhds (x := (0 : ℂ)))
  simp only [smul_zero, add_zero, sub_zero, sub_eq_zero] at he
  exact he.symm

private lemma quadratic_le_cosh (x : ℝ) : x ^ 2 / 8 ≤ Real.cosh x := by
  have h : |x| / 2 ≤ Real.exp (|x| / 2) := by
    linarith only [Real.add_one_le_exp (|x| / 2)]
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow, sq_abs, sq (Real.exp _), ← Real.exp_add, add_halves] at hs
  rw [← Real.cosh_abs, Real.cosh_eq]
  linarith only [hs, Real.exp_pos (-|x|)]

private lemma strip_bound {k θ : ℝ} (hk : 0 < k) (hθ : |θ| < Real.pi / 2)
    (x y : ℝ) (hy : |y| ≤ |θ|) :
    ‖Complex.exp (-(k : ℂ) * Complex.cosh ((x : ℂ) + y * Complex.I))‖ ≤
      Real.exp (-(k * Real.cos θ / 8) * x ^ 2) := by
  have hp : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  have hc : Real.cos θ ≤ Real.cos y := by
    simpa only [Real.cos_abs] using Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y)
      (show |θ| ≤ Real.pi by linarith only [hθ, Real.pi_pos]) hy
  rw [Complex.norm_exp, Real.exp_le_exp]
  simp only [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_im,
    Complex.sin_ofReal_im, Complex.cos_ofReal_re, zero_mul, mul_zero, sub_zero, add_zero]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul (quadratic_le_cosh x) hc hp.le (Real.cosh_pos x).le) hk.le
  linarith only [h]

/-- Absolute integrability on a horizontal line inside the strip. -/
theorem integrable_exp_neg_mul_cosh_shift {k θ : ℝ} (hk : 0 < k) (hθ : |θ| < Real.pi / 2) :
    Integrable (fun t : ℝ =>
      Complex.exp (-(k : ℂ) * Complex.cosh ((t : ℂ) + θ * Complex.I))) := by
  have hp : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  have hb : 0 < k * Real.cos θ / 8 := by positivity
  refine (integrable_exp_neg_mul_sq hb).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun t => strip_bound hk hθ t θ le_rfl

/-- Both choices of the vertical side satisfy the same Gaussian estimate. -/
private lemma vertical_decay {k θ : ℝ} (hk : 0 < k) (hθ : |θ| < Real.pi / 2)
    (s : ℝ → ℝ) (hs : ∀ R, s R ^ 2 = R ^ 2) :
    Tendsto (fun R : ℝ => ∫ y : ℝ in 0..θ,
      Complex.exp (-(k : ℂ) * Complex.cosh ((s R : ℂ) + y * Complex.I))) atTop (𝓝 0) := by
  have hp : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  have hb : 0 < k * Real.cos θ / 8 := by positivity
  refine squeeze_zero_norm (a := fun R : ℝ =>
    Real.exp (-(k * Real.cos θ / 8) * R ^ 2) * |θ - 0|) ?_ ?_
  · intro R
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    have ha : |y| ≤ |θ| := by
      rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hy) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [abs_of_nonneg h₁, abs_of_nonneg (h₁.trans h₂)]
        exact h₂
      · rw [abs_of_nonpos h₂, abs_of_nonpos (h₁.trans h₂)]
        exact neg_le_neg h₁
    simpa only [hs R] using strip_bound hk hθ (s R) y ha
  · have ht : Tendsto (fun R : ℝ => k * Real.cos θ / 8 * R ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hb (tendsto_pow_atTop (by decide : 2 ≠ (0 : ℕ)))
    simpa only [Function.comp_def, neg_mul, zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).mul_const |θ - 0|

/-- Translation of the entire kernel through any angle in the open strip. -/
theorem integral_exp_neg_mul_cosh_shift {k θ : ℝ} (hk : 0 < k) (hθ : |θ| < Real.pi / 2) :
    (∫ t : ℝ, Complex.exp (-(k : ℂ) * Complex.cosh ((t : ℂ) + θ * Complex.I))) =
      ∫ t : ℝ, Complex.exp (-(k : ℂ) * Complex.cosh (t : ℂ)) := by
  refine horizontal_shift (F := fun z : ℂ => Complex.exp (-(k : ℂ) * Complex.cosh z))
    (θ := θ) (by fun_prop) ?_ (integrable_exp_neg_mul_cosh_shift hk hθ)
    (vertical_decay hk hθ (fun R => R) (fun _ => rfl))
    (vertical_decay hk hθ (fun R => -R) (fun R => neg_sq R))
  simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
    integrable_exp_neg_mul_cosh_shift hk (θ := 0) (by rw [abs_zero]; exact half_pos Real.pi_pos)

#print axioms horizontal_shift
#print axioms integrable_exp_neg_mul_cosh_shift
#print axioms integral_exp_neg_mul_cosh_shift


end R01
end R20
end GoldbachBelowTwo.Hydra051.Independent
