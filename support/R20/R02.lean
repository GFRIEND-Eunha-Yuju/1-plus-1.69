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

namespace R02

/-- The scale of the translated hyperbolic cosine is strictly positive. -/
theorem cosh_scale_pos {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (h : ℝ) :
    0 < Real.sqrt ((2 * Real.sqrt (u * w) * Real.cosh h) ^ 2 + (w - u) ^ 2) := by
  have hh := Real.cosh_pos h
  positivity

/-- Collapse the two phases using the same real shift for every integration variable. -/
theorem exists_cosh_translate {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (h : ℝ) :
    ∃ c : ℝ, ∀ v : ℝ, u * Real.cosh (h + v) + w * Real.cosh (h - v) =
      Real.sqrt ((2 * Real.sqrt (u * w) * Real.cosh h) ^ 2 + (w - u) ^ 2) *
        Real.cosh (v + c) := by
  let D := Real.sqrt ((2 * Real.sqrt (u * w) * Real.cosh h) ^ 2 + (w - u) ^ 2)
  have hD : 0 < D := cosh_scale_pos hu hw h
  let c := Real.arsinh ((u - w) * Real.sinh h / D)
  have hs : D * Real.sinh c = (u - w) * Real.sinh h := by
    unfold c
    rw [Real.sinh_arsinh, mul_div_cancel₀ _ hD.ne']
  have hsq : D ^ 2 = (2 * Real.sqrt (u * w) * Real.cosh h) ^ 2 + (w - u) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hc : D * Real.cosh c = (u + w) * Real.cosh h := by
    apply (sq_eq_sq₀ (mul_pos hD (Real.cosh_pos c)).le
      (mul_pos (add_pos hu hw) (Real.cosh_pos h)).le).mp
    rw [mul_pow, Real.cosh_sq c, mul_add, ← mul_pow, hs, mul_one, hsq,
      mul_pow (u - w), Real.sinh_sq h, mul_pow (2 * _), mul_pow 2,
      Real.sq_sqrt (mul_pos hu hw).le]
    ring
  refine ⟨c, fun v ↦ ?_⟩
  change _ = D * Real.cosh (v + c)
  rw [Real.cosh_add h v, Real.cosh_sub, Real.cosh_add v c]
  calc
    _ = ((u + w) * Real.cosh h) * Real.cosh v +
        ((u - w) * Real.sinh h) * Real.sinh v := by ring
    _ = _ := by rw [← hc, ← hs]; ring

/-- Translation of the real integration variable works for any Bochner-valued function
of the phase. -/
theorem integral_cosh_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (h : ℝ) (F : ℝ → E) :
    (∫ v : ℝ, F (u * Real.cosh (h + v) + w * Real.cosh (h - v))) =
      ∫ v : ℝ, F (Real.sqrt ((2 * Real.sqrt (u * w) * Real.cosh h) ^ 2 + (w - u) ^ 2) *
        Real.cosh v) := by
  obtain ⟨c, hc⟩ := exists_cosh_translate hu hw h
  simp_rw [hc]
  exact integral_add_right_eq_self
    (fun v : ℝ ↦ F (Real.sqrt ((2 * Real.sqrt (u * w) * Real.cosh h) ^ 2 + (w - u) ^ 2) *
      Real.cosh v)) c

/-- The real exponential kernel for the product formula. -/
theorem integral_exp_neg_cosh_translate {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (h : ℝ) :
    (∫ v : ℝ, Real.exp (-(u * Real.cosh (h + v) + w * Real.cosh (h - v)))) =
      ∫ v : ℝ, Real.exp (-(Real.sqrt
        ((2 * Real.sqrt (u * w) * Real.cosh h) ^ 2 + (w - u) ^ 2) * Real.cosh v)) :=
  integral_cosh_translate hu hw h (fun t ↦ Real.exp (-t))

/-- The same translation for the complex exponential of the real phase. -/
theorem integral_cexp_neg_cosh_translate {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (h : ℝ) :
    (∫ v : ℝ, Complex.exp (-((u * Real.cosh (h + v) + w * Real.cosh (h - v) : ℝ) : ℂ))) =
      ∫ v : ℝ, Complex.exp (-((Real.sqrt
        ((2 * Real.sqrt (u * w) * Real.cosh h) ^ 2 + (w - u) ^ 2) * Real.cosh v : ℝ) : ℂ)) :=
  integral_cosh_translate hu hw h (fun t ↦ Complex.exp (-(t : ℂ)))

/-- Gaussian domination gives absolute convergence for every positive scale. -/
theorem integrable_exp_neg_mul_cosh {D : ℝ} (hD : 0 < D) :
    Integrable (fun v : ℝ ↦ Real.exp (-(D * Real.cosh v))) := by
  refine (integrable_exp_neg_mul_sq (half_pos hD)).mono' ?_ (ae_of_all _ fun v ↦ ?_)
  · have hc : Continuous (fun v : ℝ ↦ Real.exp (-(D * Real.cosh v))) := by fun_prop
    exact hc.aestronglyMeasurable
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hv : v ^ 2 / 2 ≤ Real.cosh v := by
    have ht : 0 ≤ |v| / 2 := by positivity
    have hs := pow_le_pow_left₀ ht (Real.self_le_sinh_iff.mpr ht) 2
    rw [div_pow, sq_abs] at hs
    calc
      v ^ 2 / 2 ≤ 2 * Real.sinh (|v| / 2) ^ 2 + 1 := by linarith
      _ = Real.cosh (2 * (|v| / 2)) := by rw [Real.cosh_two_mul, Real.cosh_sq]; ring
      _ = Real.cosh v := by rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cosh_abs]
  calc
    _ ≤ -(D * (v ^ 2 / 2)) := neg_le_neg (mul_le_mul_of_nonneg_left hv hD.le)
    _ = _ := by ring

/-- Absolute convergence before translation, for the original pair of cosines. -/
theorem integrable_exp_neg_cosh_pair {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (h : ℝ) :
    Integrable (fun v : ℝ ↦ Real.exp (-(u * Real.cosh (h + v) + w * Real.cosh (h - v)))) := by
  obtain ⟨c, hc⟩ := exists_cosh_translate hu hw h
  simp_rw [hc]
  exact (integrable_exp_neg_mul_cosh (cosh_scale_pos hu hw h)).comp_add_right c

/-- Absolute convergence of the complex exponential for the single real phase. -/
theorem integrable_cexp_neg_mul_cosh {D : ℝ} (hD : 0 < D) :
    Integrable (fun v : ℝ ↦ Complex.exp (-((D * Real.cosh v : ℝ) : ℂ))) := by
  simp_rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
  exact (integrable_exp_neg_mul_cosh hD).ofReal (𝕜 := ℂ)

/-- Absolute convergence of the complex exponential before translation. -/
theorem integrable_cexp_neg_cosh_pair {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (h : ℝ) :
    Integrable (fun v : ℝ ↦
      Complex.exp (-((u * Real.cosh (h + v) + w * Real.cosh (h - v) : ℝ) : ℂ))) := by
  simp_rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
  exact (integrable_exp_neg_cosh_pair hu hw h).ofReal (𝕜 := ℂ)

#print axioms integrable_exp_neg_mul_cosh
#print axioms integrable_exp_neg_cosh_pair
#print axioms integrable_cexp_neg_mul_cosh
#print axioms integrable_cexp_neg_cosh_pair
#print axioms cosh_scale_pos
#print axioms exists_cosh_translate
#print axioms integral_cosh_translate
#print axioms integral_exp_neg_cosh_translate
#print axioms integral_cexp_neg_cosh_translate

end R02
end R20
end GoldbachBelowTwo.Hydra051.Independent
