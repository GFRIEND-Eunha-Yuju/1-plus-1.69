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

namespace K04

def F (x t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Complex.I * (t : ℂ) * z - (x : ℂ) * Complex.cosh z)

theorem cosh_re (u y : ℝ) :
    (Complex.cosh ((u : ℂ) + y * Complex.I)).re = Real.cosh u * Real.cos y := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [Complex.cos_ofReal_re]

theorem cosh_im (u y : ℝ) :
    (Complex.cosh ((u : ℂ) + y * Complex.I)).im = Real.sinh u * Real.sin y := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [Complex.sinh_ofReal_re, Complex.sin_ofReal_re]

theorem norm_cosh_sq (u y : ℝ) :
    ‖Complex.cosh ((u : ℂ) + y * Complex.I)‖ ^ 2 = Real.sinh u ^ 2 + Real.cos y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, cosh_re, cosh_im, ← sq, ← sq,
    mul_pow, mul_pow, Real.cosh_sq, Real.sin_sq]
  ring

theorem abs_sinh_le_norm_cosh (u y : ℝ) :
    |Real.sinh u| ≤ ‖Complex.cosh ((u : ℂ) + y * Complex.I)‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs, norm_cosh_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem exponent_re (x t u y : ℝ) :
    (2 * Complex.I * (t : ℂ) * ((u : ℂ) + y * Complex.I) -
      (x : ℂ) * Complex.cosh ((u : ℂ) + y * Complex.I)).re =
      -2 * t * y - x * Real.cosh u * Real.cos y := by
  rw [two_mul]
  simp [cosh_re]
  ring

theorem exponent_im (x t u y : ℝ) :
    (2 * Complex.I * (t : ℂ) * ((u : ℂ) + y * Complex.I) -
      (x : ℂ) * Complex.cosh ((u : ℂ) + y * Complex.I)).im =
      2 * t * u - x * Real.sinh u * Real.sin y := by
  rw [two_mul]
  simp [cosh_im]
  ring

theorem norm_F (x t u y : ℝ) :
    ‖F x t ((u : ℂ) + y * Complex.I)‖ =
      Real.exp (-2 * t * y - x * Real.cosh u * Real.cos y) := by
  rw [F, Complex.norm_exp, exponent_re]

def a (t : ℝ) : ℝ := Real.pi / 2 - 1 / (2 * t)

theorem a_pos {t : ℝ} (ht : 1 < t) : 0 < a t := by
  have ht' : 0 < t := by linarith
  have h : 1 / (2 * t) < 1 := (div_lt_iff₀ (by positivity : 0 < 2 * t)).2 (by linarith)
  unfold a
  linarith [Real.two_le_pi]

theorem a_lt_pi_div_two {t : ℝ} (ht : 1 < t) : a t < Real.pi / 2 := by
  have ht' : 0 < t := by linarith
  exact sub_lt_self _ (by positivity : 0 < 1 / (2 * t))

theorem cosh_mul_exp_le {t : ℝ} (ht : 1 < t) :
    Real.cosh (Real.pi * t) * Real.exp (-2 * t * a t) ≤ Real.exp 1 := by
  have ht' : 0 < t := by linarith
  have hp : 0 < Real.pi * t := mul_pos Real.pi_pos ht'
  have hc : Real.cosh (Real.pi * t) ≤ Real.exp (Real.pi * t) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (neg_le_self hp.le)]
  calc
    _ ≤ Real.exp (Real.pi * t) * Real.exp (-2 * t * a t) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = Real.exp 1 := by
      rw [← Real.exp_add]
      congr 1
      unfold a
      field_simp
      ring

#print axioms cosh_re
#print axioms cosh_im
#print axioms norm_cosh_sq
#print axioms abs_sinh_le_norm_cosh
#print axioms exponent_re
#print axioms exponent_im
#print axioms norm_F
#print axioms a_pos
#print axioms a_lt_pi_div_two
#print axioms cosh_mul_exp_le

end K04
end R14
end GoldbachBelowTwo.Hydra051.Independent
