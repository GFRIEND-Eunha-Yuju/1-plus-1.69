import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J21
open BesselPort214.Ord.T17Paper (formula Test)

theorem formula_eq_kernel (b : Bool) (f : ℝ → ℂ) (t : ℝ) :
    formula 0 b f t = Scalar208.kernel b f t := by
  simp only [BesselPort214.Ord.T17Paper.formula, Scalar208.kernel, Scalar208.jp,
    Scalar208.kp, Scalar208.order2,
    pow_zero, inv_one, mul_one, one_mul, Complex.ofReal_sinh, Complex.ofReal_cosh,
    Complex.ofReal_mul, Complex.ofReal_neg, mul_neg]

theorem kernel_mul (b : Bool) (f : ℝ → ℂ) (t : ℝ) (c : ℂ) :
    Scalar208.kernel b (fun x ↦ c * f x) t = c * Scalar208.kernel b f t := by
  have aux (a : ℝ → ℂ) :
      (∫ x in Ioi (0 : ℝ), a x * (c * f x) / (x : ℂ)) =
        c * ∫ x in Ioi (0 : ℝ), a x * f x / (x : ℂ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [mul_left_comm, mul_div_assoc])
  unfold Scalar208.kernel Scalar208.jp Scalar208.kp
  split
  · rw [aux (fun x ↦ besselK (Scalar208.order2 t) x), mul_left_comm]
  · rw [aux (fun x ↦ besselJ (Scalar208.order2 t) x - besselJ (Scalar208.order2 (-t)) x),
      mul_left_comm]

variable {D X : ℝ} {f : ℝ → ℂ}

theorem normalized (hg : BesselBumpClass D X f) (hx : 0 < X) :
    Test X X (fun x ↦ ((max 1 D : ℝ) : ℂ)⁻¹ * f x) := by
  have hd : 0 < max 1 D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs : ContDiff ℝ ∞ (fun x ↦ ((max 1 D : ℝ) : ℂ)⁻¹ * f x) :=
    contDiff_const.mul hg.1
  refine ⟨hs.contDiffOn, ?_, ?_⟩
  · apply closure_minimal _ isClosed_Icc
    intro x h
    apply hg.2.1
    intro hz
    exact h.1 (by simp [hz])
  · intro n hn x hpos
    have hf : ContDiffAt ℝ n f x := hg.1.contDiffAt.of_le (by simp)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi _)
      (hs.contDiffAt.of_le (by simp)) hpos, iteratedDeriv_const_mul _ hf, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hd.le]
    apply (inv_mul_le_iff₀ hd).mpr
    have hu := hg.2.2 n hn x
    rw [Real.rpow_neg hx.le, Real.rpow_natCast] at hu
    rw [one_div]
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- The two signs have a common tail constant, independent of the support scale. -/
theorem tail_bound (hg : BesselBumpClass D X f) (hx : 0 < X) (b : Bool)
    {t : ℝ} (ht : 16 * max X 1 < t) :
    ‖Scalar208.kernel b f t‖ ≤ (max 1 D * 13000) * (1 / t ^ (5/2 : ℝ) + X / t ^ 3) := by
  have hd : 0 < max 1 D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h := R12.Bounds.both b hx le_rfl (normalized hg hx) ht
  rw [formula_eq_kernel, kernel_mul b f t, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hd.le, div_self hx.ne', one_pow, mul_one] at h
  rw [mul_assoc]
  exact (inv_mul_le_iff₀ hd).mp h

theorem tail (hg : BesselBumpClass D X f) (hx : 0 < X) (b : Bool) :
    ∃ B : ℝ, ∀ t : ℝ, 0 < t → 16 * max X 1 < t →
      ‖Scalar208.kernel b f t‖ ≤ B * (1 / t ^ (5/2 : ℝ) + X / t ^ 3) :=
  ⟨max 1 D * 13000, fun _ _ ht ↦ tail_bound hg hx b ht⟩

#print axioms formula_eq_kernel
#print axioms kernel_mul
#print axioms normalized
#print axioms tail_bound
#print axioms tail
end J21
end R13
end GoldbachBelowTwo.Hydra051.Independent
