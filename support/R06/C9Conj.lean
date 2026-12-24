import OnlyValue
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
namespace R6

namespace C9

/-! Weight zero. Real derivatives act on the argument, conjugation acts on the value.
No regularity of the chosen extension outside the open upper half-plane is needed. -/

open UpperHalfPlane

/-- Postcomposition by conjugation commutes with every real iterated derivative. -/
theorem iteratedFDeriv_conj (F : ℂ → ℂ) (z : ℂ) (n : ℕ) (v : Fin n → ℂ) :
    iteratedFDeriv ℝ n (fun w ↦ conj (F w)) z v = conj (iteratedFDeriv ℝ n F z v) := by
  change iteratedFDeriv ℝ n (Complex.conjCLE ∘ F) z v = _
  rw [Complex.conjCLE.iteratedFDeriv_comp_left]
  rfl

/-- The weight-zero hyperbolic Laplacian has real coefficients. -/
theorem laplacian_conj (F : ℂ → ℂ) (z : ℂ) :
    laplacian (fun w ↦ conj (F w)) z = conj (laplacian F z) := by
  simp only [laplacian, iteratedFDeriv_conj, map_mul, map_add, map_neg, map_pow,
    Complex.conj_ofReal]

/-- Both orientations are covered by the difference of the two set integrals. -/
theorem intervalIntegral_conj (g : ℝ → ℂ) (a b : ℝ) :
    (∫ x in a..b, conj (g x)) = conj (∫ x in a..b, g x) := by
  simp only [intervalIntegral, integral_conj, map_sub]

/-- The eigenvalue is real even on the exceptional branch of the spectral parameter. -/
theorem maass_conj {q : ℕ} {b : ℝ} {f : ℍ → ℂ} (hf : IsMaassCuspForm q (spec b) f) :
    IsMaassCuspForm q (spec b) (fun w ↦ conj (f w)) := by
  refine ⟨Complex.conjCLE.contDiff.comp_contDiffOn hf.smooth, ?_, ?_, ?_, ?_⟩
  · intro γ hγ w
    exact congrArg (conj : ℂ → ℂ) (hf.invariant γ hγ w)
  · intro z hz
    change laplacian (fun w ↦ conj ((↑ₕ f) w)) z =
      (1 / 4 + spec b ^ 2) * conj ((↑ₕ f) z)
    rw [laplacian_conj, hf.eigen z hz, spec_sq, map_mul, Complex.conj_ofReal]
  · obtain ⟨B, hB⟩ := hf.bounded
    exact ⟨B, fun w ↦ (Complex.norm_conj (f w)).trans_le (hB w)⟩
  · intro γ y hy
    rw [intervalIntegral_conj (fun x ↦ f (γ • hpt x y hy)), hf.cuspidal γ y hy, map_zero]

/-- A nonzero multiplier is a real linear equivalence. Zero is handled separately. -/
theorem iteratedFDeriv_const_mul (c : ℂ) (F : ℂ → ℂ) (z : ℂ) (n : ℕ) (v : Fin n → ℂ) :
    iteratedFDeriv ℝ n (fun w ↦ c * F w) z v = c * iteratedFDeriv ℝ n F z v := by
  by_cases hc : c = 0
  · subst c
    simp
  let L : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  change iteratedFDeriv ℝ n (L ∘ F) z v = _
  rw [L.iteratedFDeriv_comp_left]
  rfl

/-- The scalar may be any complex number. -/
theorem laplacian_const_mul (c : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    laplacian (fun w ↦ c * F w) z = c * laplacian F z := by
  unfold laplacian
  rw [iteratedFDeriv_const_mul, iteratedFDeriv_const_mul, ← mul_add, mul_left_comm]

/-- Scalar closure holds for any spectral parameter. -/
theorem maass_const_mul {q : ℕ} {κ : ℂ} {f : ℍ → ℂ} (hf : IsMaassCuspForm q κ f) (c : ℂ) :
    IsMaassCuspForm q κ (fun w ↦ c * f w) := by
  refine ⟨hf.smooth.const_smul c, ?_, ?_, ?_, ?_⟩
  · intro γ hγ w
    exact congrArg (c * ·) (hf.invariant γ hγ w)
  · intro z hz
    change laplacian (fun w ↦ c * (↑ₕ f) w) z = (1 / 4 + κ ^ 2) * (c * (↑ₕ f) z)
    rw [laplacian_const_mul, hf.eigen z hz, mul_left_comm]
  · obtain ⟨B, hB⟩ := hf.bounded
    exact ⟨‖c‖ * B, fun w ↦ (norm_mul c (f w)).trans_le
      (mul_le_mul_of_nonneg_left (hB w) (norm_nonneg c))⟩
  · intro γ y hy
    rw [intervalIntegral.integral_const_mul, hf.cuspidal γ y hy, mul_zero]

#print axioms iteratedFDeriv_conj
#print axioms laplacian_conj
#print axioms intervalIntegral_conj
#print axioms maass_conj
#print axioms iteratedFDeriv_const_mul
#print axioms laplacian_const_mul
#print axioms maass_const_mul
end C9
end R6
end GoldbachBelowTwo.Hydra051.Independent
