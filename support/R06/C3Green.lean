import OnlyValue
import C3Area

/-! # R6 c03. Compact-test Green identity in the actual V7Port Maass chart. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff UpperHalfPlane
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.Independent.R6.C3

variable {F G : ℂ → ℂ}

/-- Keep the sign and the y² factor of the project's weight-zero Laplacian explicit. -/
theorem laplacian_eq_negTrace (F : ℂ → ℂ) (z : ℂ) :
    laplacian F z = (z.im : ℂ) ^ 2 * negTrace F z := by
  simp only [laplacian, negTrace, neg_mul, mul_neg]

/-- Green's identity on the whole upper half-plane against a compact test function.
All three occurrences of volume in the conclusion are hyperbolic. -/
theorem green_ibp (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (hs : tsupport G ⊆ {z : ℂ | 0 < z.im}) :
    Integrable (fun w : ℍ ↦ F w * laplacian G w) ∧
    Integrable (fun w : ℍ ↦ laplacian F w * G w) ∧
    (∫ w : ℍ, F w * laplacian G w) = ∫ w : ℍ, laplacian F w * G w := by
  obtain ⟨hl, hr, he⟩ :=
    negTrace_ibp UpperHalfPlane.isOpen_upperHalfPlaneSet hs hF hG hc
  obtain ⟨hli, hle⟩ := area_cancel hl (fun z hz ↦ by
    rw [negTrace_zero (mt (@hs z) hz), mul_zero])
  obtain ⟨hri, hre⟩ := area_cancel hr (fun z hz ↦ by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs z) hz), mul_zero])
  have left : (fun w : ℍ ↦ F w * laplacian G w) =
      fun w : ℍ ↦ (w.im : ℂ) ^ 2 * (F w * negTrace G w) := by
    funext w
    rw [laplacian_eq_negTrace, mul_left_comm]
    rfl
  have right : (fun w : ℍ ↦ laplacian F w * G w) =
      fun w : ℍ ↦ (w.im : ℂ) ^ 2 * (negTrace F w * G w) := by
    funext w
    rw [laplacian_eq_negTrace, mul_assoc]
    rfl
  rw [left, right]
  exact ⟨hli, hri, hle.trans (he.trans hre.symm)⟩

/-- The weak eigenfunction equation for the project's Maass cusp forms.
The test function need not be automorphic. -/
theorem maass_test {N : ℕ} {κ : ℂ} {f : ℍ → ℂ} (hf : IsMaassCuspForm N κ f)
    (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (hs : tsupport G ⊆ {z : ℂ | 0 < z.im}) :
    Integrable (fun w : ℍ ↦ f w * laplacian G w) ∧
    Integrable (fun w : ℍ ↦ (1 / 4 + κ ^ 2) * f w * G w) ∧
    (∫ w : ℍ, f w * laplacian G w) = (1 / 4 + κ ^ 2) * ∫ w : ℍ, f w * G w := by
  obtain ⟨hl, hr, he⟩ := green_ibp hf.smooth hG hc hs
  have ev (w : ℍ) : laplacian (f ∘ UpperHalfPlane.ofComplex) w = (1 / 4 + κ ^ 2) * f w := by
    simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hf.eigen w w.im_pos
  simp only [ev, Function.comp_apply, UpperHalfPlane.ofComplex_apply] at hl hr he
  refine ⟨hl, hr, he.trans ?_⟩
  simp only [mul_assoc, integral_const_mul]

end GoldbachBelowTwo.Hydra051.Independent.R6.C3
