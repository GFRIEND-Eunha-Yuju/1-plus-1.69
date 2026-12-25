import EKLimit051

/-! # Two applications of the radial operator to the actual `cutTest`

The Euler derivative acts on both the real cutoff and the complex test.  Conjugating
by `x * exp (-x * cosh b)` first avoids dividing by this factor or by `sinh b`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff
namespace GoldbachBelowTwo.Hydra051.EKLimit

/-- Euler derivative with real independent variable. -/
def polyE {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (x : ℝ) : F := x • deriv f x

/-- The radial operator on the complex test, before division by `x`. -/
def polyP (f : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ 2 * f x - polyE (polyE f) x

theorem polyE_real (f : ℝ → ℝ) (x : ℝ) : polyE f x = x * deriv f x := rfl

theorem polyE_complex (f : ℝ → ℂ) (x : ℝ) :
    polyE f x = (x : ℂ) * deriv f x := Complex.real_smul

theorem polyE_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (polyE f) :=
  contDiff_id.mul (contDiff_infty_iff_deriv.mp hf).2

private theorem polyE_add {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    polyE (fun y ↦ f y + g y) = fun y ↦ polyE f y + polyE g y := by
  funext x
  rw [polyE_real, deriv_fun_add ((contDiff_infty_iff_deriv.mp hf).1 x)
    ((contDiff_infty_iff_deriv.mp hg).1 x), mul_add]
  rfl

private theorem polyE_sub {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    polyE (fun y ↦ f y - g y) = fun y ↦ polyE f y - polyE g y := by
  funext x
  rw [polyE_real, deriv_fun_sub ((contDiff_infty_iff_deriv.mp hf).1 x)
    ((contDiff_infty_iff_deriv.mp hg).1 x), mul_sub]
  rfl

private theorem polyE_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    polyE (fun y ↦ f y * g y) = fun y ↦ polyE f y * g y + f y * polyE g y := by
  funext x
  rw [polyE_real, deriv_fun_mul ((contDiff_infty_iff_deriv.mp hf).1 x)
    ((contDiff_infty_iff_deriv.mp hg).1 x), polyE_real, polyE_real]
  ring

/-! ## One application of `polyP` -/

private def polyShift (b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - x * Real.cosh b) * f x + polyE f x

private theorem polyShift_smooth (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (polyShift b f) := by
  have he := polyE_smooth hf
  unfold polyShift
  fun_prop

private theorem polyE_shift (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    polyE (polyShift b f) x = -(x * Real.cosh b) * f x +
      (1 - x * Real.cosh b) * polyE f x + polyE (polyE f) x := by
  have h₀ := ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt
  have h₁ := ((contDiff_infty_iff_deriv.mp (polyE_smooth hf)).1 x).hasDerivAt
  have h := ((((hasDerivAt_id' x).mul_const (Real.cosh b)).const_sub 1).mul h₀).add h₁
  rw [polyE_real, show deriv (polyShift b f) x = _ from h.deriv]
  simp only [polyE_real]
  ring

private theorem polyE_cutTest (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    polyE (cutTest b f) = cutTest b (polyShift b f) := by
  funext x
  have hx := (hasDerivAt_id' x).ofReal_comp.const_mul ((Real.sinh b : ℂ) / 8)
  have he := ((hasDerivAt_id' x).neg.mul_const (Real.cosh b)).exp.ofReal_comp
  have hχ := ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt.ofReal_comp
  rw [polyE_complex, show deriv (cutTest b f) x = _ from ((hx.mul he).mul hχ).deriv]
  simp only [cutTest, polyShift, polyE_real, Pi.mul_apply, Pi.neg_apply, Complex.ofReal_mul,
    Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub]
  ring

/-- Real operator left after pulling the entire prefactor back out of `polyP`. -/
def polyStep (b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let z := x * Real.cosh b
  (x ^ 2 - z ^ 2 + 3 * z - 1) * f x + (2 * z - 2) * polyE f x - polyE (polyE f) x

theorem polyStep_smooth (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (polyStep b f) := by
  have h₁ := polyE_smooth hf
  have h₂ := polyE_smooth h₁
  unfold polyStep
  fun_prop

/-- No restriction on `b` or `x` is used in this identity of functions. -/
theorem polyP_cutTest (b : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    polyP (cutTest b χ) = cutTest b (polyStep b χ) := by
  funext x
  have h : x ^ 2 * χ x - polyShift b (polyShift b χ) x = polyStep b χ x := by
    rw [polyShift, polyE_shift b hχ, polyShift, polyStep]
    ring
  rw [polyP, polyE_cutTest b hχ, polyE_cutTest b (polyShift_smooth b hχ)]
  simp only [cutTest, ← h, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-! ## Squaring the variable-coefficient operator -/

private def polyQ (a d f : ℝ → ℝ) : ℝ → ℝ := fun x ↦
  a x * f x + d x * polyE f x - polyE (polyE f) x

/-- In particular both derivatives of the coefficients are retained. -/
private theorem polyQ_twice {a d f : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    polyQ a d (polyQ a d f) x =
      (a x ^ 2 + d x * polyE a x - polyE (polyE a) x) * f x +
      (2 * a x * d x + d x * polyE d x - 2 * polyE a x - polyE (polyE d) x) * polyE f x +
      (d x ^ 2 - 2 * a x - 2 * polyE d x) * polyE (polyE f) x -
      2 * d x * polyE (polyE (polyE f)) x + polyE (polyE (polyE (polyE f))) x := by
  have ha₁ := polyE_smooth ha
  have hd₁ := polyE_smooth hd
  have hf₁ := polyE_smooth hf
  have hf₂ := polyE_smooth hf₁
  have hf₃ := polyE_smooth hf₂
  delta polyQ
  simp (disch := fun_prop) only [polyE_sub, polyE_add, polyE_mul]
  ring

/-- `w = x² - (rx)²` and `z = rx` have Euler weights 2 and 1. -/
private def polyQuad (r u v c x : ℝ) : ℝ :=
  u * (x ^ 2 - (x * r) ^ 2) + v * (x * r) + c

private theorem polyQuad_smooth (r u v c : ℝ) : ContDiff ℝ ∞ (polyQuad r u v c) := by
  unfold polyQuad
  fun_prop

private theorem polyE_quad (r u v c : ℝ) :
    polyE (polyQuad r u v c) = polyQuad r (2 * u) v 0 := by
  funext x
  have h := hasDerivAt_id' x
  have hz := h.mul_const r
  have hw := (h.pow 2).sub (hz.pow 2)
  have hq := ((hw.const_mul u).add (hz.const_mul v)).add_const c
  rw [polyE_real, show deriv (polyQuad r u v c) x = _ from hq.deriv, polyQuad]
  ring

private theorem polyStep_eq (b : ℝ) : polyStep b =
    polyQ (polyQuad (Real.cosh b) 1 3 (-1)) (polyQuad (Real.cosh b) 0 2 (-2)) := by
  funext f x
  unfold polyStep polyQ polyQuad
  ring

/-- Explicit real polynomial in `z,w` and the Euler derivatives of the cutoff. -/
def polyExpansion (b : ℝ) (χ : ℝ → ℝ) (x : ℝ) : ℝ :=
  let z := x * Real.cosh b
  let w := x ^ 2 - z ^ 2
  (w ^ 2 + 10 * (z - 1) * w + 15 * z ^ 2 - 15 * z + 1) * χ x +
  (4 * (z - 2) * w + 16 * z ^ 2 - 28 * z + 4) * polyE χ x +
  (-2 * w + 4 * z ^ 2 - 18 * z + 6) * polyE (polyE χ) x +
  (4 - 4 * z) * polyE (polyE (polyE χ)) x + polyE (polyE (polyE (polyE χ))) x

theorem polyStep_twice (b : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (x : ℝ) :
    polyStep b (polyStep b χ) x = polyExpansion b χ x := by
  rw [polyStep_eq b, polyQ_twice (polyQuad_smooth _ _ _ _) (polyQuad_smooth _ _ _ _) hχ x]
  simp only [polyE_quad]
  unfold polyQuad polyExpansion
  ring

/-- The `dx` density.  Positivity is used only in cancelling the single `x`. -/
theorem polyP_polyP_cutTest_div (b : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {x : ℝ} (hx : 0 < x) :
    polyP (polyP (cutTest b χ)) x / (x : ℂ) =
      (Real.sinh b : ℂ) / 8 * (Real.exp (-x * Real.cosh b) : ℂ) * (polyExpansion b χ x : ℂ) := by
  rw [polyP_cutTest b hχ, polyP_cutTest b (polyStep_smooth b hχ), cutTest,
    polyStep_twice b hχ, div_eq_iff (Complex.ofReal_ne_zero.mpr hx.ne')]
  ring

/-- The same equality in iterate notation, with all five coefficients exposed. -/
theorem polyP_polyP_cutTest_div_explicit (b : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {x : ℝ} (hx : 0 < x) :
    let z := x * Real.cosh b
    let w := x ^ 2 - z ^ 2
    polyP (polyP (cutTest b χ)) x / (x : ℂ) =
      (Real.sinh b : ℂ) / 8 * (Real.exp (-x * Real.cosh b) : ℂ) *
        (((w ^ 2 + 10 * (z - 1) * w + 15 * z ^ 2 - 15 * z + 1) * χ x +
          (4 * (z - 2) * w + 16 * z ^ 2 - 28 * z + 4) * polyE χ x +
          (-2 * w + 4 * z ^ 2 - 18 * z + 6) * ((polyE (F := ℝ))^[2] χ) x +
          (4 - 4 * z) * ((polyE (F := ℝ))^[3] χ) x + ((polyE (F := ℝ))^[4] χ) x : ℝ) : ℂ) :=
  polyP_polyP_cutTest_div b hχ hx

#print axioms polyP_polyP_cutTest_div_explicit

end GoldbachBelowTwo.Hydra051.EKLimit
