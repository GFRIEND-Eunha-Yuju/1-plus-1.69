import RayInvert051
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Horizontal differentiation of a chart, for arbitrary real frequency sign

Absolute summability with one frequency weight at a single point controls the
whole horizontal line through it. Only identification with `dx` uses the real
Fréchet differentiability of the lifted function on the upper half-plane.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped UpperHalfPlane
namespace GoldbachBelowTwo.Hydra051.FoldPairs.RaySum

variable {q : ℕ} {σ : ℝ} {c : ℕ → ℂ} {k : ℝ → ℂ} {α β p r : ℂ} {w : ℍ → ℂ}

private theorem shift_im (z : ℍ) (x : ℝ) : (xShift z x).im = z.im := by
  change ((z : ℂ) + (x : ℂ)).im = z.im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]
  rfl

private theorem shift_re (z : ℍ) (x : ℝ) : (xShift z x).re = z.re + x := by
  change ((z : ℂ) + (x : ℂ)).re = z.re + x
  rw [Complex.add_re, Complex.ofReal_re]
  rfl

/-- The phase has modulus one at every abscissa, including for negative `σ`. -/
theorem norm_chartKernel (σ : ℝ) (k : ℝ → ℂ) (z : ℍ) (n : ℕ) :
    ‖chartKernel σ k z n‖ = ‖(Real.sqrt z.im : ℂ) * k (2 * Real.pi * n * z.im)‖ := by
  rw [chartKernel, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- A displacement in the real chart coordinate has velocity one, not `1/q`. -/
private theorem horizontal_term (σ : ℝ) (c : ℕ → ℂ) (k : ℝ → ℂ) (z : ℍ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c n * chartKernel σ k (xShift z u) n)
      ((2 * Real.pi * Complex.I * σ * (n : ℂ)) * (c n * chartKernel σ k (xShift z x) n)) x := by
  have ha := ((((hasDerivAt_id' x).const_add z.re).const_mul (σ * n)).const_mul
    (2 * Real.pi)).ofReal_comp
  have he := ((ha.mul_const Complex.I).cexp.const_mul
    ((Real.sqrt z.im : ℂ) * k (2 * Real.pi * n * z.im))).const_mul (c n)
  simp only [chartKernel, shift_im, shift_re]
  convert he using 1
  push_cast
  ring

/-- The weighted bound at `z` suffices for a genuine sum of derivatives and a
one-dimensional derivative of `w` there. No ambient differentiability is needed. -/
theorem Chart.horizontal_sum (h : Chart σ c k α β p r w) (z : ℍ)
    (hs : Summable fun i : ℕ ↦ ‖((i+1 : ℕ) : ℂ) * (c (i+1) * chartKernel σ k z (i+1))‖) :
    ∃ D : ℂ, HasSum (fun i : ℕ ↦ (2 * Real.pi * Complex.I * σ * ((i+1 : ℕ) : ℂ)) *
      (c (i+1) * chartKernel σ k z (i+1))) D ∧
      HasDerivAt (fun x : ℝ ↦ w (xShift z x)) D 0 := by
  let d : ℂ := 2 * Real.pi * Complex.I * σ
  let f (i : ℕ) (x : ℝ) := c (i+1) * chartKernel σ k (xShift z x) (i+1)
  let g (i : ℕ) (x : ℝ) := d * ((i+1 : ℕ) : ℂ) * f i x
  let B (i : ℕ) := ‖d‖ * ‖((i+1 : ℕ) : ℂ) * (c (i+1) * chartKernel σ k z (i+1))‖
  have hB : Summable B := hs.mul_left ‖d‖
  have hd (i : ℕ) (x : ℝ) : HasDerivAt (f i) (g i x) x := horizontal_term σ c k z (i+1) x
  have hb (i : ℕ) (x : ℝ) : ‖g i x‖ ≤ B i := by
    simp only [g, f, B, norm_mul, norm_chartKernel, shift_im, mul_assoc, le_refl]
  have h0 : Summable fun i ↦ f i 0 := by
    simpa only [f, xShift_zero] using (h z).summable
  have ht := hasDerivAt_tsum hB hd hb h0 0
  have he : (fun x : ℝ ↦ ∑' i, f i x) = (fun x ↦ w (xShift z x) - dc α β p r z.im) := by
    funext x
    simpa only [f, shift_im] using (h (xShift z x)).tsum_eq
  refine ⟨∑' i, g i 0, ?_, ?_⟩
  · have hg : Summable fun i ↦ g i 0 := Summable.of_norm_bounded hB fun i ↦ hb i 0
    exact hg.hasSum.congr_fun fun i ↦ by simp only [g, d, f, xShift_zero]
  · rw [he] at ht
    simpa only [sub_add_cancel] using ht.add_const (dc α β p r z.im)

/-- Pointwise identification with the differential on the actual ray. Only its
points of contact need ambient real differentiability and weighted summability. -/
theorem Chart.horizontal_of_ray (h : Chart σ c k α β p r w) (hq : 0 < q) (ε : ℝ)
    (hw : ∀ t (ht : 0 < t), DifferentiableAt ℝ (↑ₕ w) (line hq ε t ht : ℂ))
    (hs : ∀ t (ht : 0 < t), Summable fun i : ℕ ↦
      ‖((i+1 : ℕ) : ℂ) * (c (i+1) * chartKernel σ k (line hq ε t ht) (i+1))‖) :
    Horizontal hq ε σ c k (dx w) := by
  intro t ht
  obtain ⟨D, hD, hd⟩ := h.horizontal_sum (line hq ε t ht) (hs t ht)
  rw [← hd.unique (dx_hasDerivAt (hw t ht))]
  exact hD

/-- All rays, with the ambient differentiability hypothesis already used for inversion.
The zero term of the input series is harmless; the chart starts at frequency one. -/
theorem Chart.horizontal (h : Chart σ c k α β p r w) (hq : 0 < q) (ε : ℝ)
    (hw : ∀ z : ℍ, DifferentiableAt ℝ (↑ₕ w) (z : ℂ))
    (hs : ∀ z : ℍ, Summable fun n : ℕ ↦ ‖(n : ℂ) * (c n * chartKernel σ k z n)‖) :
    Horizontal hq ε σ c k (dx w) := by
  apply h.horizontal_of_ray hq ε (fun _ _ ↦ hw _)
  intro t ht
  exact (hs (line hq ε t ht)).comp_injective Nat.succ_injective

/-- Height-only input, with neither the unit phase nor the fixed square root of the height. -/
theorem Chart.horizontal_of_radial (h : Chart σ c k α β p r w) (hq : 0 < q) (ε : ℝ)
    (hw : ∀ z : ℍ, DifferentiableAt ℝ (↑ₕ w) (z : ℂ))
    (hs : ∀ y : ℝ, 0 < y → Summable fun n : ℕ ↦
      ‖(n : ℂ) * c n * k (2 * Real.pi * n * y)‖) :
    Horizontal hq ε σ c k (dx w) := by
  apply h.horizontal hq ε hw
  intro z
  refine ((hs z.im z.im_pos).mul_left ‖(Real.sqrt z.im : ℂ)‖).congr fun n ↦ ?_
  simp only [norm_mul, norm_chartKernel]
  ring

#check Chart.horizontal
#check Chart.horizontal_of_radial
#print axioms norm_chartKernel
#print axioms Chart.horizontal_sum
#print axioms Chart.horizontal_of_ray
#print axioms Chart.horizontal
#print axioms Chart.horizontal_of_radial

end GoldbachBelowTwo.Hydra051.FoldPairs.RaySum
