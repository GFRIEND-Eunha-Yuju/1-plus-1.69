import RaySum051
import RayConstant051

/-! Two rays, R.2.  Derive `RaySum.Inversion` by differentiating a genuine
upper-half-plane action along a real horizontal line.  The automorphic
function is only real differentiable; no complex derivative of it is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section
open scoped UpperHalfPlane MatrixGroups ContDiff
open GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.FoldPairs.RaySum
open Calibration Calibration.Split Calibration.GammaRay

variable {q : ℕ} {t : ℝ} {w X : ℍ → ℂ}

/-- The lower unipotent at the original level, in the spectral API. -/
def rayGamma (q : ℕ) : SL2R :=
  ⟨!![1, 0; (q : ℝ), 1], by simp [Matrix.det_fin_two]⟩

theorem rayGamma_mem (q : ℕ) : InGamma0 q (rayGamma q) := by
  refine ⟨!![1, 0; (q : ℤ), 1], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [rayGamma, ent]
  · simp

theorem rayGamma_moves (hq : 0 < q) : ent (rayGamma q) 1 0 ≠ 0 := by
  change (q : ℝ) ≠ 0
  exact_mod_cast hq.ne'

theorem rayGamma_apply (q : ℕ) (z : ℍ) :
    (↑(rayGamma q • z) : ℂ) = (z : ℂ) / (q * (z : ℂ) + 1) := by
  simpa [rayGamma] using
    UpperHalfPlane.coe_specialLinearGroup_apply (R := ℝ) (rayGamma q) z

/-- Identify the spectral real action with the integral matrix used by the
`IsMaassCuspForm.invariant` field. -/
theorem rayGamma_eq_rayMatrix (q : ℕ) (z : ℍ) : rayGamma q • z = rayMatrix q • z := by
  apply UpperHalfPlane.ext
  rw [rayGamma_apply, UpperHalfPlane.coe_specialLinearGroup_apply (R := ℤ)]
  simp [rayMatrix]

theorem line_complex (hq : 0 < q) (ε : ℝ) (ht : 0 < t) :
    (line hq ε t ht : ℂ) = ((ε : ℂ) + t * Complex.I) / q := by
  change (⟨ε / q, t / q⟩ : ℂ) = _
  rw [Complex.mk_eq_add_mul_I, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

theorem line_denom (hq : 0 < q) (ht : 0 < t) :
    (q : ℂ) * (line hq (-1) t ht : ℂ) + 1 = (t : ℂ) * Complex.I := by
  rw [line_complex, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne' : (q : ℂ) ≠ 0)]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]
  ring

/-- The full point identity, not just the equality of heights. -/
theorem rayGamma_line (hq : 0 < q) (ht : 0 < t) :
    rayGamma q • line hq (-1) t ht = line hq 1 t⁻¹ (inv_pos.mpr ht) := by
  have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  apply UpperHalfPlane.ext
  rw [rayGamma_apply, line_denom, div_eq_iff (mul_ne_zero hn Complex.I_ne_zero),
    line_complex, line_complex, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_inv,
    div_mul_eq_mul_div, add_mul, one_mul, mul_mul_mul_comm, inv_mul_cancel₀ hn,
    one_mul, Complex.I_mul_I, add_comm]

/-- Horizontal displacement in chart units (not divided by the level). -/
def xShift (z : ℍ) (x : ℝ) : ℍ :=
  ⟨(z : ℂ) + (x : ℂ), by simpa using z.im_pos⟩

theorem xShift_zero (z : ℍ) : xShift z 0 = z := by
  apply UpperHalfPlane.ext
  change (z : ℂ) + ((0 : ℝ) : ℂ) = z
  simp

theorem xShift_hasDerivAt (z : ℍ) :
    HasDerivAt (fun x : ℝ ↦ (xShift z x : ℂ)) 1 0 := by
  change HasDerivAt (fun x : ℝ ↦ (z : ℂ) + (x : ℂ)) 1 0
  simpa only [Complex.ofReal_one] using
    (hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_add (z : ℂ)

/-- Differentiate the actual quotient along the horizontal path. The real
scalar on the right rules out a vertical component of its velocity. -/
theorem rayGamma_tangent (hq : 0 < q) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ (↑(rayGamma q • xShift (line hq (-1) t ht) x) : ℂ))
      ((-(t ^ 2)⁻¹ : ℝ) • (1 : ℂ)) 0 := by
  let z := line hq (-1) t ht
  have hd := xShift_hasDerivAt z
  have hn : (q : ℂ) * (xShift z 0 : ℂ) + 1 ≠ 0 := by
    rw [xShift_zero, line_denom hq ht]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  have h := hd.div ((hd.const_mul (q : ℂ)).add_const 1) hn
  have num : (1 : ℂ) * (q * (z : ℂ) + 1) - (z : ℂ) * (q * 1) = 1 := by ring
  rw [xShift_zero, num, line_denom hq ht, mul_pow, Complex.I_sq, mul_neg_one,
    one_div, inv_neg] at h
  simp only [rayGamma_apply, Complex.real_smul, mul_one, Complex.ofReal_neg,
    Complex.ofReal_inv, Complex.ofReal_pow]
  exact h

/-- Unnormalised horizontal partial of a possibly nonholomorphic function. -/
def dx (w : ℍ → ℂ) (z : ℍ) : ℂ := fderiv ℝ (↑ₕ w) (z : ℂ) 1

/-- Chain rule in the real normed spaces. Only the value of the differential
at the point of contact is used; `ofComplex` is evaluated inside `ℍ`. -/
theorem dx_curve {φ : ℝ → ℍ} {a : ℝ}
    (hw : DifferentiableAt ℝ (↑ₕ w) (φ 0 : ℂ))
    (hφ : HasDerivAt (fun x ↦ (φ x : ℂ)) (a • (1 : ℂ)) 0) :
    HasDerivAt (fun x ↦ w (φ x)) (a • dx w (φ 0)) 0 := by
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply, map_smul, dx] using
    hw.hasFDerivAt.comp_hasDerivAt 0 hφ

theorem dx_hasDerivAt {z : ℍ} (hw : DifferentiableAt ℝ (↑ₕ w) (z : ℂ)) :
    HasDerivAt (fun x : ℝ ↦ w (xShift z x)) (dx w z) 0 := by
  have h := dx_curve (w := w) (φ := xShift z) (a := 1)
    (by rw [xShift_zero]; exact hw) (by rw [one_smul]; exact xShift_hasDerivAt z)
  simpa only [one_smul, xShift_zero] using h

/-- Identification with the actual chart coordinate used for horizontal
Fourier coefficients, at abscissa `x` rather than displacement zero. -/
theorem dx_hpt {x y : ℝ} {hy : 0 < y}
    (hw : DifferentiableAt ℝ (↑ₕ w) (hpt x y hy : ℂ)) :
    HasDerivAt (fun u : ℝ ↦ w (hpt u y hy)) (dx w (hpt x y hy)) x := by
  have hv : HasDerivAt (fun u : ℝ ↦ (hpt u y hy : ℂ)) 1 x := by
    have he : (fun u : ℝ ↦ (hpt u y hy : ℂ)) =
        fun u : ℝ ↦ (u : ℂ) + (y : ℂ) * Complex.I := by
      funext u
      apply Complex.ext <;> simp [hpt]
    rw [he]
    simpa only [Complex.ofReal_one] using
      (hasDerivAt_id' x).ofReal_comp.add_const ((y : ℂ) * Complex.I)
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply, dx] using
    hw.hasFDerivAt.comp_hasDerivAt x hv

/-- Only differentiability at the *image* is required here.  Automorphy is
used along the full horizontal displacement, not just on the two rays. -/
theorem dx_pullback (hq : 0 < q) (ht : 0 < t)
    (inv : ∀ v : ℍ, w (rayGamma q • v) = w v)
    (hw : DifferentiableAt ℝ (↑ₕ w) (line hq 1 t⁻¹ (inv_pos.mpr ht) : ℂ)) :
    HasDerivAt (fun x : ℝ ↦ w (xShift (line hq (-1) t ht) x))
      ((-(t ^ 2)⁻¹ : ℝ) • dx w (line hq 1 t⁻¹ (inv_pos.mpr ht))) 0 := by
  have h := dx_curve (w := w) (φ := fun x ↦ rayGamma q • xShift (line hq (-1) t ht) x)
    (a := -(t ^ 2)⁻¹) (by rw [xShift_zero, rayGamma_line]; exact hw) (rayGamma_tangent hq ht)
  simpa only [inv, xShift_zero, rayGamma_line] using h

/-- A supplied `X` may be identified by ordinary one-variable derivatives on
just the two rays. Only the positive ray needs a real Fréchet differential. -/
theorem inversion_of_partials (hq : 0 < q) (inv : ∀ v : ℍ, w (rayGamma q • v) = w v)
    (hw : ∀ u (hu : 0 < u), DifferentiableAt ℝ (↑ₕ w) (line hq 1 u hu : ℂ))
    (hp : ∀ u (hu : 0 < u), HasDerivAt (fun x : ℝ ↦ w (xShift (line hq 1 u hu) x))
      (X (line hq 1 u hu)) 0)
    (hm : ∀ u (hu : 0 < u), HasDerivAt (fun x : ℝ ↦ w (xShift (line hq (-1) u hu) x))
      (X (line hq (-1) u hu)) 0) : Inversion hq w X := by
  intro t ht
  have hi := inv_pos.mpr ht
  constructor
  · rw [← rayGamma_line hq ht, inv]
  · have he := (hm t ht).unique (dx_pullback hq ht inv (hw _ hi))
    have he' := (dx_hasDerivAt (hw _ hi)).unique (hp _ hi)
    rw [he, he', Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_pow]
    have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp

/-- The original `RaySum` proposition, with a concrete `X` and one matrix. -/
theorem inversion_of_mobius (hq : 0 < q) (inv : ∀ v : ℍ, w (rayGamma q • v) = w v)
    (hw : ∀ z : ℍ, DifferentiableAt ℝ (↑ₕ w) (z : ℂ)) : Inversion hq w (dx w) :=
  inversion_of_partials hq inv (fun _ _ ↦ hw _) (fun _ _ ↦ dx_hasDerivAt (hw _))
    (fun _ _ ↦ dx_hasDerivAt (hw _))

/-- Smoothness on the open upper half-plane suffices; nothing is required at
or below the boundary of the chart. -/
theorem diff_of_smooth (hw : ContDiffOn ℝ ∞ (↑ₕ w) UpperHalfPlane.upperHalfPlaneSet)
    (z : ℍ) : DifferentiableAt ℝ (↑ₕ w) (z : ℂ) :=
  (hw.differentiableOn (by simp)).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

theorem inversion_of_gamma0 (hq : 0 < q)
    (inv : ∀ g : SL2R, InGamma0 q g → ∀ z : ℍ, w (g • z) = w z)
    (hw : ContDiffOn ℝ ∞ (↑ₕ w) UpperHalfPlane.upperHalfPlaneSet) : Inversion hq w (dx w) :=
  inversion_of_mobius hq (inv _ (rayGamma_mem q)) (diff_of_smooth hw)

/-- Also works on a smooth noncuspidal row with integer Gamma-zero invariance. -/
theorem inversion_of_integral (hq : 0 < q)
    (inv : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, w (γ • z) = w z)
    (hw : ContDiffOn ℝ ∞ (↑ₕ w) UpperHalfPlane.upperHalfPlaneSet) : Inversion hq w (dx w) := by
  refine inversion_of_mobius hq ?_ (diff_of_smooth hw)
  intro z
  rw [rayGamma_eq_rayMatrix, inv _ (rayMatrix_mem q)]

/-- No condition on the spectral parameter: only two fields are used. -/
theorem inversion_of_maass (hq : 0 < q) {κ : ℂ} (hf : IsMaassCuspForm q κ w) :
    Inversion hq w (dx w) :=
  inversion_of_integral hq hf.invariant hf.smooth

/-- Equation (R1) on both rays with the exact existing normalization `σ t / (i q)`.
No restriction on σ is needed for reflection; `σ² = 1` is used only later. -/
theorem Inversion.both_rays {hq : 0 < q} (h : Inversion hq w X) (σ : ℝ)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (ht : 0 < t) :
    along hq ε w t = along hq (-ε) w t⁻¹ ∧
    normal q σ (along hq ε X) t = -normal q σ (along hq (-ε) X) t⁻¹ := by
  have hr := h.reflection σ 0 0 0 0
  have hi := inv_pos.mpr ht
  rcases hε with rfl | rfl
  · refine ⟨?_, hr.2 t ht⟩
    simp only [along, dite_eq_left ht, dite_eq_left hi]
    simpa only [inv_inv] using (h _ hi).1.symm
  · rw [neg_neg]
    refine ⟨?_, hr.symm.2 t ht⟩
    simpa only [along, dite_eq_left ht, dite_eq_left hi] using (h t ht).1

section Consumer
variable {σ : ℝ} {c : ℕ → ℂ} {k : ℝ → ℂ} {α β p r s : ℂ} {hq : 0 < q}

/-- No independent inversion or normalized reflection hypothesis. -/
theorem Chart.rayData_of_mobius (h : Chart σ c k α β p r w)
    (inv : ∀ v : ℍ, w (rayGamma q • v) = w v)
    (hw : ∀ z : ℍ, DifferentiableAt ℝ (↑ₕ w) (z : ℂ))
    (hσ : σ ^ 2 = 1) (hp : Horizontal hq 1 σ c k (dx w))
    (hm : Horizontal hq (-1) σ c k (dx w)) (hk : RadialTail k α β)
    (hs : LSeriesSummable (a q 1 σ c) s) : FoldPairs.rayData (fun i ↦ c (i+1)) α β :=
  h.rayData hσ hp hm (inversion_of_mobius hq inv hw) hk hs

/-- The same level invariance supplies both the moving matrix and the final
`oneSided` field, with neither a parity assumption nor a second chart. -/
theorem Chart.oneSided_of_gamma0 (h : Chart σ c k α β p r w)
    (inv : ∀ g : SL2R, InGamma0 q g → ∀ z : ℍ, w (g • z) = w z)
    (hw : ContDiffOn ℝ ∞ (↑ₕ w) UpperHalfPlane.upperHalfPlaneSet)
    (hσ : σ ^ 2 = 1) (hp : Horizontal hq 1 σ c k (dx w))
    (hm : Horizontal hq (-1) σ c k (dx w)) (hk : RadialTail k α β)
    (hs : LSeriesSummable (a q 1 σ c) s) (ha : 0 < α.re) (hb : 0 < β.re) :
    FoldPairs.oneSided q w :=
  h.oneSided hσ hp hm (inversion_of_gamma0 hq inv hw) hk hs ha hb inv

end Consumer
end GoldbachBelowTwo.Hydra051.FoldPairs.RaySum
