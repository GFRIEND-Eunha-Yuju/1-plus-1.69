import GoldbachBelowTwo.External.V7Port.Spectral.Automorphic

/-! Real affine pullbacks for the actual V7Port weight-zero Laplacian.
An invertible dilation and a translation act on the total iterated derivative
without a global smoothness hypothesis. The chart extension `↑ₕ` is compared
only on the open upper half-plane; its values off the chart need not agree.

251 / Avicenna, 2026-12-17 15:04 Asia/Shanghai. Lean 4.36.0 on .3:
`bash evidence25/run25.sh MaaLaplace48 maalaplace48.2`.
This proves the eigen field term by term, not closure under finite sums. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane Topology
open UpperHalfPlane GoldbachBelowTwo.V7Port.Spectral

namespace GoldbachBelowTwo.Hydra051.MaaLaplace48

/-- Every real derivative slot contributes one factor of `c`. -/
theorem iteratedFDeriv_affine (F : ℂ → ℂ) {c : ℝ} (hc : c ≠ 0) (r z : ℂ)
    (n : ℕ) (v : Fin n → ℂ) :
    iteratedFDeriv ℝ n (fun w : ℂ ↦ F (c • w + r)) z v =
      c ^ n • iteratedFDeriv ℝ n F (c • z + r) v := by
  let L : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have h := L.iteratedFDerivWithin_comp_right (fun w : ℂ ↦ F (w + r))
    uniqueDiffOn_univ (x := z) (Set.mem_univ _) n
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDeriv_comp_add_right] at h
  change iteratedFDeriv ℝ n ((fun w : ℂ ↦ F (w + r)) ∘ L) z v = _
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ n F (c • z + r) (fun i ↦ c • v i) = _
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n F (c • z + r)).map_smul_univ (fun _ ↦ c) v

/-- The two derivative factors are precisely the height correction, since `r` is real. -/
theorem laplacian_affine (F : ℂ → ℂ) {c : ℝ} (hc : c ≠ 0) (r : ℝ) (z : ℂ) :
    laplacian (fun w : ℂ ↦ F (c • w + (r : ℂ))) z =
      laplacian F (c • z + (r : ℂ)) := by
  have him : (c • z + (r : ℂ)).im = c * z.im := by simp [Complex.real_smul]
  unfold laplacian
  rw [iteratedFDeriv_affine F hc, iteratedFDeriv_affine F hc, him]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_mul]
  ring

/-- The actual `affineMap` has the displayed real coefficients on its positive branch. -/
theorem coe_affineMap {a d : ℕ} (b : ℕ) (h : 0 < a ∧ 0 < d) (w : ℍ) :
    (affineMap a b d w : ℂ) = ((a : ℝ) / d) • (w : ℂ) + (((b : ℝ) / d : ℝ) : ℂ) := by
  rw [affineMap, dite_eq_left h]
  change ((a : ℂ) * (w : ℂ) + b) / d = _
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

/-- No relation at or below the real axis is asserted or used. -/
theorem affineMap_germ (f : ℍ → ℂ) {a d : ℕ} (b : ℕ) (h : 0 < a ∧ 0 < d)
    {z : ℂ} (hz : 0 < z.im) :
    (↑ₕ (fun w ↦ f (affineMap a b d w))) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ (↑ₕ f) (((a : ℝ) / d) • w + (((b : ℝ) / d : ℝ) : ℂ))) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  rw [comp_ofComplex_of_im_pos _ w hw, ← comp_ofComplex f (affineMap a b d ⟨w, hw⟩),
    coe_affineMap b h]

/-- Equivariance on the chart, including the identity branch `a = 0 ∨ d = 0`. -/
theorem laplacian_affineMap (f : ℍ → ℂ) (a b d : ℕ) {z : ℂ} (hz : 0 < z.im) :
    laplacian (↑ₕ (fun w ↦ f (affineMap a b d w))) z =
      laplacian (↑ₕ f) (affineMap a b d ⟨z, hz⟩ : ℂ) := by
  by_cases h : 0 < a ∧ 0 < d
  · have hc : (a : ℝ) / d ≠ 0 := by
      obtain ⟨ha, hd⟩ := h
      positivity
    have hD := ((affineMap_germ f b h hz).iteratedFDeriv ℝ 2).eq_of_nhds
    rw [coe_affineMap b h, ← laplacian_affine (↑ₕ f) hc ((b : ℝ) / d) z]
    unfold laplacian
    rw [hD]
  · simp only [affineMap, dite_eq_right h]

/-- The eigen-equation alone suffices, with no restriction on the eigenvalue. -/
theorem affine_eigen {f : ℍ → ℂ} {μ : ℂ}
    (he : ∀ z : ℂ, 0 < z.im → laplacian (↑ₕ f) z = μ * (↑ₕ f) z) (a b d : ℕ)
    (z : ℂ) (hz : 0 < z.im) :
    laplacian (↑ₕ (fun w ↦ f (affineMap a b d w))) z =
      μ * (↑ₕ (fun w ↦ f (affineMap a b d w))) z := by
  rw [laplacian_affineMap f a b d hz, he _ (affineMap a b d ⟨z, hz⟩).im_pos,
    comp_ofComplex, comp_ofComplex_of_im_pos _ z hz]

/-- Directly in the shape of the `IsMaassCuspForm.eigen` field for a single Hecke summand.
No claim is made about invariance or cuspidality of an individual summand. -/
theorem eigen {M : ℕ} {κ : ℂ} {f : ℍ → ℂ} (hf : IsMaassCuspForm M κ f) (a b d : ℕ) :
    ∀ z : ℂ, 0 < z.im → laplacian (↑ₕ (fun w ↦ f (affineMap a b d w))) z =
      (1 / 4 + κ ^ 2) * (↑ₕ (fun w ↦ f (affineMap a b d w))) z :=
  affine_eigen hf.eigen a b d

#check laplacian_affineMap
#check eigen
#print axioms iteratedFDeriv_affine
#print axioms laplacian_affine
#print axioms coe_affineMap
#print axioms affineMap_germ
#print axioms laplacian_affineMap
#print axioms affine_eigen
#print axioms eigen
end GoldbachBelowTwo.Hydra051.MaaLaplace48
