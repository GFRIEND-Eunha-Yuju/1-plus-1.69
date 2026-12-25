import GoldbachBelowTwo.External.V7Port.Spectral.Automorphic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open UpperHalfPlane
open scoped UpperHalfPlane
open GoldbachBelowTwo.V7Port.Spectral

namespace MaaSmooth48

/-- The pullback is smooth on the open upper half-plane, regardless of the
extension chosen by `ofComplex` elsewhere. Degenerate maps are the identity. -/
theorem affine_smooth {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (↑ₕ f) {z : ℂ | 0 < z.im}) (a b d : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (↑ₕ (fun w => f (affineMap a b d w))) {z : ℂ | 0 < z.im} := by
  by_cases h : 0 < a ∧ 0 < d
  · let A : ℂ → ℂ := fun z => ((a : ℂ) * z + (b : ℂ)) / (d : ℂ)
    have hA : ContDiff ℝ (⊤ : ℕ∞) A := by
      unfold A
      fun_prop
    have hpos {z : ℂ} (hz : 0 < z.im) : 0 < (A z).im := by
      have ht : 0 < (affineMap a b d ⟨z, hz⟩ : ℂ).im := (affineMap a b d ⟨z, hz⟩).im_pos
      simpa only [affineMap, dite_eq_left h, A] using ht
    refine (hf.comp hA.contDiffOn (fun _ hz => hpos hz)).congr ?_
    intro z hz
    change 0 < z.im at hz
    change f (affineMap a b d (ofComplex z)) = f (ofComplex (A z))
    rw [ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos (hpos hz), affineMap, dite_eq_left h]
  · simpa only [affineMap, dite_eq_right h] using hf

/-- The level, weight and index are independent of the input regularity.
Both sums are finite, including when the index is zero. -/
theorem hecke_smooth_of_smooth {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (↑ₕ f) {z : ℂ | 0 < z.im}) (k : ℤ) (M n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (↑ₕ (heckeOp k M n f)) {z : ℂ | 0 < z.im} := by
  simp only [Function.comp_def, heckeOp]
  refine contDiffOn_const.mul ?_
  refine ContDiffOn.sum (fun a _ => ?_)
  refine ContDiffOn.sum (fun b _ => ?_)
  exact contDiffOn_const.mul (affine_smooth hf a b (n / a))

/-- Direct witness for the `smooth` field at the original level. -/
theorem hecke_smooth {q : ℕ} {κ : ℂ} {f : ℍ → ℂ}
    (hf : IsMaassCuspForm q κ f) (k : ℤ) (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (↑ₕ (heckeOp k q n f)) {z : ℂ | 0 < z.im} :=
  hecke_smooth_of_smooth hf.smooth k q n

#check hecke_smooth_of_smooth
#check hecke_smooth
#print axioms hecke_smooth_of_smooth
#print axioms hecke_smooth

end MaaSmooth48
end
