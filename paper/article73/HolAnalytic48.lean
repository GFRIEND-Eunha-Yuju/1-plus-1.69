import GoldbachBelowTwo.External.V7Port.Spectral.Automorphic

/-! Holomorphy of the V7Port finite Hecke operator on the upper half-plane.
This supplies only `CuspForm.holo'`, independently of invariance and cusp vanishing. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open GoldbachBelowTwo.V7Port.Spectral UpperHalfPlane
open scoped UpperHalfPlane Manifold MatrixGroups

namespace GoldbachBelowTwo.Hydra051.HolAnalytic48

/-- The positive branch acts by a positive-determinant matrix; the other branch is `id`. -/
theorem affineMap_mdifferentiable (a b d : ℕ) : MDiff (affineMap a b d) := by
  by_cases h : 0 < a ∧ 0 < d
  · let g : Matrix (Fin 2) (Fin 2) ℝ := !![(a : ℝ), (b : ℝ); 0, (d : ℝ)]
    have hg : 0 < g.det := by
      simp [g, Matrix.det_fin_two, h.1, h.2]
    let u := Matrix.GeneralLinearGroup.mkOfDetNeZero g hg.ne'
    have hu : 0 < u.det.val := hg
    have he : affineMap a b d = fun z ↦ u • z := by
      funext z
      apply UpperHalfPlane.ext
      rw [coe_smul_of_det_pos hu]
      simp [affineMap, h, num, denom, u, Matrix.GeneralLinearGroup.mkOfDetNeZero, g]
    rw [he]
    exact UpperHalfPlane.mdifferentiable_smul hu
  · have he : affineMap a b d = id := by
      funext z
      simp [affineMap, h]
    rw [he]
    exact mdifferentiable_id

private theorem mdiff_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, MDiff (f i)) : MDiff (fun z ↦ ∑ i ∈ s, f i z) := by
  have he : (fun z ↦ ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by
    funext z
    rw [Finset.sum_apply]
  rw [he]
  exact MDifferentiable.sum hf

/-- Both normalizing factors are constant in `z`. No arithmetic restrictions are needed. -/
theorem heckeOp_mdifferentiable (k : ℤ) (q n : ℕ) {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (heckeOp k q n f) := by
  unfold heckeOp
  refine .mul mdifferentiable_const ?_
  refine mdiff_sum _ _ ?_
  intro a _
  refine mdiff_sum _ _ ?_
  intro b _
  refine .mul mdifferentiable_const ?_
  exact hf.comp (affineMap_mdifferentiable a b (n / a))

/-- The `holo'` field for the function underlying the proposed Hecke image. -/
theorem heckeOp_holo {q : ℕ} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsHoloCuspForm q k f) (n : ℕ) : MDiff (heckeOp k q n f) := by
  obtain ⟨F, rfl⟩ := hf
  exact heckeOp_mdifferentiable k q n (CuspFormClass.holo F)

/-- The same conclusion in ordinary complex coordinates, on the open upper half-plane. -/
theorem heckeOp_differentiableOn {q : ℕ} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsHoloCuspForm q k f) (n : ℕ) :
    DifferentiableOn ℂ (heckeOp k q n f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
  UpperHalfPlane.mdifferentiable_iff.mp (heckeOp_holo hf n)

#check heckeOp_mdifferentiable
#check heckeOp_holo
#check heckeOp_differentiableOn
#print axioms heckeOp_mdifferentiable
#print axioms heckeOp_holo
#print axioms heckeOp_differentiableOn

end GoldbachBelowTwo.Hydra051.HolAnalytic48
