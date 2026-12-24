import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section
open scoped Classical ComplexConjugate
namespace GoldbachBelowTwo.Hydra051.Independent
namespace R15
namespace L01

open scoped Matrix

variable {ι : Type*} [Fintype ι]

-- The conjugate is on the second column, so the matrix entry has reversed indices.
private theorem adjoint_mul_entry (A : ι → ι → ℂ) (i j : ι) :
    ((Matrix.of A)ᴴ * Matrix.of A) j i = ∑ k, A k i * conj (A k j) := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm (conj (A k j)) (A k i)

/-- For a finite square matrix, orthonormal rows give orthonormal columns. -/
theorem columns_of_rows (A : ι → ι → ℂ)
    (h : ∀ i j, ∑ k, A i k * conj (A j k) = if i = j then 1 else 0) :
    ∀ i j, ∑ k, A k i * conj (A k j) = if i = j then 1 else 0 := by
  have hrows : Matrix.of A * (Matrix.of A)ᴴ = 1 := by
    apply Matrix.ext
    intro i j
    exact h i j
  intro i j
  rw [← adjoint_mul_entry, mul_eq_one_comm.mp hrows, Matrix.one_apply, @eq_comm ι j i]

private theorem ofReal_energy (x : ι → ℂ) :
    ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ x := by
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((‖x i‖ ^ 2 : ℝ) : ℂ) = conj (x i) * x i
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]

/-- A finite complex matrix with orthonormal columns preserves the sum of squares. -/
theorem energy (A : ι → ι → ℂ) (x : ι → ℂ)
    (h : ∀ i j, ∑ k, A k i * conj (A k j) = if i = j then 1 else 0) :
    ∑ i, ‖∑ j, A i j * x j‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have hcols : (Matrix.of A)ᴴ * Matrix.of A = 1 := by
    apply Matrix.ext
    intro i j
    rw [adjoint_mul_entry, h, Matrix.one_apply, @eq_comm ι j i]
  change ∑ i, ‖(Matrix.of A *ᵥ x) i‖ ^ 2 = _
  apply Complex.ofReal_injective
  rw [ofReal_energy, ofReal_energy, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hcols, Matrix.one_mulVec]

#print axioms columns_of_rows
#print axioms energy

end L01
end R15
end GoldbachBelowTwo.Hydra051.Independent
