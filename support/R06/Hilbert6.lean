import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open Set Topology
namespace GoldbachBelowTwo.Hydra051.Independent.R6

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A vector in the closed span supported on a finite set of rows satisfies
Parseval on that set. No enumerated basis of the ambient space is needed. -/
theorem finite_energy {v : ℕ → E} {u : E}
    (gram : ∀ i j, inner ℂ (v i) (v j) = if i = j then 1 else 0)
    (dense : u ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure)
    (J : Finset ℕ) (off : ∀ i ∉ J, inner ℂ (v i) u = 0) :
    HasSum (fun i => inner ℂ (v i) u * inner ℂ u (v i)) (inner ℂ u u) := by
  let w : E := ∑ i ∈ J, inner ℂ (v i) u • v i
  have row (i : ℕ) : inner ℂ (v i) u = inner ℂ (v i) w := by
    unfold w
    rw [inner_sum]
    simp only [inner_smul_right, gram, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, off i hi]
  have sub : (Submodule.span ℂ (Set.range v) : Set E) ⊆
      {x : E | inner ℂ x u = inner ℂ x w} := by
    intro x hx
    change inner ℂ x u = inner ℂ x w
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨i,rfl⟩ := h; exact row i
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, inner_add_left, ha, hb]
    | smul a x _ h => rw [inner_smul_left, inner_smul_left, h]
  have e : inner ℂ u u = inner ℂ u w :=
    closure_minimal sub (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) dense
  rw [e]
  simp only [w, inner_sum, inner_smul_right]
  exact hasSum_sum_of_ne_finset_zero fun i hi => mul_eq_zero_of_left (off i hi) _

#print axioms finite_energy
end GoldbachBelowTwo.Hydra051.Independent.R6
