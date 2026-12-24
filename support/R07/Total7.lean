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
namespace GoldbachBelowTwo.Hydra051.Independent.R7

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Completeness need only be tested by ruling out nonzero orthogonal
vectors in the given linear class. No assumption that this class is closed.
Only finitely many Fourier coordinates of u can be nonzero. -/
theorem finite_reconstruction {v : ℕ → E} {u : E} {C : E → Prop}
    (init : C u)
    (step : ∀ x, C x → ∀ (i : ℕ) (a : ℂ), C (x - a • v i))
    (total : ∀ x, C x → (∀ i, inner ℂ (v i) x = 0) → x = 0)
    (gram : ∀ i j, inner ℂ (v i) (v j) = if i = j then 1 else 0)
    (J : Finset ℕ) (off : ∀ i ∉ J, inner ℂ (v i) u = 0) :
    u = ∑ i ∈ J, inner ℂ (v i) u • v i := by
  classical
  have cls (S : Finset ℕ) : C (u - ∑ i ∈ S, inner ℂ (v i) u • v i) := by
    induction S using Finset.induction_on with
    | empty => simpa using init
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,add_comm,← sub_sub]
      exact step _ ih i _
  apply sub_eq_zero.mp
  apply total _ (cls J)
  intro i
  rw [inner_sub_right,inner_sum]
  simp only [inner_smul_right, gram, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  by_cases hi : i ∈ J
  · simp [hi]
  · simp [hi,off i hi]

theorem span_of_total {v : ℕ → E} {u : E} {C : E → Prop}
    (init : C u)
    (step : ∀ x, C x → ∀ (i : ℕ) (a : ℂ), C (x - a • v i))
    (total : ∀ x, C x → (∀ i, inner ℂ (v i) x = 0) → x = 0)
    (gram : ∀ i j, inner ℂ (v i) (v j) = if i = j then 1 else 0)
    (J : Finset ℕ) (off : ∀ i ∉ J, inner ℂ (v i) u = 0) :
    u ∈ Submodule.span ℂ (Set.range v) := by
  rw [finite_reconstruction init step total gram J off]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i)))

#print axioms finite_reconstruction
#print axioms span_of_total
end GoldbachBelowTwo.Hydra051.Independent.R7
