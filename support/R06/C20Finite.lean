import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
open scoped MatrixGroups UpperHalfPlane Classical ModularForm
open Set
namespace GoldbachBelowTwo.Hydra051.Independent.R6.C20

private def evalAt {E : Type} [FunLike E ℍ ℂ] [AddCommGroup E] [Module ℂ E]
    [IsAddApply E] [IsSMulApply ℂ E] (s : Finset ℍ) :
    E →ₗ[ℂ] (↥s → ℂ) where
  toFun f z := f z.val
  map_add' f g := by ext z; simp
  map_smul' a f := by ext z; simp

private theorem finiteTest (k : ℤ) :
    ∃ s : Finset ℍ, ∀ f : ModularForm 𝒮ℒ k, (∀ z ∈ s, f z = 0) → f = 0 := by
  let K (s : Finset ℍ) := LinearMap.ker (evalAt (E := ModularForm 𝒮ℒ k) s)
  obtain ⟨_, ⟨s, rfl⟩, hmin⟩ := wellFounded_lt.has_min (Set.range K) (Set.range_nonempty K)
  refine ⟨s, fun f hf ↦ ?_⟩
  have hs : f ∈ K s := LinearMap.mem_ker.mpr (funext fun z ↦ hf z z.property)
  ext z
  have hle : K (insert z s) ≤ K s := by
    intro g hg
    exact LinearMap.mem_ker.mpr (funext fun w ↦
      congrFun (LinearMap.mem_ker.mp hg) ⟨w, Finset.mem_insert_of_mem w.property⟩)
  have he := hle.eq_of_not_lt (hmin _ ⟨insert z s, rfl⟩)
  have hm : f ∈ K (insert z s) := he.ge hs
  have hv : evalAt (E := ModularForm 𝒮ℒ k) (insert z s) f = 0 := LinearMap.mem_ker.mp hm
  exact congrFun hv ⟨z, Finset.mem_insert_self _ _⟩

/-- A nonzero form cannot vanish at every test point for its level-one norm.
Only evaluation is used as a linear map. -/
theorem cuspFinite (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne] (k : ℤ) :
    FiniteDimensional ℂ (CuspForm Γ k) := by
  obtain ⟨s, hs⟩ := finiteTest (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  apply FiniteDimensional.of_injective (evalAt (E := CuspForm Γ k) s)
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let := Fintype.ofFinite (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ)
  have he : ModularForm.norm 𝒮ℒ f = 0 := by
    apply hs
    intro z hz
    have hz' : f z = 0 := congrFun hf ⟨z, hz⟩
    rw [ModularForm.coe_norm, Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ (⟦(1 : ↥𝒮ℒ)⟧ : 𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
    simpa using hz'
  exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp he)

#print axioms cuspFinite
end GoldbachBelowTwo.Hydra051.Independent.R6.C20
