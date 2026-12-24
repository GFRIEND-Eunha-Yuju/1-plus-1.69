import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
namespace GoldbachBelowTwo.Hydra051.Independent
namespace R17

namespace N14

variable {α : Type} (G : α → ℝ → ℂ)

private theorem zero_off (hz : {i | ∃ x, G i x ≠ 0}.Finite)
    (i : α) (hi : i ∉ hz.toFinset) (x : ℝ) : G i x = 0 := by
  by_contra h
  exact hi (hz.mem_toFinset.mpr ⟨x, h⟩)

private theorem tsum_as_sum (hz : {i | ∃ x, G i x ≠ 0}.Finite) :
    (fun x : ℝ ↦ ∑' i, G i x) = fun x ↦ ∑ i ∈ hz.toFinset, G i x := by
  funext x
  exact tsum_eq_sum fun i hi ↦ zero_off G hz i hi x

theorem continuous_tsum (hg : ∀ i, Continuous (G i)) (hz : {i | ∃ x, G i x ≠ 0}.Finite) :
    Continuous (fun x : ℝ ↦ ∑' i, G i x) := by
  rw [tsum_as_sum G hz]
  exact continuous_finsetSum hz.toFinset fun i _ ↦ hg i

theorem intervalIntegral_tsum (hg : ∀ i, Continuous (G i))
    (hz : {i | ∃ x, G i x ≠ 0}.Finite) :
    (∫ x in (0 : ℝ)..1, ∑' i, G i x) = ∑' i, ∫ x in (0 : ℝ)..1, G i x := by
  rw [tsum_as_sum G hz]
  calc
    _ = ∑ i ∈ hz.toFinset, ∫ x in (0 : ℝ)..1, G i x :=
      intervalIntegral.integral_finsetSum (f := G) fun i _ ↦ (hg i).intervalIntegrable _ _
    _ = _ := by
      symm
      apply tsum_eq_sum
      intro i hi
      simp [zero_off G hz i hi]

#print axioms continuous_tsum
#print axioms intervalIntegral_tsum

end N14
end R17
end GoldbachBelowTwo.Hydra051.Independent
