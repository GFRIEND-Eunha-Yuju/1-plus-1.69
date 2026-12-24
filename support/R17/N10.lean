import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
namespace GoldbachBelowTwo.Hydra051.Independent

namespace R17

namespace N10

variable {α : Type} {β : α → Type} (G : (i : α) → β i → ℤ → ℂ)
    (hβ : ∀ i, Finite (β i)) (h : {i | ∃ j k, G i j k ≠ 0}.Finite)
    (hk : ∀ i j, {k | G i j k ≠ 0}.Finite)

include hβ h hk

/-- The nonzero triples lie in a finite union of finite images of integer supports. -/
theorem summable_sigma_prod :
    Summable (fun p : Σ i, β i × ℤ ↦ G p.1 p.2.1 p.2.2) := by
  let piece (i : α) (j : β i) : Set (Σ i, β i × ℤ) :=
    (fun k : ℤ ↦ (⟨i, j, k⟩ : Σ i, β i × ℤ)) '' {k | G i j k ≠ 0}
  have hf : (⋃ i ∈ {i | ∃ j k, G i j k ≠ 0}, ⋃ j : β i, piece i j).Finite := by
    refine h.biUnion ?_
    intro i _
    let _ : Finite (β i) := hβ i
    exact Set.finite_iUnion fun j ↦ (hk i j).image _
  apply summable_of_hasFiniteSupport
  refine hf.subset ?_
  rintro ⟨i, j, k⟩ hijk
  change G i j k ≠ 0 at hijk
  have hi : i ∈ {i | ∃ j k, G i j k ≠ 0} := ⟨j, k, hijk⟩
  refine Set.mem_iUnion_of_mem i (Set.mem_iUnion_of_mem hi ?_)
  exact Set.mem_iUnion_of_mem j (show (⟨i, j, k⟩ : Σ i, β i × ℤ) ∈ piece i j from
    ⟨k, hijk, rfl⟩)

/-- Split the dependent sum first, then the product in each fiber. -/
theorem tsum_sigma_prod :
    (∑' p : Σ i, β i × ℤ, G p.1 p.2.1 p.2.2) = ∑' i, ∑' j, ∑' k, G i j k := by
  have hs := summable_sigma_prod G hβ h hk
  exact hs.tsum_sigma.trans (tsum_congr fun i ↦ (hs.sigma_factor i).tsum_prod)

theorem summable_and_tsum_sigma_prod :
    Summable (fun p : Σ i, β i × ℤ ↦ G p.1 p.2.1 p.2.2) ∧
    (∑' p : Σ i, β i × ℤ, G p.1 p.2.1 p.2.2) = ∑' i, ∑' j, ∑' k, G i j k :=
  ⟨summable_sigma_prod G hβ h hk, tsum_sigma_prod G hβ h hk⟩

#print axioms summable_sigma_prod
#print axioms tsum_sigma_prod
#print axioms summable_and_tsum_sigma_prod

end N10
end R17
end GoldbachBelowTwo.Hydra051.Independent
