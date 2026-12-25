import MaaAux57
import MatrixGL58

/-! Lift the integral right action on Hecke representatives to the real sheets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped MatrixGroups

namespace GoldbachBelowTwo.Hydra051.Hecke57

/-- The permutation required by `HolLaw58.Sheets.perm` for `M := mat hp`. -/
theorem forward {q p : ℕ} (hp : p.Prime) (hc : p.Coprime q)
    (γ : GL (Fin 2) ℝ)
    (hγ : γ ∈ ((CongruenceSubgroup.Gamma0 q : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))) :
    ∃ e : Equiv.Perm (Slot p), ∀ i,
      ∃ δ ∈ ((CongruenceSubgroup.Gamma0 q : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)),
        mat hp i * γ = δ * mat hp (e i) := by
  obtain ⟨g, hg, rfl⟩ := hγ
  obtain ⟨e, he⟩ := MaaAux57.permute hp hc g hg
  refine ⟨e, fun i => ?_⟩
  obtain ⟨d, hd, h⟩ := he i
  refine ⟨(d : GL (Fin 2) ℝ), ⟨d, hd, rfl⟩, ?_⟩
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, mat_val, mat_val]
  have h' := congrArg (fun A : Mat => A.map (Int.castRingHom ℝ)) h
  simp only [Matrix.map_mul] at h'
  exact h'

#print axioms forward

end GoldbachBelowTwo.Hydra051.Hecke57
