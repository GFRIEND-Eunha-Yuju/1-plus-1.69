import LawOfPerm58
import MatPerm58
import MatrixGL58

/-! The actual Γ₀(q) Hecke correspondence with its original hyperbolic area.
No measure or geometric witness is supplied by the caller. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace GoldbachBelowTwo.Hydra051.Hecke57

/-- Pairing the integer words by the adjugate reverses each directed edge. -/
theorem actual {p q : ℕ} (hq : 1 ≤ q) (hp : p.Prime) (hc : p.Coprime q) :
    Law q (areaAt q) (mat hp) (center hp) := by
  obtain ⟨e, he⟩ := reverse_perm hp hc
  exact law_of_perm hq (mat hp) (center hp) (center_smul hp) e
    (fun t => lift_mul hp t (e t) (he t))

#print axioms actual
end GoldbachBelowTwo.Hydra051.Hecke57
