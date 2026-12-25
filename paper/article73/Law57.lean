import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
/-! The unnormalised correspondence law. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups ENNReal
open MeasureTheory CongruenceSubgroup
namespace GoldbachBelowTwo.Hydra051.Hecke57
abbrev Slot (p : ℕ) := Option (Fin p)
abbrev GG (q : ℕ) := ↥(Gamma0 q)
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
def rep (p : ℕ) : Slot p → Mat
  | none => !![(p : ℤ), 0; 0, 1]
  | some j => !![1, (j.val : ℤ); 0, (p : ℤ)]
def Law {p : ℕ} (q : ℕ) (μ : Measure ℍ) (M : Slot p → GL (Fin 2) ℝ) (Z : GL (Fin 2) ℝ) : Prop :=
  ∀ F G : Slot p → ℍ → ℝ≥0∞, (∀ i, Measurable (F i)) → (∀ i, Measurable (G i)) →
    (∀ i j : Slot p, ∀ γ δ : GG q,
      (M j * ((γ.val : GL (Fin 2) ℝ) * M i) = (δ.val : GL (Fin 2) ℝ) * Z) →
      ∀ z : ℍ, F i z = G j (γ.val • (M i • z))) →
    (∑ i, ∫⁻ z, F i z ∂μ) = ∑ i, ∫⁻ z, G i z ∂μ
end GoldbachBelowTwo.Hydra051.Hecke57
