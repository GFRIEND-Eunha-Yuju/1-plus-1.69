import Law57
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Transfer integrability by applying the correspondence law to nonnegative norms. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped UpperHalfPlane MatrixGroups ENNReal
open MeasureTheory

namespace GoldbachBelowTwo.Hydra051.Hecke57

/-- Equality of norms along the correspondence suffices for slotwise integrability. -/
theorem Law.int {p q : ℕ} {μ : Measure ℍ} {M : Slot p → GL (Fin 2) ℝ}
    {Z : GL (Fin 2) ℝ} (law : Law q μ M Z) (F G : Slot p → ℍ → ℂ)
    (hf : ∀ i, Measurable (F i)) (hg : ∀ i, Measurable (G i))
    (ig : ∀ i, Integrable (G i) μ)
    (hx : ∀ i j : Slot p, ∀ γ δ : GG q,
      (M j * ((γ.val : GL (Fin 2) ℝ) * M i) = (δ.val : GL (Fin 2) ℝ) * Z) →
      ∀ z : ℍ, ‖F i z‖ = ‖G j (γ.val • (M i • z))‖) :
    ∀ i, Integrable (F i) μ := by
  have hsum := law (fun i z => ‖F i z‖ₑ) (fun i z => ‖G i z‖ₑ)
    (fun i => (hf i).eNorm) (fun i => (hg i).eNorm)
    (fun i j γ δ h z => by rw [← ofReal_norm, ← ofReal_norm, hx i j γ δ h z])
  have hfin : (∑ i, ∫⁻ z, ‖F i z‖ₑ ∂μ) < ∞ := by
    rw [hsum]
    exact ENNReal.sum_lt_top.mpr fun i _ => (ig i).hasFiniteIntegral
  exact fun i => ⟨(hf i).aestronglyMeasurable, ENNReal.sum_lt_top.mp hfin i (Finset.mem_univ i)⟩

#check Law.int
#print axioms Law.int

end GoldbachBelowTwo.Hydra051.Hecke57
