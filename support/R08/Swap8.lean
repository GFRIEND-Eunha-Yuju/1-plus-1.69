import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace GoldbachBelowTwo.Hydra051.Independent.R8
variable {ι : Type} [Fintype ι] {μ : Measure ℝ}

/-- Finite incoming waves, with arbitrary changes on a null set. -/
theorem join_waves {w : ι → ℝ → ℂ} {d : ℝ → ℂ}
    (hi : ∀ i, Integrable (w i) μ)
    (e : (fun t => ∑ i, w i t) =ᵐ[μ] d) :
    Integrable d μ ∧ (∑ i, ∫ t, w i t ∂μ) = ∫ t, d t ∂μ := by
  refine ⟨(integrable_finsetSum (f:=w) Finset.univ (fun i _ => hi i)).congr e,?_⟩
  rw [←integral_congr_ae e,integral_finsetSum _ (fun i _ => hi i)]

#print axioms join_waves
end GoldbachBelowTwo.Hydra051.Independent.R8
