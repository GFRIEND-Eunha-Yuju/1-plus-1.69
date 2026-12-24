import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace GoldbachBelowTwo.Hydra051.Independent.R12.Dual
variable {ι X : Type} [MeasurableSpace X] (μ : Measure X) (F : ι → X → ℂ)
def a (g : X → ℂ) (j : ι) := ∫ z, g z * conj (F j z) ∂μ
theorem synthesis (T : (X → ℂ) → X → ℂ) (W : X → X)
    (inv : ∀ z, W (W z) = z)
    (adj : ∀ i j, (∫ z, T (F i) z * conj (F j z) ∂μ) =
      ∫ z, F i z * conj (T (F j ∘ W) (W z)) ∂μ)
    (left : ∀ i z, T (F i) z = ∑' j, a μ F (T (F i)) j * F j z)
    (right : ∀ i z, T (F i ∘ W) (W z) =
      ∑' j, a μ F (fun w => T (F i ∘ W) (W w)) j * F j z) :
    ∃ A : ι → ι → ℂ, (∀ i z, T (F i) z = ∑' j, A i j * F j z) ∧
      (∀ i z, T (F i ∘ W) z = ∑' j, conj (A j i) * F j (W z)) := by
  refine ⟨fun i j => a μ F (T (F i)) j,left,?_⟩
  intro i z
  have e := right i (W z)
  rw [inv] at e
  refine e.trans (tsum_congr fun j => ?_)
  dsimp only [a]
  rw [adj,← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp [mul_comm]
#print axioms synthesis
end GoldbachBelowTwo.Hydra051.Independent.R12.Dual
