import Law57
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Transfer the nonnegative correspondence law to integrable complex test functions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups ENNReal
open MeasureTheory

namespace GoldbachBelowTwo.Hydra051.Hecke57

/-- The same correspondence, with the same central matrix `Z`, preserves complex integrals.
Apply `law` to the positive and negative parts of the real and imaginary coordinates. -/
theorem Law.integral {p q : ℕ} {μ : Measure ℍ} {M : Slot p → GL (Fin 2) ℝ}
    {Z : GL (Fin 2) ℝ} (law : Law q μ M Z) (F G : Slot p → ℍ → ℂ)
    (hf : ∀ i, Measurable (F i)) (hg : ∀ i, Measurable (G i))
    (hfi : ∀ i, Integrable (F i) μ) (hgi : ∀ i, Integrable (G i) μ)
    (hx : ∀ i j : Slot p, ∀ γ δ : GG q,
      M j * ((γ.val : GL (Fin 2) ℝ) * M i) = (δ.val : GL (Fin 2) ℝ) * Z →
      ∀ z : ℍ, F i z = G j (γ.val • (M i • z))) :
    (∑ i, ∫ z, F i z ∂μ) = ∑ i, ∫ z, G i z ∂μ := by
  let pos (ℓ : ℂ →L[ℝ] ℝ) (H : Slot p → ℍ → ℂ) : ℝ≥0∞ :=
    ∑ i, ∫⁻ z, ENNReal.ofReal (ℓ (H i z)) ∂μ
  have keep (ℓ : ℂ →L[ℝ] ℝ) : pos ℓ F = pos ℓ G := by
    refine law (fun i z => ENNReal.ofReal (ℓ (F i z))) (fun i z => ENNReal.ofReal (ℓ (G i z)))
      (fun i => (ℓ.continuous.measurable.comp (hf i)).ennreal_ofReal)
      (fun i => (ℓ.continuous.measurable.comp (hg i)).ennreal_ofReal) ?_
    intro i j γ δ h z
    rw [hx i j γ δ h z]
  have split (ℓ : ℂ →L[ℝ] ℝ) (H : Slot p → ℍ → ℂ) (hH : ∀ i, Integrable (H i) μ) :
      ℓ (∑ i, ∫ z, H i z ∂μ) = (pos ℓ H).toReal - (pos (-ℓ) H).toReal := by
    -- Finiteness is needed before distributing `toReal` over the slot sums.
    have fin (k : ℂ →L[ℝ] ℝ) (i : Slot p) :
        (∫⁻ z, ENNReal.ofReal (k (H i z)) ∂μ) ≠ ∞ :=
      (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm (fun z => k (H i z)))
        (k.integrable_comp (hH i)).hasFiniteIntegral).ne
    unfold pos
    rw [map_sum, ENNReal.toReal_sum (fun i _ => fin ℓ i),
      ENNReal.toReal_sum (fun i _ => fin (-ℓ) i), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ℓ.integral_comp_comm (hH i)]
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (ℓ.integrable_comp (hH i))
  have coord (ℓ : ℂ →L[ℝ] ℝ) : ℓ (∑ i, ∫ z, F i z ∂μ) = ℓ (∑ i, ∫ z, G i z ∂μ) := by
    rw [split ℓ F hfi, split ℓ G hgi, keep ℓ, keep (-ℓ)]
  exact Complex.ext (coord Complex.reCLM) (coord Complex.imCLM)

#check Law.integral
#print axioms Law.integral

end GoldbachBelowTwo.Hydra051.Hecke57
