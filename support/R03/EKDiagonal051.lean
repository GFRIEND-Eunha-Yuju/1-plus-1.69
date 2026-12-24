import EKWindow051
import EKOpposite051
/-! Finite-window diagonal estimates imply the window estimate for the
cross column. The rows may have different cardinalities in the two tables. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section
namespace GoldbachBelowTwo.Hydra051.EKUnique
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {τ f : α → ℂ}
variable {I : Type*} [Fintype I] {L R : α → I → ℂ}

def squareCol (L : α → I → ℂ) (y : α) : ℝ := ∑ i, ‖L y i‖^2

def diagonal (μ : Measure α) (τ : α → ℂ) (L : α → I → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 1 ≤ U → IntegrableOn (squareCol L) (box τ U) μ ∧
    (∫ y in box τ U, squareCol L y ∂μ) ≤ C * U^2

theorem diagonal.cross (hl : diagonal μ τ L) (hr : diagonal μ τ R)
    (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ y ∂μ, f y = ∑ i, conj (L y i) * R y i) : windowMass μ τ f := by
  obtain ⟨C,hC,hL⟩ := hl
  obtain ⟨D,hD,hR⟩ := hr
  refine ⟨C+D,add_nonneg hC hD,fun U hU => ?_⟩
  obtain ⟨il,bl⟩ := hL U hU
  obtain ⟨ir,br⟩ := hR U hU
  have dom : ∀ᵐ y ∂μ.restrict (box τ U), ‖f y‖ ≤ squareCol L y + squareCol R y := by
    filter_upwards [ae_restrict_of_ae h] with y hy
    rw [hy,squareCol,squareCol,← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖L y i‖-‖R y i‖),sq_nonneg ‖L y i‖,sq_nonneg ‖R y i‖]
  have hi : IntegrableOn f (box τ U) μ := (il.add ir).mono' hf.restrict dom
  refine ⟨hi, (integral_mono_ae hi.norm (il.add ir) dom).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add il ir,add_mul]
  exact add_le_add bl br

/-- The atomic specialization uses just one scalar coefficient on each side. -/
theorem scalar_cross {l r : α → ℂ}
    (hl : diagonal μ τ (fun y (_ : Unit) => l y))
    (hr : diagonal μ τ (fun y (_ : Unit) => r y))
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ y ∂μ, f y = conj (l y) * r y) :
    windowMass μ τ f := by
  refine hl.cross hr hf ?_
  simpa using h
end GoldbachBelowTwo.Hydra051.EKUnique
