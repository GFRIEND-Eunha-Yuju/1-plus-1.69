import StageEulerScale
import StageCredit
import GoldbachBelowTwo.Upper170.TreeStage0Real
import GoldbachBelowTwo.Upper170.StageRefInputsPZA4Even

namespace GoldbachBelowTwo.Upper170.TrackG

open Finset TreeMass.Sample TreeMass.Stage5

/-- Production level, at the cap of the v4 stage tree. -/
noncomputable def g4StageTheta : ℕ → ℝ := fun _ ↦ 233 / 384

/-- The unresolved upper estimate at stage zero, on the actual reference tree. -/
def G4StageZeroBound : Prop :=
  EvUpperEven (fun N ↦ pza4RefStageDensity g4StageTheta N 0) I0Real g4EulerScale

/-- The four unresolved lower estimates for the net increments, on that same tree. -/
def G4FirstFourBounds : Prop :=
  ∀ k < 4, EvLowerEven (fun N ↦ pza4RefStageDensity g4StageTheta N k -
    pza4RefStageDensity g4StageTheta N (k + 1)) (g4StageCredit k) g4EulerScale

/-- Conditional assembly only. Exact reference identities bypass the separate band estimate. -/
theorem g4_stage_inputs_of_reference_bounds (hBase : I0Real ≤ 7)
    (hZero : G4StageZeroBound) (hFirstFour : G4FirstFourBounds) :
    StageInputsPZA4Even g4StageTheta g4EulerScale I0Real g4StageCredit := by
  have hΘ : ∀ N, 1 / 2 ≤ g4StageTheta N ∧ g4StageTheta N ≤ 233 / 384 :=
    fun N ↦ by norm_num [g4StageTheta]
  have hZeroSample := (stage0UpperPZA4Even_iff_ref g4StageTheta g4EulerScale I0Real).2 hZero
  have hFourSample :=
    (firstFourStageInputsPZA4Even_iff_ref g4StageTheta g4EulerScale g4StageCredit).2 hFirstFour
  intro sel hsel
  refine ⟨hZeroSample sel hsel, fun k hk ↦ ?_⟩
  by_cases hlt : k < 4
  · exact hFourSample sel hsel k hlt
  · have heq : k = 4 := by omega
    subst k
    have hCredit : g4StageCredit 4 = -(1 : ℝ) / 10 ^ (15 : ℕ) := by
      norm_num [g4StageCredit]
    rw [hCredit]
    exact stage5_evLower_pza4_noG8_of_stage0_eventually g4StageTheta g4EulerScale
      g4EulerScale_spec.1 hΘ hBase sel hsel (hZeroSample sel hsel)

end GoldbachBelowTwo.Upper170.TrackG
