import Review12
import I14
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J14

variable {q : ℕ} {σ γ : SL2R}

/-- Right translation on the representatives preserves the relative matrix. -/
private def rightRep (hγ : InGamma0 q γ) : GammaAt q ≃ GammaAt q where
  toFun a := ⟨a.1 * γ, inGamma0_mul a.2 hγ⟩
  invFun a := ⟨a.1 * γ⁻¹, inGamma0_mul a.2 (inGamma0_inv hγ)⟩
  left_inv a := Subtype.ext (mul_inv_cancel_right a.1 γ)
  right_inv a := Subtype.ext (inv_mul_cancel_right a.1 γ)

/-- Right translation descends to the parabolic left cosets. -/
def rightCoset (hσ : IsScalingMatrix q σ) (hγ : InGamma0 q γ) : Cosets hσ ≃ Cosets hσ :=
  Quotient.congr (rightRep hγ) (by
    intro a b
    change ent (σ⁻¹ * (a.1 * b.1⁻¹) * σ) 1 0 = 0 ↔
      ent (σ⁻¹ * (a.1 * γ * (b.1 * γ)⁻¹) * σ) 1 0 = 0
    rw [mul_inv_rev, ← mul_assoc (a.1 * γ), mul_inv_cancel_right])

theorem cosetTerm_smul (hσ : IsScalingMatrix q σ) (hγ : InGamma0 q γ) (z : ℍ)
    (s : HalfPlane) :
    cosetTerm hσ (γ • z) s = cosetTerm hσ z s ∘ rightCoset hσ hγ := by
  funext x
  refine Quotient.inductionOn x ?_
  intro a
  change (((σ⁻¹ * a.1) • (γ • z) : ℍ).im : ℂ) ^ s.1 =
    (((σ⁻¹ * (a.1 * γ)) • z : ℍ).im : ℂ) ^ s.1
  rw [← mul_smul, mul_assoc]

variable [NeZero q]

/-- Reindex the convergent series on the original half-plane. -/
theorem incident_halfPlane_invariant (J : Incident q) (i : J.ι) (hγ : InGamma0 q γ)
    (z : ℍ) (s : HalfPlane) : J.E i (γ • z) s.1 = J.E i z s.1 := by
  apply ((J.cont i (γ • z)).2 s).unique
  rw [cosetTerm_smul (J.hs i) hγ]
  exact (rightCoset (J.hs i) hγ).hasSum_iff.mpr ((J.cont i z).2 s)

/-- The regularized meromorphic continuation is invariant at every parameter. -/
theorem incident_regularize_invariant (J : Incident q) (i : J.ι) (hγ : InGamma0 q γ)
    (z : ℍ) (s : ℂ) :
    regularize (J.E i (γ • z)) s = regularize (J.E i z) s := by
  have he (w : ℂ) (hw : 1 < w.re) : J.E i (γ • z) w = 1 * J.E i z w := by
    rw [one_mul]
    exact incident_halfPlane_invariant J i hγ z ⟨w, hw⟩
  simpa only [one_mul] using continuation_unique (J.cont i (γ • z)).1 (J.cont i z).1
    one_ne_zero he s

attribute [local instance] Incident.fin

/-- One exceptional set in the spectral parameter works for all indices, group
elements and points of the upper half-plane simultaneously. -/
theorem leftWave_invariant_ae (J : Incident q) :
    ∀ᵐ t : ℝ, ∀ (i : J.ι) (γ : SL2R), InGamma0 q γ → ∀ z : ℍ,
      I14.leftWave J t i (γ • z) = I14.leftWave J t i z := by
  filter_upwards [ae_all_iff.mpr J.coeff] with t ht i γ hγ z
  unfold I14.leftWave
  rw [← regularize_at (J.cont i (γ • z)).1 ((ht i).1 (γ • z)),
      ← regularize_at (J.cont i z).1 ((ht i).1 z)]
  exact incident_regularize_invariant J i hγ z (spectral t)

#print axioms cosetTerm_smul
#print axioms incident_halfPlane_invariant
#print axioms incident_regularize_invariant
#print axioms leftWave_invariant_ae

end J14
end R13
end GoldbachBelowTwo.Hydra051.Independent
