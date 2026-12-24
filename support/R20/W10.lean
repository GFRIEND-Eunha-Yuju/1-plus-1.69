import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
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
namespace R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

namespace W10

private def pairKernel (F G : ℝ → ℂ) (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (p.1 * φ p.2) : ℝ) : ℂ) * Complex.I) * (F p.1 * G p.2)

variable {F G : ℝ → ℂ} {φ : ℝ → ℝ}

private theorem pairKernel_integrable (hF : Integrable F) (hG : Integrable G)
    (hφ : Continuous φ) :
    Integrable (pairKernel F G φ) (volume.prod volume) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦
      Complex.exp (((2 * Real.pi * (p.1 * φ p.2) : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  exact (hF.mul_prod hG).bdd_mul (c := 1) hc.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)

private theorem pairKernel_left (F G : ℝ → ℂ) (φ : ℝ → ℝ) (ξ : ℝ) :
    (∫ v : ℝ, pairKernel F G φ (ξ, v)) =
      F ξ * ∫ v : ℝ, Complex.exp (Complex.I * (2 * Real.pi * ξ : ℝ) * φ v) * G v := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  have he : ((2 * Real.pi * (ξ * φ v) : ℝ) : ℂ) * Complex.I =
      Complex.I * (2 * Real.pi * ξ : ℝ) * φ v := by
    simp only [Complex.ofReal_mul]
    ring
  simp only [pairKernel, he]
  exact mul_left_comm _ _ _

private theorem pairKernel_right (F G : ℝ → ℂ) (φ : ℝ → ℝ) (v : ℝ) :
    (∫ ξ : ℝ, pairKernel F G φ (ξ, v)) =
      (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (ξ * φ v) : ℝ) : ℂ) * Complex.I) * F ξ) * G v := by
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ (mul_assoc _ _ _).symm)

/-- Absolute integrability of the outer integrand in frequency. -/
theorem fourierPair_integrable_left (hF : Integrable F) (hG : Integrable G)
    (hφ : Continuous φ) :
    Integrable (fun ξ : ℝ ↦ F ξ *
      ∫ v : ℝ, Complex.exp (Complex.I * (2 * Real.pi * ξ : ℝ) * φ v) * G v) := by
  simpa only [pairKernel_left] using (pairKernel_integrable hF hG hφ).integral_prod_left

/-- Absolute integrability of the outer integrand in the phase variable. -/
theorem fourierPair_integrable_right (hF : Integrable F) (hG : Integrable G)
    (hφ : Continuous φ) :
    Integrable (fun v : ℝ ↦
      (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (ξ * φ v) : ℝ) : ℂ) * Complex.I) * F ξ) * G v) := by
  simpa only [pairKernel_right] using (pairKernel_integrable hF hG hφ).integral_prod_right

/-- Interchange the two Fourier integrals for a continuous real phase. -/
theorem fourierPair (hF : Integrable F) (hG : Integrable G) (hφ : Continuous φ) :
    (∫ ξ : ℝ, F ξ * ∫ v : ℝ, Complex.exp (Complex.I * (2 * Real.pi * ξ : ℝ) * φ v) * G v) =
      ∫ v : ℝ, (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (ξ * φ v) : ℝ) : ℂ) * Complex.I) *
        F ξ) * G v := by
  have h := pairKernel_integrable hF hG hφ
  simpa only [pairKernel_left, pairKernel_right] using
    (integral_prod _ h).symm.trans (integral_prod_symm _ h)

#print axioms fourierPair
#print axioms fourierPair_integrable_left
#print axioms fourierPair_integrable_right

end W10
end R20
end GoldbachBelowTwo.Hydra051.Independent
