import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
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
namespace R27
open R26
open R25
open R24
open R23
open R22
open R21
open R20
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

namespace Lemma24

open scoped ENNReal

/-- The two real exponential factors cancel the density's exponential. -/
theorem weight_cancel {u : ℝ} (x y : ℂ) :
    (2 * (Real.pi : ℂ)) * (Real.exp (-2 * Real.pi * u) : ℂ) *
        (((Real.exp (Real.pi * u) : ℂ) * x) * conj ((Real.exp (Real.pi * u) : ℂ) * y)) =
      (2 * (Real.pi : ℂ)) * (x * conj y) := by
  have h : (Real.exp (-2 * Real.pi * u) : ℂ) * (Real.exp (Real.pi * u) : ℂ) *
      (Real.exp (Real.pi * u) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add,
      show -2 * Real.pi * u + Real.pi * u + Real.pi * u = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  rw [map_mul, Complex.conj_ofReal]
  calc
    _ = (2 * (Real.pi : ℂ)) * ((Real.exp (-2 * Real.pi * u) : ℂ) *
        (Real.exp (Real.pi * u) : ℂ) * (Real.exp (Real.pi * u) : ℂ)) * (x * conj y) := by ring
    _ = _ := by rw [h, mul_one]

/-- For a positive finite density the reverse inequality follows by using its reciprocal. -/
private theorem restrict_weight {α : Type} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    {w : α → ℝ≥0∞} (hw : Measurable w) (h0 : ∀ z, w z ≠ 0) (ht : ∀ z, w z ≠ ⊤) :
    (μ.withDensity w).restrict S = (μ.restrict S).withDensity w := by
  have lower (ν : Measure α) (g : α → ℝ≥0∞) :
      (ν.restrict S).withDensity g ≤ (ν.withDensity g).restrict S := by
    refine Measure.le_iff.2 fun t h ↦ ?_
    rw [withDensity_apply _ h, Measure.restrict_restrict h, Measure.restrict_apply h]
    exact withDensity_apply_le g (t ∩ S)
  refine le_antisymm ?_ (lower μ w)
  have hi := lower (μ.withDensity w) (fun z ↦ (w z)⁻¹)
  rw [withDensity_inv_same hw (ae_of_all _ h0) (ae_of_all _ ht)] at hi
  have hinv : (fun z ↦ (w z)⁻¹) * w = 1 := by
    funext z
    exact ENNReal.inv_mul_cancel (h0 z) (ht z)
  calc
    _ = (((μ.withDensity w).restrict S).withDensity (fun z ↦ (w z)⁻¹)).withDensity w := by
      rw [← withDensity_mul _ hw.fun_inv hw, hinv, withDensity_one]
    _ ≤ _ := by
      refine Measure.le_iff.2 fun t h ↦ ?_
      rw [withDensity_apply _ h, withDensity_apply _ h]
      exact lintegral_mono' (Measure.restrict_mono_measure hi t) le_rfl

/-- Transfer the exponential density to the complex integrand on any set. -/
theorem weighted {α : Type} [MeasurableSpace α] (μ : Measure α) {S : Set α}
    (r : α → ℝ) (hr : Measurable r) (f : α → ℂ) :
    (∫ z in S, f z ∂μ.withDensity
      (fun z ↦ ENNReal.ofReal (2 * Real.pi * Real.exp (-2 * Real.pi * r z)))) =
    ∫ z in S, ((2 * (Real.pi : ℂ)) * (Real.exp (-2 * Real.pi * r z) : ℂ)) * f z ∂μ := by
  have hp (z : α) : 0 < 2 * Real.pi * Real.exp (-2 * Real.pi * r z) := by positivity
  have hw : Measurable (fun z ↦ ENNReal.ofReal (2 * Real.pi * Real.exp (-2 * Real.pi * r z))) :=
    (measurable_const.mul (measurable_const.mul hr).exp).ennreal_ofReal
  rw [restrict_weight μ S hw (fun z ↦ (ENNReal.ofReal_pos.mpr (hp z)).ne')
      (fun _ ↦ ENNReal.ofReal_ne_top),
    integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [ENNReal.toReal_ofReal (hp z).le, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]

#print axioms weight_cancel
#print axioms weighted

end Lemma24
end R27
end GoldbachBelowTwo.Hydra051.Independent
