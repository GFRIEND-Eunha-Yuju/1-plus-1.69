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

namespace W13

/-! Radial substitution for the logarithmic measure in the K product. -/

private theorem lower_image {w : ℝ} (hw : 0 < w) :
    (fun r ↦ Jacobian19.lower r w) '' Ioi (0 : ℝ) = Ioi 0 := by
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    change 0 < r at hr
    change 0 < r ^ 2 / (4 * w)
    positivity
  · intro hu
    change 0 < u at hu
    refine ⟨Real.sqrt (u * (4 * w)), Real.sqrt_pos.2 (by positivity), ?_⟩
    dsimp only
    rw [Jacobian19.lower, Real.sq_sqrt (by positivity), mul_div_cancel_right₀ _ (by positivity)]

private theorem lower_mono {w : ℝ} (hw : 0 < w) :
    MonotoneOn (fun r ↦ Jacobian19.lower r w) (Ioi (0 : ℝ)) := by
  intro x hx y _ hxy
  change 0 < x at hx
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.le hxy 2) (by positivity : 0 ≤ 4 * w)

private theorem lower_deriv (w : ℝ) :
    ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t ↦ Jacobian19.lower t w)
      (2 * r / (4 * w)) (Ioi 0) r := by
  intro r _
  apply HasDerivAt.hasDerivWithinAt
  simpa [Jacobian19.lower] using (((hasDerivAt_id' r).pow 2).div_const (4 * w))

private theorem lower_weight {w : ℝ} (hw : 0 < w) (F : ℝ → ℂ) :
    EqOn (fun r : ℝ ↦ (2 * r / (4 * w)) •
        (F (Jacobian19.lower r w) / (Jacobian19.lower r w : ℂ)))
      (fun r : ℝ ↦ (2 : ℂ) * (F (Jacobian19.lower r w) / (r : ℂ))) (Ioi 0) := by
  intro r hr
  change 0 < r at hr
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  dsimp only
  rw [Complex.real_smul]
  generalize F (Jacobian19.lower r w) = z
  unfold Jacobian19.lower
  push_cast
  field_simp

/-- Substitution by the lower height on the positive ray, for arbitrary complex functions. -/
theorem change_var {w : ℝ} (hw : 0 < w) (F : ℝ → ℂ) :
    (∫ u in Ioi (0 : ℝ), F u / (u : ℂ)) =
      2 * ∫ r in Ioi (0 : ℝ), F (Jacobian19.lower r w) / (r : ℂ) := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f' := fun r ↦ 2 * r / (4 * w)) measurableSet_Ioi (lower_deriv w) (lower_mono hw)
    (fun u ↦ F u / (u : ℂ))
  rw [lower_image hw] at h
  refine h.trans ((setIntegral_congr_fun measurableSet_Ioi (lower_weight hw F)).trans ?_)
  exact integral_const_mul (2 : ℂ) (fun r : ℝ ↦ F (Jacobian19.lower r w) / (r : ℂ))

/-- The same radial substitution preserves integrability in both directions. -/
theorem integrableOn_iff {w : ℝ} (hw : 0 < w) (F : ℝ → ℂ) :
    IntegrableOn (fun u : ℝ ↦ F u / (u : ℂ)) (Ioi 0) ↔
      IntegrableOn (fun r : ℝ ↦ F (Jacobian19.lower r w) / (r : ℂ)) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    (f' := fun r ↦ 2 * r / (4 * w)) measurableSet_Ioi (lower_deriv w) (lower_mono hw)
    (fun u ↦ F u / (u : ℂ))
  rw [lower_image hw] at h
  refine h.trans ((integrableOn_congr_fun (lower_weight hw F) measurableSet_Ioi).trans ?_)
  exact integrable_const_mul_iff (μ := volume.restrict (Ioi (0 : ℝ)))
    (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0))
    (fun r : ℝ ↦ F (Jacobian19.lower r w) / (r : ℂ))

#print axioms change_var
#print axioms integrableOn_iff

end W13
end R20
end GoldbachBelowTwo.Hydra051.Independent
