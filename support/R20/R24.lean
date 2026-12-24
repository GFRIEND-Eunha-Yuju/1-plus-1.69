import W13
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

namespace R24

open R19.Jacobian19 (lower)

/-! Radial substitution on the positive quadrant with logarithmic weights. -/

private theorem norm_slice (F : ℝ → ℂ) :
    ((∫ t in Ioi (0 : ℝ), ‖F t / (t : ℂ)‖ : ℝ) : ℂ) =
      ∫ t in Ioi (0 : ℝ), (‖F t‖ : ℂ) / (t : ℂ) := by
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < t from ht), Complex.ofReal_div]

/-- The factor two also applies to the integral of the norm on each positive slice. -/
theorem change_var_norm {w : ℝ} (hw : 0 < w) (F : ℝ → ℂ) :
    (∫ u in Ioi (0 : ℝ), ‖F u / (u : ℂ)‖) =
      2 * ∫ r in Ioi (0 : ℝ), ‖F (lower r w) / (r : ℂ)‖ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, show ((2 : ℝ) : ℂ) = 2 by norm_num, norm_slice F,
    norm_slice (fun r ↦ F (lower r w))]
  exact W13.change_var hw (fun u ↦ (‖F u‖ : ℂ))

variable {f : ℝ → ℝ → ℂ}

private theorem lower_continuousOn
    (hc : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Ioi 0 ×ˢ Ioi 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ f (lower p.1 p.2) p.2 / (p.2 : ℂ) / (p.1 : ℂ))
      (Ioi 0 ×ˢ Ioi 0) := by
  have hl : ContinuousOn (fun p : ℝ × ℝ ↦ lower p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
    unfold R19.Jacobian19.lower
    refine ((continuous_fst.pow 2).continuousOn).div
      ((continuous_const.mul continuous_snd).continuousOn) ?_
    intro p hp
    have hw : 0 < p.2 := hp.2
    exact (mul_pos (by norm_num : (0 : ℝ) < 4) hw).ne'
  have hm : MapsTo (fun p : ℝ × ℝ ↦ (lower p.1 p.2, p.2)) (Ioi 0 ×ˢ Ioi 0)
      (Ioi 0 ×ˢ Ioi 0) := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    have hw : 0 < p.2 := hp.2
    refine ⟨?_, hw⟩
    change 0 < p.1 ^ 2 / (4 * p.2)
    positivity
  have hcomp := hc.comp' (hl.prodMk continuous_snd.continuousOn) hm
  refine (hcomp.div (Complex.continuous_ofReal.comp continuous_snd).continuousOn ?_).div
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn ?_
  · intro p hp
    change (p.2 : ℂ) ≠ 0
    exact_mod_cast (show 0 < p.2 from hp.2).ne'
  · intro p hp
    change (p.1 : ℂ) ≠ 0
    exact_mod_cast (show 0 < p.1 from hp.1).ne'

/-- Absolute integrability after the radial substitution, before applying Fubini again. -/
theorem integrable_lower
    (hf : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 / (p.1 : ℂ) / (p.2 : ℂ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))))
    (hc : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Ioi 0 ×ˢ Ioi 0)) :
    Integrable (fun p : ℝ × ℝ ↦ f (lower p.1 p.2) p.2 / (p.2 : ℂ) / (p.1 : ℂ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have h₀ : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 / (p.2 : ℂ) / (p.1 : ℂ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    hf.congr (Eventually.of_forall fun p ↦ div_right_comm _ _ _)
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ f (lower p.1 p.2) p.2 / (p.2 : ℂ) / (p.1 : ℂ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]
    exact (lower_continuousOn hc).aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  refine (integrable_prod_iff' hm).mpr ⟨?_, ?_⟩
  · filter_upwards [h₀.prod_left_ae, ae_restrict_mem measurableSet_Ioi] with w hfw hw
    exact (W13.integrableOn_iff (show 0 < w from hw) (fun u ↦ f u w / (w : ℂ))).mp hfw
  · refine (h₀.integral_norm_prod_right.div_const 2).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
      ((change_var_norm (show 0 < w from hw) (fun u ↦ f u w / (w : ℂ))).trans (mul_comm _ _))

/-- Change the lower height to the radial coordinate and integrate in the other order. -/
theorem change_var
    (hf : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 / (p.1 : ℂ) / (p.2 : ℂ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))))
    (hc : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Ioi 0 ×ˢ Ioi 0)) :
    (∫ p : ℝ × ℝ, f p.1 p.2 / (p.1 : ℂ) / (p.2 : ℂ)
      ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) =
      2 * ∫ r in Ioi (0 : ℝ), (∫ w in Ioi (0 : ℝ), f (lower r w) w / (w : ℂ)) /
        (r : ℂ) := by
  have hg := integrable_lower hf hc
  calc
    _ = ∫ w in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), f u w / (u : ℂ) / (w : ℂ) :=
      integral_prod_symm _ hf
    _ = ∫ w in Ioi (0 : ℝ), (2 : ℂ) * ∫ r in Ioi (0 : ℝ),
        f (lower r w) w / (w : ℂ) / (r : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro w hw
      refine Eq.trans ?_ (W13.change_var (show 0 < w from hw) (fun u ↦ f u w / (w : ℂ)))
      exact setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ div_right_comm _ _ _)
    _ = 2 * ∫ p : ℝ × ℝ, f (lower p.1 p.2) p.2 / (p.2 : ℂ) / (p.1 : ℂ)
        ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) := by
      rw [integral_const_mul, integral_prod_symm _ hg]
    _ = _ := by
      rw [integral_prod _ hg]
      simp only [integral_div]

#print axioms change_var_norm
#print axioms integrable_lower
#print axioms change_var

end R24
end R20
end GoldbachBelowTwo.Hydra051.Independent
