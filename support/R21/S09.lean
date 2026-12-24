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
namespace R21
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

namespace Cell09

/-- The integrand of `Heights19.slice` before restriction to the positive ray. -/
def integrand (b : ℝ → ℝ → ℂ) (r s w : ℝ) : ℂ :=
  b (Jacobian19.lower r w) w * Heights19.phase (Jacobian19.lower r w) w s / (w : ℂ)

theorem integral_inv_band (k : ℤ) :
    (∫ w in Icc (Real.exp ((k : ℝ) - 2)) (Real.exp ((k : ℝ) + 2)), w⁻¹) = 4 := by
  have hab : Real.exp ((k : ℝ) - 2) ≤ Real.exp ((k : ℝ) + 2) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos (Real.exp_pos _) (Real.exp_pos _),
    Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

section Term

variable {b : ℝ → ℝ → ℂ} {r : ℝ} (hr : 0 < r) (s : ℝ)
    (hc : ContinuousOn (Function.uncurry b) (Ioi 0 ×ˢ Ioi 0))
    {C : ℝ} (hb : ∀ u w, 0 < u → 0 < w → ‖b u w‖ ≤ C)
    {k : ℤ} (hk : ∀ u w, 0 < u → 0 < w → b u w ≠ 0 →
      w ∈ Icc (Real.exp ((k : ℝ) - 2)) (Real.exp ((k : ℝ) + 2)))

include hr hc hb hk in
theorem integrableOn_integral_norm_le :
    IntegrableOn (integrand b r s) (Ioi 0) ∧
      (∫ w in Ioi (0 : ℝ), ‖integrand b r s w‖) ≤ 4 * C := by
  let D := Icc (Real.exp ((k : ℝ) - 2)) (Real.exp ((k : ℝ) + 2))
  have hD : D ⊆ Ioi (0 : ℝ) := fun _ hw ↦ (Real.exp_pos _).trans_le hw.1
  have hl : ∀ w ∈ Ioi (0 : ℝ), 0 < Jacobian19.lower r w := by
    intro w hw
    have : 0 < w := hw
    unfold Jacobian19.lower
    positivity
  have hz : ∀ w ∈ Ioi (0 : ℝ) \ D, integrand b r s w = 0 := by
    intro w hw
    have hzero : b (Jacobian19.lower r w) w = 0 :=
      Classical.byContradiction fun h ↦ hw.2 (hk _ _ (hl w hw.1) hw.1 h)
    simp [integrand, hzero]
  have hlow : ContinuousOn (Jacobian19.lower r) D := by
    unfold Jacobian19.lower
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun w hw ↦ mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (show 0 < w from hD hw).ne'
  have hcomp : ContinuousOn (fun w ↦ b (Jacobian19.lower r w) w) D :=
    hc.comp (hlow.prodMk continuousOn_id) fun w hw ↦ ⟨hl w (hD hw), hD hw⟩
  have hi : IntegrableOn (integrand b r s) D := by
    apply ContinuousOn.integrableOn_Icc
    unfold integrand Heights19.phase
    refine (hcomp.mul ?_).div (by fun_prop) ?_
    · fun_prop
    · exact fun w hw ↦ Complex.ofReal_ne_zero.mpr (show 0 < w from hD hw).ne'
  have hg : IntegrableOn (fun w : ℝ ↦ C * w⁻¹) D := by
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.mul (continuousOn_id.inv₀
      fun w hw ↦ (show 0 < w from hD hw).ne')
  refine ⟨hi.of_forall_sdiff_eq_zero measurableSet_Ioi hz, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hD
    (fun w hw ↦ by rw [hz w hw, norm_zero])]
  calc
    _ ≤ ∫ w in D, C * w⁻¹ := by
      apply setIntegral_mono_on hi.norm hg measurableSet_Icc
      intro w hw
      have hw' : 0 < w := hD hw
      rw [integrand, norm_div, norm_mul, Heights19.phase, Complex.norm_exp_ofReal_mul_I,
        mul_one, Complex.norm_real, Real.norm_of_nonneg hw'.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hb _ w (hl w hw') hw') hw'.le
    _ = 4 * C := by rw [integral_const_mul, integral_inv_band, mul_comm]

include hr hc hb hk in
theorem norm_slice_le : ‖Heights19.slice b r s‖ ≤ 4 * C :=
  (norm_integral_le_integral_norm (integrand b r s)).trans
    (integrableOn_integral_norm_le hr s hc hb hk).2

end Term

#print axioms integral_inv_band
#print axioms integrableOn_integral_norm_le
#print axioms norm_slice_le

section Series

open scoped ENNReal

variable {ι : Type*} [Countable ι]

/-- Absolute summability in L¹ gives integrability of the specified pointwise sum. -/
theorem integrable_of_hasSum_ae {μ : Measure ℝ} {F : ι → ℝ → ℂ} {G : ℝ → ℂ}
    (hi : ∀ i, Integrable (F i) μ) (hs : Summable fun i ↦ ∫ w, ‖F i w‖ ∂μ)
    (h : ∀ᵐ w ∂μ, HasSum (fun i ↦ F i w) (G w)) : Integrable G μ := by
  refine ⟨?_, ?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun t w ↦ ∑ i ∈ t, F i w)
      (fun t ↦ (integrable_finsetSum t (fun i _ ↦ hi i)).1) h
  · have hpos : ∀ i, 0 ≤ ∫ w, ‖F i w‖ ∂μ :=
      fun i ↦ integral_nonneg fun w ↦ norm_nonneg _
    calc
      (∫⁻ w, ‖G w‖ₑ ∂μ) ≤ ∫⁻ w, ∑' i, ‖F i w‖ₑ ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [h] with w hw
        rw [← hw.tsum_eq]
        exact eNorm_tsum_le_tsum_eNorm
      _ = ∑' i, ∫⁻ w, ‖F i w‖ₑ ∂μ := lintegral_tsum fun i ↦ (hi i).1.eNorm
      _ = ENNReal.ofReal (∑' i, ∫ w, ‖F i w‖ ∂μ) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hpos hs]
        exact tsum_congr fun i ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hi i)).symm
      _ < (⊤ : ℝ≥0∞) := ENNReal.ofReal_lt_top

variable {B : ℝ → ℝ → ℂ} {b : ι → ℝ → ℝ → ℂ} {C : ι → ℝ} {K : ι → ℤ}
    {r : ℝ} (hr : 0 < r) (s : ℝ)
    (hc : ∀ i, ContinuousOn (Function.uncurry (b i)) (Ioi 0 ×ˢ Ioi 0))
    (hB : ∀ u w, 0 < u → 0 < w → HasSum (fun i ↦ b i u w) (B u w))
    (hC : Summable C)
    (hb : ∀ i u w, 0 < u → 0 < w → ‖b i u w‖ ≤ C i)
    (hk : ∀ i u w, 0 < u → 0 < w → b i u w ≠ 0 →
      w ∈ Icc (Real.exp ((K i : ℝ) - 2)) (Real.exp ((K i : ℝ) + 2)))

include hr hc hB hC hb hk

theorem integrableOn_and_hasSum_slice :
    IntegrableOn (integrand B r s) (Ioi 0) ∧
      HasSum (fun i ↦ Heights19.slice (b i) r s) (Heights19.slice B r s) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F := fun i ↦ integrand (b i) r s
  have ht := fun i ↦ integrableOn_integral_norm_le hr s (hc i) (hb i) (hk i)
  have hi : ∀ i, Integrable (F i) μ := fun i ↦ (ht i).1
  have hs : Summable fun i ↦ ∫ w, ‖F i w‖ ∂μ :=
    Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ (ht i).2) (hC.mul_left 4)
  have h : ∀ᵐ w ∂μ, HasSum (fun i ↦ F i w) (integrand B r s w) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw' : 0 < w := hw
    have hu : 0 < Jacobian19.lower r w := by unfold Jacobian19.lower; positivity
    exact ((hB _ w hu hw').mul_right (Heights19.phase (Jacobian19.lower r w) w s)).div_const
      (w : ℂ)
  refine ⟨integrable_of_hasSum_ae hi hs h, ?_⟩
  have heq : (∫ w, (∑' i, F i w) ∂μ) = Heights19.slice B r s :=
    integral_congr_ae (h.mono fun w hw ↦ hw.tsum_eq)
  rw [← heq]
  exact hasSum_integral_of_summable_integral_norm hi hs

theorem hasSum_slice :
    HasSum (fun i ↦ Heights19.slice (b i) r s) (Heights19.slice B r s) :=
  (integrableOn_and_hasSum_slice hr s hc hB hC hb hk).2

end Series

#print axioms integrable_of_hasSum_ae
#print axioms integrableOn_and_hasSum_slice
#print axioms hasSum_slice

end Cell09
end R21
end GoldbachBelowTwo.Hydra051.Independent
