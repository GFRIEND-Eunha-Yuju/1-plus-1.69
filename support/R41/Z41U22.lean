import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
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
namespace R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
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
namespace Lemma22
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Fubini on the region `0 < y < x`, controlled by the first absolute moment of `f`. -/
theorem swap (f : ℝ → ℂ) (hi : IntegrableOn f (Ioi 0))
    (hw : IntegrableOn (fun x : ℝ ↦ (x : ℂ) * f x) (Ioi 0))
    (u : ℝ → ℂ) (hm : Measurable u) (hu : ∀ y, 0 < y → ‖u y‖ ≤ 1) :
    IntegrableOn (fun y ↦ u y * (∫ x in Ioi y, f x)) (Ioi (0 : ℝ)) ∧
      (∫ y in Ioi (0 : ℝ), u y * (∫ x in Ioi y, f x)) =
        ∫ x in Ioi (0 : ℝ), (∫ y in Ioo 0 x, u y) * f x := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let D := {p : ℝ × ℝ | p.2 < p.1}
  let K := D.indicator (fun p ↦ u p.2 * f p.1)
  have hD : MeasurableSet D := measurableSet_lt measurable_snd measurable_fst
  have hf : AEStronglyMeasurable f μ := hi.1
  have hK : AEStronglyMeasurable K (μ.prod μ) :=
    ((hm.comp measurable_snd).aestronglyMeasurable.mul hf.comp_fst).indicator hD
  -- For fixed x the majorant is constant on (0, x) and vanishes elsewhere.
  let B := fun x : ℝ ↦ (Iio x).indicator (fun _ ↦ ‖f x‖)
  have hB (x : ℝ) : Integrable (B x) μ := by
    change IntegrableOn ((Iio x).indicator (fun _ ↦ ‖f x‖)) (Ioi (0 : ℝ))
    rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet, inter_comm, Ioi_inter_Iio]
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hle (x : ℝ) : ∀ᵐ y ∂μ, ‖K (x, y)‖ ≤ B x y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    by_cases h : y < x
    · simp only [K, D, B, indicator, mem_ofPred_eq, mem_Iio, h, ite_true, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hu y hy)
    · simp [K, D, B, h]
  have hslice (x : ℝ) : Integrable (fun y ↦ K (x, y)) μ := by
    refine (hB x).mono' ?_ (hle x)
    exact (hm.mul_const (f x)).aestronglyMeasurable.indicator measurableSet_Iio
  have hint : Integrable K (μ.prod μ) := by
    refine (integrable_prod_iff hK).2 ⟨ae_of_all _ hslice, ?_⟩
    refine hw.norm.mono' hK.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine (integral_mono_ae (hslice x).norm (hB x) (hle x)).trans ?_
    change (∫ y in Ioi (0 : ℝ), (Iio x).indicator (fun _ ↦ ‖f x‖) y) ≤ ‖(x : ℂ) * f x‖
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const,
      Real.volume_real_Ioo_of_le hx0, sub_zero, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hx0]
  have htail : (fun y ↦ ∫ x, K (x, y) ∂μ) =ᵐ[μ]
      (fun y ↦ u y * (∫ x in Ioi y, f x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change (∫ x in Ioi (0 : ℝ), (Ioi y).indicator (fun x ↦ u y * f x) x) = _
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt hy)),
      integral_const_mul]
  refine ⟨hint.integral_prod_right.congr htail, ?_⟩
  rw [← integral_congr_ae htail, ← integral_prod_symm K hint, integral_prod K hint]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ y in Ioi (0 : ℝ), (Iio x).indicator (fun y ↦ u y * f x) y) = _
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_mul_const]

#print axioms swap

end Lemma22
end R41
end GoldbachBelowTwo.Hydra051.Independent
