import R08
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

namespace R23

set_option maxHeartbeats 180000

variable (g : ℝ → ℂ)

/-- Joint continuity in the radial variable and the frequency. The compact support of
η gives a common integration region independent of both parameters. -/
theorem continuous_four (hg : FoldPairs.test g) :
    Continuous (fun p : ℝ × ℝ ↦ R19.Orbital19.four g p.1 p.2) := by
  have hl := (R08.contDiff_lifted g hg).continuous
  obtain ⟨C, hC⟩ := (R08.hasCompactSupport_lifted g hg).exists_bound_of_continuous hl
  have hK := R17.N12.compact_η.isCompact
  let F : ℝ × ℝ → ℝ → ℂ := fun p v ↦
    Real.fourierChar (-(v * p.2)) • R19.Orbital19.lifted g p.1 v
  let B : ℝ → ℝ := (tsupport R17.N12.η).indicator (fun _ ↦ C)
  have heq : (fun p : ℝ × ℝ ↦ R19.Orbital19.four g p.1 p.2) =
      (fun p ↦ ∫ v, F p v) := by
    funext p
    exact Real.fourier_real_eq (R19.Orbital19.lifted g p.1) p.2
  rw [heq]
  refine MeasureTheory.continuous_of_dominated (F := F) (bound := B) ?_ ?_ ?_ ?_
  · intro p
    have hχ : Continuous (fun v : ℝ ↦ Real.fourierChar (-(v * p.2))) :=
      Real.continuous_fourierChar.comp (continuous_id.mul continuous_const).neg
    exact (hχ.smul (R19.Orbital19.smooth g hg.1 p.1).continuous).aestronglyMeasurable
  · intro p
    filter_upwards with v
    dsimp only [F, B]
    rw [Circle.norm_smul]
    by_cases hv : v ∈ tsupport R17.N12.η
    · rw [Set.indicator_of_mem hv]
      exact hC (p.1, v)
    · rw [Set.indicator_of_notMem hv, R19.Orbital19.lifted,
        image_eq_zero_of_notMem_tsupport hv, zero_mul, norm_zero]
  · exact (integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const hK.measure_lt_top.ne)
  · filter_upwards with v
    have hχ : Continuous (fun p : ℝ × ℝ ↦ Real.fourierChar (-(v * p.2))) :=
      Real.continuous_fourierChar.comp (continuous_const.mul continuous_snd).neg
    have hpre : Continuous (fun p : ℝ × ℝ ↦ (p.1, v)) :=
      continuous_fst.prodMk continuous_const
    have hv := hl.comp hpre
    dsimp only [Function.comp_def] at hv
    exact hχ.smul hv

/-- The formula for the packet extends continuously even across the axes. -/
theorem continuous_packet (hg : FoldPairs.test g) :
    Continuous (fun p : ℝ × ℝ ↦ R19.Heights19.packet g p.1 p.2) := by
  have h : Continuous (fun p : ℝ × ℝ ↦
      (2 * Real.sqrt (p.1 * p.2), (p.2 - p.1) / (2 * Real.pi))) := by fun_prop
  have hc : Continuous (fun p : ℝ × ℝ ↦ (((p.2 + p.1) / (2 * Real.pi) : ℝ) : ℂ)) := by
    fun_prop
  have hf := (continuous_four g hg).comp h
  dsimp only [Function.comp_def] at hf
  unfold R19.Heights19.packet
  exact hc.mul hf

/-- Continuity of the height packet on the positive quadrant. -/
theorem continuousOn_packet (hg : FoldPairs.test g) :
    ContinuousOn (fun p : ℝ × ℝ ↦ R19.Heights19.packet g p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
  (continuous_packet g hg).continuousOn

#print axioms continuous_four
#print axioms continuous_packet
#print axioms continuousOn_packet

end R23
end R20
end GoldbachBelowTwo.Hydra051.Independent
