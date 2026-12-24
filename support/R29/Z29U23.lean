import GeoR29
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
namespace R29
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
namespace Lemma23

open GeoR29

/-- The truncated region is a closed subset of the compact strip over the arc. -/
theorem rectangle_compact (Y : ℝ) :
    IsCompact {p : ℝ × ℝ | p.1 ∈ arc ∧ p.2 ∈ Icc (GeoR29.base p.1) Y} := by
  have hk : IsCompact (arc ×ˢ Icc (0 : ℝ) Y) := isCompact_Icc.prod isCompact_Icc
  have hb : Continuous (fun p : ℝ × ℝ ↦ GeoR29.base p.1) := by
    unfold GeoR29.base
    fun_prop
  refine hk.of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le hb continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  · intro p hp
    exact ⟨hp.1, (Real.sqrt_nonneg _).trans hp.2.1, hp.2.2⟩

#print axioms rectangle_compact

/-- Fubini on the truncated region, with the endpoints of both intervals ignored. -/
theorem rectangle_volume {H : ℂ → ℂ} {Y : ℝ} (hH : ContinuousOn H D18.U) (hY : 1 ≤ Y) :
    (∫ p in {p : ℝ × ℝ | p.1 ∈ arc ∧ p.2 ∈ Icc (GeoR29.base p.1) Y},
      H (D18.xy p.1 p.2) ∂(volume.prod volume)) = piece H Y := by
  let S := {p : ℝ × ℝ | p.1 ∈ arc ∧ p.2 ∈ Icc (GeoR29.base p.1) Y}
  let f := fun p : ℝ × ℝ ↦ H (D18.xy p.1 p.2)
  have hs : MeasurableSet S := (rectangle_compact Y).measurableSet
  have hc : Continuous (fun p : ℝ × ℝ ↦ D18.xy p.1 p.2) := by
    unfold D18.xy
    fun_prop
  have hf : ContinuousOn f S := by
    refine hH.comp hc.continuousOn ?_
    intro p hp
    have hx : -(1 / 2 : ℝ) ≤ p.1 ∧ p.1 ≤ 1 / 2 := hp.1
    have hb : 0 < GeoR29.base p.1 := by
      apply Real.sqrt_pos.2
      nlinarith [hx.1, hx.2]
    change 0 < (D18.xy p.1 p.2).im
    simpa [D18.xy] using hb.trans_le hp.2.1
  have hi : IntegrableOn f S (volume.prod volume) :=
    hf.integrableOn_compact (rectangle_compact Y)
  have hlr : GeoR29.left ≤ GeoR29.right := by norm_num [GeoR29.left, GeoR29.right]
  change (∫ p in S, f p ∂(volume.prod volume)) = piece H Y
  rw [← integral_indicator hs, integral_prod _ (hi.integrable_indicator hs),
    piece, intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc GeoR29.left GeoR29.right
  · have hxy : GeoR29.base x ≤ Y := (Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg x))).trans hY
    rw [Set.indicator_of_mem hx, intervalIntegral.integral_of_le hxy,
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    simp only [Set.indicator, S, f, arc, mem_ofPred_eq, hx, true_and]
  · simp only [Set.indicator, S, arc, mem_ofPred_eq, hx, false_and, ite_false, integral_zero]

#print axioms rectangle_volume

end Lemma23
end R29
end GoldbachBelowTwo.Hydra051.Independent
