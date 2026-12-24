import FloorR29
import Z29U23
import SeparationR29
import Z29U24
import Z29U22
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
namespace Lemma34

/-- Straighten the variable lower boundary and integrate on the compact rectangle. -/
theorem inner_integrable (G : ℂ → ℂ) (hG : ContinuousOn G D18.U) (Y : ℝ) (hY : 1 ≤ Y) :
    IntervalIntegrable (fun x ↦ ∫ u in GeoR29.base x..Y, G (D18.xy x u)) volume
      GeoR29.left GeoR29.right := by
  have hb : Continuous (fun p : ℝ × ℝ ↦ GeoR29.base p.1) :=
    Lemma01.bot_cont.comp continuous_fst
  have hd : Continuous (fun p : ℝ × ℝ ↦ Y - GeoR29.base p.1) := continuous_const.sub hb
  have hy : Continuous (fun p : ℝ × ℝ ↦ GeoR29.y Y p.1 p.2) :=
    hb.add (hd.mul continuous_snd)
  have hz : ContinuousOn (Function.uncurry (GeoR29.z Y)) GeoR29.box :=
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp hy).mul continuous_const)).continuousOn
  have hm : MapsTo (Function.uncurry (GeoR29.z Y)) GeoR29.box D18.U :=
    fun p hp ↦ FloorR29.zpos hY p.1 hp.1 p.2 hp.2
  have hs : ContinuousOn (Function.uncurry (GeoR29.side G Y)) GeoR29.box :=
    (Complex.continuous_ofReal.comp hd).continuousOn.mul (hG.comp' hz hm)
  have hprod : Integrable (Function.uncurry (GeoR29.side G Y))
      ((volume.restrict (Ioc GeoR29.left GeoR29.right)).prod
        (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hs.integrableOn_compact (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have heq : (fun x ↦ ∫ u in GeoR29.base x..Y, G (D18.xy x u)) =
      (fun x ↦ ∫ t in (0 : ℝ)..1, GeoR29.side G Y x t) := by
    funext x
    exact (Lemma04.stretch (fun u ↦ G (D18.xy x u)) (GeoR29.base x) Y).symm
  rw [heq]
  simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le FloorR29.ordered,
    intervalIntegral.integral_of_le zero_le_one]
  exact hprod.integral_prod_left

#print axioms inner_integrable

/-- Subtracting the two pieces leaves the strip between their upper boundaries. -/
theorem diff (G : ℂ → ℂ) (hG : ContinuousOn G D18.U) (A B : ℝ) (ha : 1 ≤ A) (hab : A ≤ B) :
    GeoR29.piece G B - GeoR29.piece G A =
      ∫ x in GeoR29.left..GeoR29.right, ∫ y in A..B, G (D18.xy x y) := by
  unfold GeoR29.piece
  rw [← intervalIntegral.integral_sub (inner_integrable G hG B (ha.trans hab))
    (inner_integrable G hG A ha)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le FloorR29.ordered] at hx
  have slice (Y : ℝ) (hY : 1 ≤ Y) :
      IntervalIntegrable (fun u ↦ G (D18.xy x u)) volume (GeoR29.base x) Y := by
    have hle : GeoR29.base x ≤ Y := (Lemma01.bot_le_one x).trans hY
    apply ContinuousOn.intervalIntegrable_of_Icc hle
    have hc : Continuous (D18.xy x) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    apply hG.comp' hc.continuousOn
    intro u hu
    simpa [D18.U, D18.xy] using lt_of_lt_of_le (FloorR29.bpos x hx) hu.1
  exact intervalIntegral.integral_interval_sub_left (slice B (ha.trans hab)) (slice A ha)

#print axioms diff

end Lemma34
end R29
end GoldbachBelowTwo.Hydra051.Independent
