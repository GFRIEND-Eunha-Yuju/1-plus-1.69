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
namespace Lemma35

private lemma xy_mem (x y : ℝ) (hy : 1 ≤ y) : D18.xy x y ∈ D18.U := by
  simpa [D18.U, D18.xy] using (zero_lt_one.trans_le hy)

/-- Interchange the two interval integrals on a rectangle above height one. -/
lemma flip (G : ℂ → ℂ) (hG : ContinuousOn G D18.U) (A B : ℝ) (ha : 1 ≤ A) (hab : A ≤ B) :
    (∫ x in GeoR29.left..GeoR29.right, ∫ y in A..B, G (D18.xy x y)) =
      ∫ y in A..B, ∫ x in GeoR29.left..GeoR29.right, G (D18.xy x y) := by
  have hxy : Continuous (fun p : ℝ × ℝ ↦ D18.xy p.1 p.2) := by
    unfold D18.xy
    fun_prop
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ G (D18.xy p.1 p.2))
      (Icc GeoR29.left GeoR29.right ×ˢ Icc A B) :=
    hG.comp' hxy.continuousOn fun p hp ↦ xy_mem p.1 p.2 (ha.trans hp.2.1)
  have hlr : GeoR29.left ≤ GeoR29.right := by norm_num [GeoR29.left, GeoR29.right]
  apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := fun x y ↦ G (D18.xy x y))
  rw [uIoc_of_le hlr, uIoc_of_le hab]
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

#print axioms flip

/-- The horizontal integral is continuous in the height, including both endpoints. -/
lemma continuousOn_inner (G : ℂ → ℂ) (hG : ContinuousOn G D18.U) (A B : ℝ) (ha : 1 ≤ A) :
    ContinuousOn (fun y ↦ ∫ x in GeoR29.left..GeoR29.right, G (D18.xy x y)) (Icc A B) := by
  have hxy : Continuous (fun p : Icc A B × ℝ ↦ D18.xy p.2 p.1.val) := by
    unfold D18.xy
    fun_prop
  have hc := hG.comp_continuous hxy fun p ↦ xy_mem p.2 p.1.val (ha.trans p.1.property.1)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (y : Icc A B) (x : ℝ) ↦ G (D18.xy x y.val))
    hc GeoR29.left GeoR29.right

#print axioms continuousOn_inner

end Lemma35
end R29
end GoldbachBelowTwo.Hydra051.Independent
