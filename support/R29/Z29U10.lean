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
namespace Lemma10

variable {X W : ℂ → ℂ} {Y : ℝ}

private theorem row_continuousOn {F : ℂ → ℂ} {b : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F D18.U) (hb : Continuous b)
    (hp : ∀ x ∈ GeoR29.arc, 0 < b x) :
    ContinuousOn (fun x ↦ F (D18.xy x (b x))) GeoR29.arc := by
  have hc : Continuous (fun x ↦ D18.xy x (b x)) :=
    Complex.continuous_ofReal.add
      ((Complex.continuous_ofReal.comp hb).mul continuous_const)
  apply hF.continuousOn.comp hc.continuousOn
  intro x hx
  change 0 < ((x : ℂ) + (b x : ℂ) * Complex.I).im
  simpa using hp x hx

theorem rad_integrable (hX : ContDiffOn ℝ ∞ X D18.U) (hW : ContDiffOn ℝ ∞ W D18.U)
    (hb : Continuous GeoR29.base) (hs : ContinuousOn GeoR29.slope GeoR29.arc)
    (hp : ∀ x ∈ GeoR29.arc, 0 < GeoR29.base x) :
    IntegrableOn (GeoR29.rad X W) GeoR29.arc := by
  have hs' : ContinuousOn (fun x ↦ (GeoR29.slope x : ℂ)) GeoR29.arc :=
    Complex.continuous_ofReal.comp_continuousOn hs
  have hr : ContinuousOn (GeoR29.rad X W) GeoR29.arc :=
    (row_continuousOn hW hb hp).sub (hs'.mul (row_continuousOn hX hb hp))
  exact hr.integrableOn_Icc

#print axioms rad_integrable

theorem cap_edge (hX : ContDiffOn ℝ ∞ X D18.U) (hW : ContDiffOn ℝ ∞ W D18.U)
    (hY : 1 ≤ Y)
    (hb : Continuous GeoR29.base) (hs : ContinuousOn GeoR29.slope GeoR29.arc)
    (hp : ∀ x ∈ GeoR29.arc, 0 < GeoR29.base x) :
    (∫ x in GeoR29.left..GeoR29.right, GeoR29.cap X W Y x 1 - GeoR29.cap X W Y x 0) =
      GeoR29.topRow W Y - ∫ x in GeoR29.left..GeoR29.right, GeoR29.rad X W x := by
  have hlr : GeoR29.left ≤ GeoR29.right := by norm_num [GeoR29.left, GeoR29.right]
  have ht : ContinuousOn (fun x ↦ W (D18.xy x Y)) GeoR29.arc :=
    row_continuousOn (b := fun _ ↦ Y) hW continuous_const
      (fun _ _ ↦ lt_of_lt_of_le zero_lt_one hY)
  have hr : IntervalIntegrable (GeoR29.rad X W) volume GeoR29.left GeoR29.right :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (f := GeoR29.rad X W) (μ := volume) hlr).2
      (rad_integrable hX hW hb hs hp)
  unfold GeoR29.topRow
  rw [← intervalIntegral.integral_sub (ht.intervalIntegrable_of_Icc hlr) hr]
  apply intervalIntegral.integral_congr
  intro x _
  have h₁ : GeoR29.y Y x 1 = Y := by
    unfold GeoR29.y
    ring
  have h₀ : GeoR29.y Y x 0 = GeoR29.base x := by simp [GeoR29.y]
  simp [GeoR29.cap, GeoR29.z, h₁, h₀, GeoR29.rad]

#print axioms cap_edge

end Lemma10
end R29
end GoldbachBelowTwo.Hydra051.Independent
