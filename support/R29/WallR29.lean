import GraphR29
import Z29U10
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
namespace WallR29
open GeoR29 PlaneR28 FloorR29
def wall (X : ℂ → ℂ) (Y x : ℝ) := ∫ t in (0:ℝ)..1, GeoR29.side X Y x t

theorem walls {X : ℂ → ℂ} (hX : ContDiffOn ℝ ∞ X D18.U) {Y : ℝ} (hY : 1 ≤ Y) :
    (∫ t in (0:ℝ)..1, GeoR29.side X Y GeoR29.right t - GeoR29.side X Y GeoR29.left t)
      = wall X Y GeoR29.right - wall X Y GeoR29.left := by
  have hc := (Lemma09.continuous_box X X hX hX Y (zpos hY) Lemma01.bot_cont
    Lemma01.bot_slope_cont).1
  have e (x : ℝ) (hx : x ∈ GeoR29.arc) : IntervalIntegrable (GeoR29.side X Y x) volume 0 1 := by
    have ht : Continuous (fun r : ℝ => (x,r)) := continuous_const.prodMk continuous_id
    have hm : MapsTo (fun r : ℝ => (x,r)) (Icc 0 1) GeoR29.box := fun r hr => ⟨hx,hr⟩
    have hs := hc.comp ht.continuousOn hm
    exact hs.intervalIntegrable_of_Icc zero_le_one
  exact intervalIntegral.integral_sub (e _ (right_mem_Icc.mpr FloorR29.ordered))
    (e _ (left_mem_Icc.mpr FloorR29.ordered))

theorem divergence {X W : ℂ → ℂ} (hX : ContDiffOn ℝ ∞ X D18.U)
    (hW : ContDiffOn ℝ ∞ W D18.U) {Y : ℝ} (hY : 1 ≤ Y) :
    piece (fun v => dir 1 X v + dir Complex.I W v) Y =
    (wall X Y GeoR29.right - wall X Y GeoR29.left) +
    (topRow W Y - ∫ x in GeoR29.left..GeoR29.right, GeoR29.rad X W x) := by
  rw [GraphR29.graph X W hX hW Y hY,walls hX hY]
  rw [Lemma10.cap_edge hX hW hY Lemma01.bot_cont Lemma01.bot_slope_cont bpos]
#print axioms divergence
end WallR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
