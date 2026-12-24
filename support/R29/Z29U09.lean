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
namespace Lemma09

/-- The four integrands in the rectangle identity are continuous on the closed box. -/
theorem continuous_box (X W : ℂ → ℂ) (hX : ContDiffOn ℝ ∞ X D18.U)
    (hW : ContDiffOn ℝ ∞ W D18.U) (Y : ℝ)
    (hp : ∀ x ∈ GeoR29.arc, ∀ t ∈ Set.Icc 0 1, 0 < (GeoR29.z Y x t).im)
    (hb : Continuous GeoR29.base) (hs : ContinuousOn GeoR29.slope GeoR29.arc) :
    ContinuousOn (Function.uncurry (GeoR29.side X Y)) GeoR29.box ∧
    ContinuousOn (Function.uncurry (GeoR29.cap X W Y)) GeoR29.box ∧
    ContinuousOn (Function.uncurry (GeoR29.sideX X Y)) GeoR29.box ∧
    ContinuousOn (Function.uncurry (GeoR29.capT X W Y)) GeoR29.box := by
  have hb' : Continuous (fun p : ℝ × ℝ ↦ GeoR29.base p.1) := hb.comp continuous_fst
  have hd : Continuous (fun p : ℝ × ℝ ↦ Y - GeoR29.base p.1) := continuous_const.sub hb'
  have hy : Continuous (fun p : ℝ × ℝ ↦ GeoR29.y Y p.1 p.2) :=
    hb'.add (hd.mul continuous_snd)
  have hz : ContinuousOn (Function.uncurry (GeoR29.z Y)) GeoR29.box :=
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp hy).mul continuous_const)).continuousOn
  have hm : Set.MapsTo (Function.uncurry (GeoR29.z Y)) GeoR29.box D18.U :=
    fun p h ↦ hp p.1 h.1 p.2 h.2
  have hx := hX.continuousOn.comp' hz hm
  have hw := hW.continuousOn.comp' hz hm
  have hxx := (PlaneR28.sd hX 1).continuousOn.comp' hz hm
  have hxy := (PlaneR28.sd hX Complex.I).continuousOn.comp' hz hm
  have hwy := (PlaneR28.sd hW Complex.I).continuousOn.comp' hz hm
  have hs' : ContinuousOn (fun p : ℝ × ℝ ↦ GeoR29.slope p.1) GeoR29.box :=
    hs.comp' continuous_fst.continuousOn (fun _ h ↦ h.1)
  have ht : Continuous (fun p : ℝ × ℝ ↦ 1 - p.2) := continuous_const.sub continuous_snd
  have a := (Complex.continuous_ofReal.comp hd).continuousOn (s := GeoR29.box)
  have b := Complex.continuous_ofReal.comp_continuousOn' hs'
  have c := Complex.continuous_ofReal.comp_continuousOn' (ht.continuousOn.mul hs')
  exact ⟨a.mul hx, hw.sub (c.mul hx),
    (b.neg.mul hx).add (a.mul (hxx.add (c.mul hxy))),
    ((a.mul hwy).add (b.mul hx)).sub (c.mul (a.mul hxy))⟩

#print axioms continuous_box

end Lemma09
end R29
end GoldbachBelowTwo.Hydra051.Independent
