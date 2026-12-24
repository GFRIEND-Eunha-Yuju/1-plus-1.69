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
namespace Lemma07
open GeoR29 PlaneR28

theorem sideDer {X : ℂ → ℂ} (hx : ContDiffOn ℝ ∞ X D18.U) (Y x t : ℝ)
    (hb : HasDerivAt GeoR29.base (GeoR29.slope x) x) (hp : 0 < (GeoR29.z Y x t).im) :
    HasDerivAt (fun u ↦ GeoR29.side X Y u t) (GeoR29.sideX X Y x t) x := by
  have hy : HasDerivAt (fun u ↦ GeoR29.y Y u t) ((1 - t) * slope x) x := by
    rw [show (1 - t) * slope x = slope x + -slope x * t by ring]
    exact hb.add ((hb.const_sub Y).mul_const t)
  have hr : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have hz : HasDerivAt (fun u ↦ GeoR29.z Y u t) (1 + ((1 - t) * slope x) • Complex.I) x := by
    rw [Complex.real_smul]
    exact hr.add (hy.ofReal_comp.mul_const Complex.I)
  have hm : GeoR29.z Y x t ∈ D18.U := hp
  have hd := (hx.contDiffAt (D18.openU.mem_nhds hm)).differentiableAt (by simp)
  have hc := hd.hasFDerivAt.comp_hasDerivAt x hz
  rw [map_add, map_smul, Complex.real_smul] at hc
  have ha := (hb.const_sub Y).ofReal_comp
  rw [Complex.ofReal_neg] at ha
  exact ha.mul hc

#print axioms sideDer
end Lemma07
end R29
end GoldbachBelowTwo.Hydra051.Independent
