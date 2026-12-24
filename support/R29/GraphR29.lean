import FloorR29
import Z29U02
import Z29U03
import Z29U07
import Z29U08
import Z29U09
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
namespace GraphR29
open GeoR29 PlaneR28 FloorR29
theorem graph (X W : ℂ → ℂ) (hX : ContDiffOn ℝ ∞ X D18.U) (hW : ContDiffOn ℝ ∞ W D18.U)
    (Y : ℝ) (hY : 1 ≤ Y) :
    piece (fun v => dir 1 X v + dir Complex.I W v) Y =
      (∫ t in (0:ℝ)..1, GeoR29.side X Y GeoR29.right t - GeoR29.side X Y GeoR29.left t) +
      (∫ x in GeoR29.left..GeoR29.right, cap X W Y x 1 - cap X W Y x 0) := by
  obtain ⟨ha,hb,hax,hbt⟩ := Lemma09.continuous_box X W hX hW Y (zpos hY)
    Lemma01.bot_cont Lemma01.bot_slope_cont
  rw [FloorR29.spread]
  refine Lemma03.rectangle _ _ ordered _ _ _ _ ha hb hax hbt
    (Lemma02.horizontal _ _ ordered _ _ hax ha ?_) ?_
  · exact fun x hx t ht => Lemma07.sideDer hX Y x t (Lemma01.bot_slope x hx) (zpos hY x hx t ht)
  · exact fun x hx t ht => Lemma08.capDer hX hW Y x t (zpos hY x hx t ht)
#print axioms graph
end GraphR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
