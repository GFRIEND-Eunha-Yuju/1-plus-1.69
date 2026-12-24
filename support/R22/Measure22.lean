import Tess22
import T01
import T04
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
namespace R22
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
namespace Measure22
open Review208 Core22 Piece06
variable {q : ℕ} [NeZero q] {σ : SL2R}

def strip : Set ℍ := {z | z.re ∈ Ico (0:ℝ) 1}
theorem measurable_strip : MeasurableSet strip :=
  UpperHalfPlane.continuous_re.measurable measurableSet_Ico

theorem slice (hσ : IsScalingMatrix q σ) :
    (volume : Measure ℍ) = Measure.sum (fun p : Cosets hσ × ℤ =>
      ((areaAt q).map (chart hσ p.1)).map (T_zpow_equiv p.2)) := by
  refine (Tess22.tiling hσ).symm.trans ?_
  congr 1
  funext i
  rw [Measure.map_map (T_zpow_equiv i.2).measurable (chart hσ i.1).measurable]
  rfl

theorem law (q : ℕ) [NeZero q] (b : Bool) : Push21.HeightLaw q b := by
  let hσ := Period21.valid (q := q) b
  have t := Piece04.sum_map_eq_map_restrict_of_unique_tile
    (fun i => (areaAt q).map (chart hσ i)) T_zpow_equiv (fun z : ℍ => z.im)
      volume strip UpperHalfPlane.continuous_im.measurable
      (fun j x => T_zpow_im x j) (slice hσ) measurable_strip existsUnique_T_zpow_re_mem_Ico
  unfold Push21.HeightLaw
  refine Eq.trans ?_ (t.trans Piece01.map_im_strip)
  congr 1
  funext i
  rw [Measure.map_map UpperHalfPlane.continuous_im.measurable (chart hσ i).measurable]
  rfl

theorem diagonal (q : ℕ) [NeZero q] (n : ℕ) (hn : 0 < n) (b : Bool) :
    Surface21.Unfold q n b := Height21.unfold_tiles hn (Push21.tiles (law q b))

theorem square (q : ℕ) [NeZero q] (n : ℕ) (hn : 0 < n) (b : Bool) :
    Period21.Strip q n b := Surface21.strip (diagonal q n hn b)
#print axioms slice
#print axioms law
#print axioms diagonal
#print axioms square
end Measure22
end R22
end GoldbachBelowTwo.Hydra051.Independent
