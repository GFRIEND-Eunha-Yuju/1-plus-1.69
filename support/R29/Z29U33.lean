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
namespace Lemma33

/-- Split level area over the fundamental domain, retaining integrability on every tile. -/
lemma area_split {q : ℕ} [NeZero q] {H : ℍ → ℂ} (hH : Integrable H (areaAt q)) :
    (∀ i : FanR29.Tile q, IntegrableOn (fun w : ℍ ↦ H (i.val • w)) ModularGroup.fd) ∧
    (∫ w, H w ∂areaAt q) = ∑ i : FanR29.Tile q, ∫ w in ModularGroup.fd, H (i.val • w) := by
  have harea : areaAt q = ∑ i : FanR29.Tile q,
      Measure.map (fun w : ℍ ↦ i.val • w) (volume.restrict ModularGroup.fd) := by
    rw [PairArea58.area_sum (NeZero.pos q), ← Measure.sum_coe_finset, Measure.sum_fintype]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact (R6.C7.map_fd i.val).symm
  have hm (i : FanR29.Tile q) : Measurable (fun w : ℍ ↦ i.val • w) :=
    (measurableEmbedding_const_smul (i.val : GL (Fin 2) ℝ)).measurable
  rw [harea] at hH ⊢
  have hi := integrable_finsetSum_measure.mp hH
  constructor
  · intro i
    exact (hi i (Finset.mem_univ i)).comp_measurable (hm i)
  · rw [integral_finsetSum_measure hi]
    refine Finset.sum_congr rfl ?_
    intro i h
    exact integral_map (hm i).aemeasurable (hi i h).aestronglyMeasurable

#print axioms area_split

end Lemma33
end R29
end GoldbachBelowTwo.Hydra051.Independent
