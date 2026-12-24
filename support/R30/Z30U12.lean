import FinalR29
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
namespace R30
open R29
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
namespace Lemma12

/-- A height bound almost everywhere on each tile gives a compact core for level area. -/
lemma compact_core {q : ℕ} [NeZero q] (Y : R29.FanR29.Tile q → ℝ) (D : Set ℍ)
    (h : ∀ i : R29.FanR29.Tile q, ∀ᵐ w : ℍ ∂volume.restrict ModularGroup.fd,
      i.val • w ∈ D → w.im ≤ Y i) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ᵐ z ∂areaAt q, z ∈ D → z ∈ K := by
  let K : R29.FanR29.Tile q → Set ℍ := fun i ↦
    (fun w : ℍ ↦ i.val • w) '' ModularGroup.truncatedFundamentalDomain (Y i)
  refine ⟨⋃ i, K i, isCompact_iUnion ?_, ?_⟩
  · intro i
    have hc : Continuous (fun w : ℍ ↦ i.val • w) :=
      continuous_const_smul (i.val : GL (Fin 2) ℝ)
    exact (ModularGroup.isCompact_truncatedFundamentalDomain (Y i)).image hc
  rw [PairArea58.area_sum (NeZero.pos q), ← Measure.sum_coe_finset, Measure.ae_sum_iff]
  intro i
  have e : MeasurableEmbedding (fun w : ℍ ↦ i.val • w) :=
    measurableEmbedding_const_smul (i.val : GL (Fin 2) ℝ)
  rw [← R6.C7.map_fd i.val, e.ae_map_iff]
  filter_upwards [ae_restrict_mem ModularGroup.isClosed_fd.measurableSet, h i] with w hw hi
  intro hD
  exact Set.mem_iUnion.mpr ⟨i, w, ⟨hw, hi hD⟩, rfl⟩

#print axioms compact_core

end Lemma12
end R30
end GoldbachBelowTwo.Hydra051.Independent
