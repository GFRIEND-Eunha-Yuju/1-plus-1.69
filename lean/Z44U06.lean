import CommonR43
import Operator10
import SelectedR42
import PhaseR42
import PairedR41
import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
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
namespace R44
open R43
open R42
open R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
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
namespace Lemma06

/-- Reindex the orthonormal family, conjugating the second factor in the integral. -/
theorem orth_reindex {q : ℕ} {ι : Type} (F : ι → ℍ → ℂ)
    (m : ∀ i, MemLp (F i) 2 (areaAt q))
    (o : Orthonormal ℂ (fun i ↦ (m i).toLp (F i))) (p : ℕ ≃ ι) :
    ∀ i j, (∫ z, F (p i) z * conj (F (p j) z) ∂areaAt q) = if i = j then 1 else 0 := by
  intro i j
  calc
    _ = inner ℂ ((m (p j)).toLp (F (p j))) ((m (p i)).toLp (F (p i))) := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(m (p i)).coeFn_toLp, (m (p j)).coeFn_toLp] with z hi hj
      rw [hi, hj, RCLike.inner_apply]
    _ = (if j = i then 1 else 0) := orthonormal_iff_ite.mp (o.comp p p.injective) j i
    _ = _ := if_congr eq_comm rfl rfl

/-- The inclusion of the submodule preserves the orthonormality of its Hilbert basis. -/
theorem orth_of_basis {q : ℕ} {ι : Type} (F : ι → ℍ → ℂ)
    (m : ∀ i, MemLp (F i) 2 (areaAt q))
    (A : Submodule ℂ (Lp ℂ 2 (areaAt q))) (u : HilbertBasis ι ℂ A)
    (h : ∀ i, (m i).toLp (F i) = (u i).val) :
    Orthonormal ℂ (fun i ↦ (m i).toLp (F i)) := by
  rw [funext h]
  exact u.orthonormal.comp_linearIsometry A.subtypeₗᵢ

/-- A Hilbert basis makes its submodule complete, so the ambient closed span equals it. -/
theorem span_of_basis {q : ℕ} {ι : Type} (F : ι → ℍ → ℂ)
    (m : ∀ i, MemLp (F i) 2 (areaAt q))
    (A : Submodule ℂ (Lp ℂ 2 (areaAt q))) (u : HilbertBasis ι ℂ A)
    (h : ∀ i, (m i).toLp (F i) = (u i).val) :
    (Submodule.span ℂ (Set.range fun i ↦ (m i).toLp (F i))).topologicalClosure = A := by
  have hc : IsComplete (A : Set (Lp ℂ 2 (areaAt q))) :=
    completeSpace_coe_iff_isComplete.mp u.repr.toIsometryEquiv.completeSpace
  rw [funext h]
  change (Submodule.span ℂ (Set.range (A.subtype ∘ u))).topologicalClosure = A
  rw [Set.range_comp, ← Submodule.map_span]
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (A.map_subtype_le _) hc.isClosed) ?_
  have hd := Submodule.topologicalClosure_map A.subtypeL (Submodule.span ℂ (Set.range u))
  rw [Submodule.toLinearMap_subtypeL, u.dense_span, Submodule.map_subtype_top] at hd
  exact hd

#print axioms orth_reindex
#print axioms orth_of_basis
#print axioms span_of_basis

end Lemma06
end R44
end GoldbachBelowTwo.Hydra051.Independent
