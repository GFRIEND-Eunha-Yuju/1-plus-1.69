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
namespace Lemma17

theorem half_open (F : R28.Lemma42.MomentDI)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (K N : ℝ),
      1 ≤ K → 1/2 ≤ N → ∀ a : ℕ → ℂ,
        F q K N a ≤ C * R28.Lemma42.costDI ε q K N a) :
    R28.Lemma42.EstimateDI F := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  exact ⟨C, fun q _ K hK N hN a ↦ hC q K N hK hN a⟩

#print axioms half_open

/-- Set the open upper endpoint to the first integer strictly above twice N.
The same cut applied to twice n gives the closed lower endpoint. -/
theorem intervals (N : ℝ) (hN : 1/2 ≤ N) :
    ∃ M : ℝ, 1/2 ≤ M ∧ M ≤ 2*N ∧
      ∀ n : ℕ, n ∈ dyadic N ↔ (M ≤ (n : ℝ) ∧ (n : ℝ) < 2*M) := by
  have h0 : 0 ≤ N := by linarith only [hN]
  have h2 : 0 ≤ 2*N := by linarith only [h0]
  let t : ℕ := ⌊2*N⌋₊.succ
  have ht : 2*N < (t : ℝ) := Nat.lt_succ_floor _
  have ht' : (t : ℝ) = (⌊2*N⌋₊ : ℝ) + 1 := Nat.cast_succ _
  refine ⟨(t : ℝ)/2, ?_, ?_, ?_⟩
  · linarith only [ht, hN]
  · linarith only [ht', Nat.floor_le h2, hN]
  intro n
  change n ∈ Finset.Ioc ⌊N⌋₊ ⌊2*N⌋₊ ↔ _
  rw [Finset.mem_Ioc, Nat.floor_lt h0]
  apply and_congr
  · have hcut : 2*N < ((2*n : ℕ) : ℝ) ↔ (t : ℝ) ≤ ((2*n : ℕ) : ℝ) := by
      rw [← Nat.floor_lt h2, Nat.cast_le]
      exact Nat.succ_le_iff.symm
    push_cast at hcut
    constructor
    · intro hn
      have htn := hcut.mp (by linarith only [hn])
      linarith only [htn]
    · intro hn
      have htn := hcut.mpr (by linarith only [hn])
      linarith only [htn]
  · rw [show 2 * ((t : ℝ)/2) = (t : ℝ) by ring, Nat.cast_lt]
    exact Nat.lt_succ_iff.symm

#print axioms intervals

end Lemma17
end R44
end GoldbachBelowTwo.Hydra051.Independent
