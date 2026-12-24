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
namespace Lemma16

/-- Restrict the test coefficients to the dyadic interval without changing the constant. -/
theorem estimate_fin (F : R28.Lemma42.MomentDI)
    (loc : ∀ (q : ℕ) [NeZero q] (K N : ℝ) (a b : ℕ → ℂ),
      (∀ n ∈ dyadic N, a n = b n) → F q K N a = F q K N b) :
    R28.Lemma42.EstimateDI F ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q],
        ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1/2 ≤ N → ∀ a : ℕ → ℂ,
          (∀ n, a n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2*N) →
            F q K N a ≤ C * R28.Lemma42.costDI ε q K N a := by
  constructor
  · intro h ε hε
    obtain ⟨C, bound⟩ := h ε hε
    exact ⟨C, fun q _ K hK N hN a _ ↦ bound q K hK N hN a⟩
  · intro h ε hε
    obtain ⟨C, bound⟩ := h ε hε
    refine ⟨C, ?_⟩
    intro q _ K hK N hN a
    let b : ℕ → ℂ := fun n ↦ if n ∈ dyadic N then a n else 0
    have hab : ∀ n ∈ dyadic N, a n = b n := by
      intro n hn
      simp only [b, ite_eq_left hn]
    have hs : ∀ n, b n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2*N := by
      intro n hn
      have hm : n ∈ dyadic N := by
        by_contra hnm
        exact hn (ite_eq_right hnm)
      change n ∈ Finset.Ioc ⌊N⌋₊ ⌊2*N⌋₊ at hm
      obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hm
      have hN0 : 0 ≤ N := le_trans (by norm_num) hN
      exact ⟨(Nat.floor_lt hN0).mp hl,
        (Nat.le_floor_iff (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN0)).mp hu⟩
    have hc : R28.Lemma42.costDI ε q K N a = R28.Lemma42.costDI ε q K N b := by
      unfold R28.Lemma42.costDI
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      rw [hab n hn]
    rw [loc q K N a b hab, hc]
    exact bound q K hK N hN b hs

theorem holSum_loc (D : R9.Original.Bases) (q : ℕ) [NeZero q] (K N : ℝ)
    (a b : ℕ → ℂ) (hab : ∀ n ∈ dyadic N, a n = b n) :
    R42.DuoR42.holSum D q K N a = R42.DuoR42.holSum D q K N b := by
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
  apply Finset.sum_congr rfl
  intro n hn
  rw [hab n hn]

theorem maaSum_loc (D : R9.Original.Bases) (q : ℕ) [NeZero q] (K N : ℝ)
    (a b : ℕ → ℂ) (hab : ∀ n ∈ dyadic N, a n = b n) :
    R42.DuoR42.maaSum D q K N a = R42.DuoR42.maaSum D q K N b := by
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
  apply Finset.sum_congr rfl
  intro n hn
  rw [hab n hn]

#print axioms estimate_fin
#print axioms holSum_loc
#print axioms maaSum_loc

end Lemma16
end R44
end GoldbachBelowTwo.Hydra051.Independent
