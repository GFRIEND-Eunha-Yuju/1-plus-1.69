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
namespace Lemma21

open R18.ClassicalTrace
attribute [local instance] Incident.fin

variable {q : ℕ} [NeZero q] {J : Incident q}

/-- The sum of horizontal row averages at one cusp is continuous in the height parameter. -/
lemma horizontal_cont (P : FanR29.Fans J) (l : J.ι) {H : ℍ → ℂ} (hc : Continuous H) :
    Continuous (fun u : ℝ ↦
      ∑ k : Fin (P.n l), StripR29.rowAvg P H (P.e ⟨l, k⟩) u) := by
  refine continuous_finsetSum _ fun k _ ↦ ?_
  exact R29.Lemma43.row_cont_xy hc (P.e ⟨l, k⟩).val (FanR29.wid P (P.e ⟨l, k⟩)) (P.pos _)

#print axioms horizontal_cont

/-- Group the tower increment by cusp and integrate each finite row sum. -/
lemma tower_diff (P : FanR29.Fans J) {H : ℍ → ℂ} (hc : Continuous H) (N : ℕ) :
    StackR29.tower P H N - StackR29.tower P H 0 =
      ∑ l : J.ι, ∫ u in (0 : ℝ)..N, StripR29.weight u *
        ∑ k : Fin (P.n l), StripR29.rowAvg P H (P.e ⟨l, k⟩) u := by
  have hw : Continuous StripR29.weight := by
    unfold StripR29.weight
    fun_prop
  have hRow : ∀ i, Continuous (StripR29.rowAvg P H i) :=
    fun i ↦ R29.Lemma43.row_cont_xy hc i.val (FanR29.wid P i) (P.pos _)
  unfold StackR29.tower
  rw [← Finset.sum_sub_distrib]
  refine R29.Lemma20.regroup P.e _ _ ?_
  intro l
  simp_rw [StripR29.delta P hc _ (Nat.zero_le N), Nat.cast_zero]
  exact R29.Lemma39.param_sum 0 N StripR29.weight
    (fun k : Fin (P.n l) ↦ StripR29.rowAvg P H (P.e ⟨l, k⟩)) hw (fun k ↦ hRow _)

#print axioms tower_diff

end Lemma21
end R30
end GoldbachBelowTwo.Hydra051.Independent
