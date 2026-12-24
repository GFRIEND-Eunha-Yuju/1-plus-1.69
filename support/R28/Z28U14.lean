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
namespace R28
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
namespace Lemma14

theorem tendsto_level : Tendsto R27.EdgeR27.level atTop atTop := by
  unfold R27.EdgeR27.level
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos (by norm_num) Real.pi_pos)

#print axioms tendsto_level

theorem decay_bound (h : ℝ → ℝ) (hnn : ∀ u, 0 ≤ h u) (B : ℝ) (C : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hh : ∀ u, 2 < u → h u ≤ C * (B * Real.exp (-(u - 2)))) :
    Tendsto (fun n : ℕ ↦ h (R27.EdgeR27.level n)) atTop (𝓝 0) := by
  -- The given upper bound already includes both scalar factors.
  clear hB hC
  have hshift : Tendsto (fun n ↦ R27.EdgeR27.level n - 2) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_level
  have hupper : Tendsto (fun n ↦ C * (B * Real.exp (-(R27.EdgeR27.level n - 2)))) atTop
      (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hshift
    simpa only [Function.comp_def, mul_zero] using (he.const_mul B).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun n ↦ hnn _
  · exact (tendsto_level.eventually (eventually_gt_atTop 2)).mono fun n hn ↦ hh _ hn

#print axioms decay_bound

end Lemma14
end R28
end GoldbachBelowTwo.Hydra051.Independent
