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
namespace Lemma01

def bot (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

private theorem radicand_bound (x : ℝ) (hx : x ∈ Set.Icc (-(1 / 2)) (1 / 2)) :
    3 / 4 ≤ 1 - x ^ 2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]

theorem half_le_bot (x : ℝ) (hx : x ∈ Set.Icc (-(1 / 2)) (1 / 2)) : 1 / 2 ≤ bot x := by
  apply Real.le_sqrt_of_sq_le
  linarith only [radicand_bound x hx]

theorem bot_pos (x : ℝ) (hx : x ∈ Set.Icc (-(1 / 2)) (1 / 2)) : 0 < bot x :=
  lt_of_lt_of_le (by norm_num) (half_le_bot x hx)

theorem bot_le_one (x : ℝ) : bot x ≤ 1 :=
  Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg x))

theorem bot_sq (x : ℝ) (hx : x ∈ Set.Icc (-(1 / 2)) (1 / 2)) : bot x ^ 2 = 1 - x ^ 2 :=
  Real.sq_sqrt (by linarith only [radicand_bound x hx])

theorem bot_cont : Continuous bot := by
  unfold bot
  fun_prop

theorem bot_neg (x : ℝ) : bot (-x) = bot x := by
  simp only [bot, neg_sq]

theorem bot_slope (x : ℝ) (hx : x ∈ Set.Icc (-(1 / 2)) (1 / 2)) :
    HasDerivAt bot (-x / bot x) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
  have hpos : 0 < 1 - x ^ 2 := by linarith only [radicand_bound x hx]
  have hs : HasDerivAt bot (-(2 * x) / (2 * bot x)) x := hd.sqrt hpos.ne'
  rwa [← mul_neg, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at hs

theorem bot_slope_cont :
    ContinuousOn (fun x : ℝ ↦ -x / bot x) (Set.Icc (-(1 / 2)) (1 / 2)) :=
  continuous_id.neg.continuousOn.div bot_cont.continuousOn (fun x hx ↦ (bot_pos x hx).ne')

#print axioms half_le_bot
#print axioms bot_pos
#print axioms bot_le_one
#print axioms bot_sq
#print axioms bot_cont
#print axioms bot_neg
#print axioms bot_slope
#print axioms bot_slope_cont

end Lemma01
end R29
end GoldbachBelowTwo.Hydra051.Independent
