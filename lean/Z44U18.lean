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
namespace Lemma18

/-- Convert a cutoff at most twice the dyadic scale to the bound at that scale. -/
theorem dirichlet (N K ε C : ℝ) (q : ℕ) [NeZero q]
    (hN : 1/2 ≤ N) (hk : 1 ≤ K) (he : 0 < ε) (hc : 0 ≤ C)
    {M : ℝ} (hm : 1/2 ≤ M) (hm2 : M ≤ 2*N) :
    C * (K^2 + M^(1+ε) / (q : ℝ)) ≤
      C * 2^(1+ε) * (K^2 + N^(1+ε) / (q : ℝ)) := by
  have hN0 : 0 ≤ N := le_trans (by norm_num : (0 : ℝ) ≤ 1/2) hN
  have hM0 : 0 ≤ M := le_trans (by norm_num : (0 : ℝ) ≤ 1/2) hm
  have hs : 0 ≤ 1 + ε := add_nonneg zero_le_one he.le
  have htwo : (1 : ℝ) ≤ 2^(1+ε) := Real.one_le_rpow (by norm_num) hs
  have hpow := Real.rpow_le_rpow hM0 hm2 hs
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hN0] at hpow
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [mul_add, ← mul_div_assoc]
  exact add_le_add (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hk) 2) htwo)
    (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg q))

#print axioms dirichlet

/-- The same cutoff conversion with the dyadic coefficient energy retained. -/
theorem dirichlet_sum (N K ε C : ℝ) (q : ℕ) [NeZero q]
    (hN : 1/2 ≤ N) (hk : 1 ≤ K) (he : 0 < ε) (hc : 0 ≤ C)
    {M : ℝ} (hm : 1/2 ≤ M) (hm2 : M ≤ 2*N) (a : ℕ → ℂ) :
    C * (K^2 + M^(1+ε) / (q : ℝ)) * (∑ n ∈ dyadic N, ‖a n‖^2) ≤
      C * 2^(1+ε) * (K^2 + N^(1+ε) / (q : ℝ)) * (∑ n ∈ dyadic N, ‖a n‖^2) := by
  exact mul_le_mul_of_nonneg_right (dirichlet N K ε C q hN hk he hc hm hm2)
    (Finset.sum_nonneg fun n _ => sq_nonneg ‖a n‖)

#print axioms dirichlet_sum

end Lemma18
end R44
end GoldbachBelowTwo.Hydra051.Independent
