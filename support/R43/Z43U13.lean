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
namespace R43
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
namespace Lemma13
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem low {q n : ℕ} [NeZero q] {T ε : ℝ}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hε : 0 < ε)
    (h : (n : ℝ) ^ (1 + ε / 2) ≤ (q : ℝ) * T ^ 2 +
      ((q : ℝ) * n * T) ^ ε * Real.sqrt (q.gcd n) * Real.sqrt n) :
    T ^ 2 + ((n : ℝ) / 2) ^ (1 + ε / 2) / (q : ℝ) ≤
      2 * R28.Lemma44.reduced q n T ε := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hn0 : (0 : ℝ) ≤ n := zero_le_one.trans (by exact_mod_cast hn)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hhalf : ((n : ℝ) / 2) ^ (1 + ε / 2) ≤ (n : ℝ) ^ (1 + ε / 2) :=
    Real.rpow_le_rpow (by positivity) (half_le_self hn0) (by positivity)
  have hdiv := div_le_div_of_nonneg_right (hhalf.trans h) hq.le
  rw [add_div, mul_div_cancel_left₀ _ hq.ne', mul_div_assoc] at hdiv
  rw [R28.Lemma44.reduced, two_mul]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) hdiv

#print axioms low

theorem h_of_sq {q n : ℕ} {T ε : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hsq : (n : ℝ) ^ 2 ≤ (q : ℝ) * T ^ 2) (hε : ε ≤ 2) :
    (n : ℝ) ^ (1 + ε / 2) ≤ (q : ℝ) * T ^ 2 +
      ((q : ℝ) * n * T) ^ ε * Real.sqrt (q.gcd n) * Real.sqrt n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  calc
    (n : ℝ) ^ (1 + ε / 2) ≤ (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hε])
    _ = (n : ℝ) ^ 2 := Real.rpow_two _
    _ ≤ (q : ℝ) * T ^ 2 := hsq
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

#print axioms h_of_sq

end Lemma13
end R43
end GoldbachBelowTwo.Hydra051.Independent
