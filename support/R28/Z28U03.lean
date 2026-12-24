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
namespace Lemma03

theorem h2_lower {E L A t H2 : ℝ} (hA : 0 ≤ A) (hH2 : H2 = 2 * L + 2 * A - 2 * t * E) :
    2 * L - 2 * t * E ≤ H2 := by
  linarith only [hA, hH2]

theorem h2_lower_signed {E L A t H2 : ℝ} (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hH2 : H2 = 2 * L + 2 * A - 2 * t * E) :
    2 * L - 2 * |t| * E ≤ H2 := by
  linarith only [h2_lower hA hH2, mul_le_mul_of_nonneg_right (le_abs_self t) hE]

theorem lower_signed {E L A B D t P H2 L2 : ℝ}
    (hE : 0 ≤ E) (hL : 0 ≤ L) (hA : 0 ≤ A) (_hB : 0 ≤ B) (hD : 0 ≤ D)
    (hP : 0 ≤ A + B + 2 * P)
    (hH2 : H2 = 2 * L + 2 * A - 2 * t * E)
    (hL2 : L2 = 2 * D - 2 * t * L + 2 * B + 4 * P) :
    -(2 * |t| * (1 + |t|)) * E ≤ L2 + (1 + |t|) * H2 := by
  have hgap : 0 ≤ |t| - t := sub_nonneg.mpr (le_abs_self t)
  have hweight : 0 ≤ 1 + |t| := add_nonneg zero_le_one (abs_nonneg t)
  rw [hL2, hH2]
  linarith only [hD, hL, hP, mul_nonneg (abs_nonneg t) hA, mul_nonneg hgap hL,
    mul_nonneg hgap (mul_nonneg hweight hE)]

theorem lower {E L A B D t P H2 L2 : ℝ}
    (hE : 0 ≤ E) (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hP : 0 ≤ A + B + 2 * P)
    (hH2 : H2 = 2 * L + 2 * A - 2 * t * E)
    (hL2 : L2 = 2 * D - 2 * t * L + 2 * B + 4 * P) (ht : 0 ≤ t) :
    -(2 * t * (1 + t)) * E ≤ L2 + (1 + t) * H2 := by
  simpa only [abs_of_nonneg ht] using lower_signed hE hL hA hB hD hP hH2 hL2

#print axioms lower
#print axioms lower_signed
#print axioms h2_lower
#print axioms h2_lower_signed

end Lemma03
end R28
end GoldbachBelowTwo.Hydra051.Independent
