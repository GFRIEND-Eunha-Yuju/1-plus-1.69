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
namespace Lemma19

lemma core_le (d : ℕ) (hd : 0 < d) (w : ℍ) (N : ℕ) :
    Real.log (w.im / d) / (2 * Real.pi) ≤ (N : ℝ) ↔
      w.im ≤ (d : ℝ) * Real.exp (EdgeR27.level N) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [div_le_iff₀ hπ, Real.log_le_iff_le_exp (div_pos w.im_pos hd'),
      div_le_iff₀ hd', EdgeR27.level, mul_comm (N : ℝ) (2 * Real.pi),
      mul_comm (Real.exp _) (d : ℝ)]

#print axioms core_le

lemma core_pos (d : ℕ) (hd : 0 < d) (w : ℍ) :
    0 < Real.log (w.im / d) / (2 * Real.pi) ↔ (d : ℝ) < w.im := by
  simpa only [Nat.cast_zero, EdgeR27.level, mul_zero, Real.exp_zero, mul_one, not_le]
    using (not_congr (core_le d hd w 0))

#print axioms core_pos

end Lemma19
end R30
end GoldbachBelowTwo.Hydra051.Independent
