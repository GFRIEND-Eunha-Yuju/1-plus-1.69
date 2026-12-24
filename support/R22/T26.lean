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
namespace R22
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

namespace Piece26

/-- The two packet cutoffs give a height-independent modulus bound and a bound on the shift. -/
theorem cutoff (n : ℕ) (hn : 0 < n) (a b c y t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hy : 0 < y)
    (hF : a ≤ 2 * Real.pi * (1 / (c ^ 2 * y * (1 + (t / y) ^ 2))))
    (hH : b ≤ 2 * Real.pi * n * y) :
    c ^ 2 ≤ (4 * Real.pi ^ 2 * (n : ℝ)) / (a * b) ∧
      |t| ≤ Real.sqrt ((2 * Real.pi * y) / (a * c ^ 2)) := by
  have hden : 0 < c ^ 2 * y * (1 + (t / y) ^ 2) := by positivity
  rw [mul_one_div, le_div_iff₀ hden, ← mul_assoc a] at hF
  have hcoef : 0 ≤ a * (c ^ 2 * y) := by positivity
  constructor
  · have hbase : a * (c ^ 2 * y) ≤ 2 * Real.pi :=
      (le_mul_of_one_le_right hcoef (le_add_of_nonneg_right (sq_nonneg (t / y)))).trans hF
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    apply (le_div_iff₀ (mul_pos ha hb)).2
    calc
      c ^ 2 * (a * b) = (a * c ^ 2) * b := by ring
      _ ≤ (a * c ^ 2) * (2 * Real.pi * n * y) := mul_le_mul_of_nonneg_left hH (by positivity)
      _ = a * (c ^ 2 * y) * (2 * Real.pi * n) := by ring
      _ ≤ 2 * Real.pi * (2 * Real.pi * n) :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = 4 * Real.pi ^ 2 * n := by ring
  · have hsq : a * (c ^ 2 * y) * (t / y) ^ 2 ≤ 2 * Real.pi :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hcoef).trans hF
    apply Real.abs_le_sqrt
    apply (le_div_iff₀ (mul_pos ha (pow_pos hc 2))).2
    calc
      t ^ 2 * (a * c ^ 2) = (t / y * y) ^ 2 * (a * c ^ 2) := by rw [div_mul_cancel₀ t hy.ne']
      _ = a * (c ^ 2 * y) * (t / y) ^ 2 * y := by ring
      _ ≤ 2 * Real.pi * y := mul_le_mul_of_nonneg_right hsq hy.le

#print axioms cutoff

end Piece26
end R22
end GoldbachBelowTwo.Hydra051.Independent
