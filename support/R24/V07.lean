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
namespace R24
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

namespace Unit07

/-- Split the positive mixed phase while retaining the negative character in X. -/
theorem phase_split {y : ℝ} (hy : 0 < y) (n : ℕ) {s X : ℝ} (A D Y : ℝ)
    (hs : s = (X + D) / y) :
    Complex.exp (((((2 * Real.pi * Y + 2 * Real.pi * (n : ℝ) * y) * s) : ℝ) : ℂ) *
      Complex.I) * (eAdd (A - s * Y) * eAdd (-(n : ℝ) * X)) =
      eAdd A * eAdd ((n : ℝ) * (X + D)) * eAdd (-(n : ℝ) * X) := by
  have hangle :
      (2 * Real.pi * Y + 2 * Real.pi * (n : ℝ) * y) * s +
          2 * Real.pi * (A - s * Y) =
        2 * Real.pi * A + 2 * Real.pi * ((n : ℝ) * (X + D)) := by
    rw [← (eq_div_iff hy.ne').mp hs]
    ring
  have he (x : ℝ) : eAdd x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    unfold eAdd
    apply congrArg Complex.exp
    push_cast
    ring
  rw [← mul_assoc]
  apply congrArg (fun z : ℂ => z * eAdd (-(n : ℝ) * X))
  rw [he, he, he, ← Complex.exp_add, ← Complex.exp_add,
    ← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, hangle]

#print axioms phase_split

end Unit07
end R24
end GoldbachBelowTwo.Hydra051.Independent
