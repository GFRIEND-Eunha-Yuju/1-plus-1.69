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

namespace Piece23

/-- The real coordinate `s = (X + D) / y` contributes the positive Jacobian `y`. -/
theorem integral_add_div (f : ℝ → ℂ) {y : ℝ} (hy : 0 < y) (D : ℝ) :
    (∫ X : ℝ, f ((X + D) / y)) = (y : ℂ) * (∫ s : ℝ, f s) := by
  calc
    _ = ∫ X : ℝ, f (X / y) := integral_add_right_eq_self (fun X : ℝ ↦ f (X / y)) D
    _ = _ := by rw [Measure.integral_comp_div, abs_of_pos hy, Complex.real_smul]

/-- In off-diagonal coordinates, the inner Jacobian leaves the measure `dy / y`,
which is invariant under `w = b * y`. -/
theorem integral_off_diagonal (F : ℝ → ℝ → ℂ) {b : ℝ} (hb : 0 < b) (D : ℝ) :
    (∫ y in Ioi (0 : ℝ), (∫ X : ℝ, F ((X + D) / y) (b * y)) / (y : ℂ) ^ 2) =
      ∫ w in Ioi (0 : ℝ), (∫ s : ℝ, F s w) / (w : ℂ) := by
  refine Eq.trans ?_ (R20.R07.integral_Ioi_mul_right_div (fun w ↦ ∫ s : ℝ, F s w) hb)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  have hy' : 0 < y := hy
  rw [integral_add_div (fun s ↦ F s (b * y)) hy' D, pow_two,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hy'.ne'), mul_comm b y]

#print axioms integral_add_div
#print axioms integral_off_diagonal

end Piece23
end R22
end GoldbachBelowTwo.Hydra051.Independent
