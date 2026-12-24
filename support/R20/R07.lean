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
namespace R20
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

namespace R07

/-- The Jacobian cancels the scale in the denominator, even at the totalized value at zero. -/
private lemma scale_div (F : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    (fun r : ℝ ↦ F (r * a) / (r : ℂ)) =
      (fun r : ℝ ↦ a • (F (r * a) / ((r * a : ℝ) : ℂ))) := by
  funext r
  rw [Complex.real_smul, Complex.ofReal_mul, ← mul_div_assoc, mul_comm (a : ℂ) (F (r * a)),
    mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr ha.ne')]

/-- Positive dilation preserves the integral against dx/x on the positive ray. -/
theorem integral_Ioi_mul_right_div (F : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ r in Ioi (0 : ℝ), F (r * a) / (r : ℂ)) =
      ∫ x in Ioi (0 : ℝ), F x / (x : ℂ) := by
  rw [scale_div F ha, integral_smul]
  simpa only [zero_mul] using
    integral_comp_mul_right_Ioi' (fun x : ℝ ↦ F x / (x : ℂ)) 0 ha

/-- Positive dilation preserves integrability against dx/x on the positive ray. -/
theorem integrableOn_Ioi_mul_right_div_iff (F : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ F (r * a) / (r : ℂ)) (Ioi 0) ↔
      IntegrableOn (fun x : ℝ ↦ F x / (x : ℂ)) (Ioi 0) := by
  rw [scale_div F ha]
  refine (integrable_fun_smul_iff ha.ne' (fun r : ℝ ↦ F (r * a) / ((r * a : ℝ) : ℂ))).trans ?_
  simpa only [zero_mul, IntegrableOn] using
    integrableOn_Ioi_comp_mul_right_iff (fun x : ℝ ↦ F x / (x : ℂ)) 0 ha

#print axioms integral_Ioi_mul_right_div
#print axioms integrableOn_Ioi_mul_right_div_iff

end R07
end R20
end GoldbachBelowTwo.Hydra051.Independent
