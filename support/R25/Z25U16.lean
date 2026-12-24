import CuspPatch24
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
namespace R25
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

namespace Lemma16

variable {α : Type} [MeasurableSpace α]

private theorem sum_sq_bound {μ : Measure α} {F G : α → ℂ}
    (hf : MemLp F 2 μ) (hg : MemLp G 2 μ) :
    (∫ z, ‖F z + G z‖ ^ 2 ∂μ) ≤
      2 * (∫ z, ‖F z‖ ^ 2 ∂μ) + 2 * (∫ z, ‖G z‖ ^ 2 ∂μ) := by
  have hF := hf.norm.integrable_sq
  have hG := hg.norm.integrable_sq
  calc
    _ ≤ ∫ z, 2 * (‖F z‖ ^ 2 + ‖G z‖ ^ 2) ∂μ := by
      apply integral_mono (hf.add hg).norm.integrable_sq ((hF.add hG).const_mul (2 : ℝ))
      intro z
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F z) (G z)) 2).trans add_sq_le
    _ = _ := by rw [integral_const_mul, integral_add hF hG, mul_add]

/-- Bound the squared L² distance through an intermediate approximation. -/
theorem triangle_sq (μ : Measure α) (X Y Z : α → ℂ)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ) :
    (∫ z, ‖X z - Z z‖ ^ 2 ∂μ) ≤
      2 * (∫ z, ‖X z - Y z‖ ^ 2 ∂μ) + 2 * (∫ z, ‖Y z - Z z‖ ^ 2 ∂μ) := by
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using sum_sq_bound (hx.sub hy) (hy.sub hz)

/-- Bound the squared L² error of a sum by the errors of its two summands. -/
theorem add_approx (μ : Measure α) (X Y Z W : α → ℂ)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ) (hw : MemLp W 2 μ) :
    (∫ z, ‖(X z + Z z) - (Y z + W z)‖ ^ 2 ∂μ) ≤
      2 * (∫ z, ‖X z - Y z‖ ^ 2 ∂μ) + 2 * (∫ z, ‖Z z - W z‖ ^ 2 ∂μ) := by
  simpa only [Pi.sub_apply, add_sub_add_comm] using sum_sq_bound (hx.sub hy) (hz.sub hw)

#print axioms triangle_sq
#print axioms add_approx

end Lemma16
end R25
end GoldbachBelowTwo.Hydra051.Independent
