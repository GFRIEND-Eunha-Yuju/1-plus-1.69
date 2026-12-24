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

namespace Piece27

variable {ι : Type*}

/-- On the positive half-line, a common finite support suffices to integrate a weighted
outer sum term by term, even when the index type is uncountable. -/
theorem integral_tsum_mul_of_finset (a : ι → ℂ) (P : ι → ℝ → ℂ) (s : Finset ι)
    (H : ∀ i ∉ s, ∀ y > 0, P i y = 0)
    (hi : ∀ i, IntegrableOn (P i) (Ioi 0)) :
    (∫ y in Ioi (0 : ℝ), (∑' i, a i * P i y)) =
      ∑' i, a i * (∫ y in Ioi (0 : ℝ), P i y) := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), ∑ i ∈ s, a i * P i y := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      apply tsum_eq_sum
      intro i his
      rw [H i his y hy, mul_zero]
    _ = ∑ i ∈ s, ∫ y in Ioi (0 : ℝ), a i * P i y :=
      integral_finsetSum s (f := fun i y ↦ a i * P i y)
        (fun i _ ↦ Integrable.const_mul (hi i) (a i))
    _ = ∑ i ∈ s, a i * (∫ y in Ioi (0 : ℝ), P i y) := by
      simp only [integral_const_mul]
    _ = _ := by
      symm
      apply tsum_eq_sum
      intro i his
      have hz : (∫ y in Ioi (0 : ℝ), P i y) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero (H i his)
      rw [hz, mul_zero]

/-- The same exchange with the factor 1/y² outside the sum. Only the quotients
need to be integrable. -/
theorem integral_tsum_mul_div_sq_of_finset (a : ι → ℂ) (F : ι → ℝ → ℂ) (s : Finset ι)
    (H : ∀ i ∉ s, ∀ y > 0, F i y = 0)
    (hi : ∀ i, IntegrableOn (fun y ↦ F i y / (y : ℂ) ^ 2) (Ioi 0)) :
    (∫ y in Ioi (0 : ℝ), (∑' i, a i * F i y) / (y : ℂ) ^ 2) =
      ∑' i, a i * (∫ y in Ioi (0 : ℝ), F i y / (y : ℂ) ^ 2) := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), ∑' i, a i * (F i y / (y : ℂ) ^ 2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      dsimp only
      rw [← tsum_div_const]
      exact tsum_congr fun i ↦ mul_div_assoc _ _ _
    _ = _ := by
      refine integral_tsum_mul_of_finset a (fun i y ↦ F i y / (y : ℂ) ^ 2) s ?_ hi
      intro i his y hy
      rw [H i his y hy, zero_div]

#print axioms integral_tsum_mul_of_finset
#print axioms integral_tsum_mul_div_sq_of_finset

end Piece27
end R22
end GoldbachBelowTwo.Hydra051.Independent
