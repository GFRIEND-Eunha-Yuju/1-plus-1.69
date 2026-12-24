import L01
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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace L10

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A : ι → ι → ℂ)
  (hA : ∀ i j, ∑ k, A i k * conj (A j k) = if i = j then 1 else 0)
  (U V : ι → ℕ → ℂ) (σ : ℕ → ℂ)
  (hV : ∀ n > 0, ∀ i, V i n = σ n * ∑ j, A i j * U j n)

include hA hV

/-- A fixed rotation on positive modes transfers the twist to the Fourier weights. -/
theorem moment (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (u : ℕ → ℂ) :
    ∑ i, ‖∑ n ∈ s, u n * V i n‖ ^ 2 =
      ∑ i, ‖∑ n ∈ s, (u n * σ n) * U i n‖ ^ 2 := by
  have cols := L01.columns_of_rows A (by
    intro i j
    by_cases hij : i = j <;> simpa [hij] using hA i j)
  rw [← L01.energy A (fun j ↦ ∑ n ∈ s, (u n * σ n) * U j n) cols]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ?_
  symm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hV n (hs n hn) i, ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

/-- Keep the real factor next to the original weight on both sides, before the twist. -/
theorem moment_real_before_twist (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    (u : ℕ → ℂ) (b : ℕ → ℝ) :
    ∑ i, ‖∑ n ∈ s, u n * (b n : ℂ) * V i n‖ ^ 2 =
      ∑ i, ‖∑ n ∈ s, (u n * (b n : ℂ) * σ n) * U i n‖ ^ 2 :=
  moment A hA U V σ hV s hs (fun n ↦ u n * (b n : ℂ))

/-- Equivalently, normalize the twisted weight on the right. -/
theorem moment_real (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (u : ℕ → ℂ) (b : ℕ → ℝ) :
    ∑ i, ‖∑ n ∈ s, u n * (b n : ℂ) * V i n‖ ^ 2 =
      ∑ i, ‖∑ n ∈ s, (u n * σ n) * (b n : ℂ) * U i n‖ ^ 2 := by
  have swap (n : ℕ) : u n * (b n : ℂ) * σ n = u n * σ n * (b n : ℂ) :=
    mul_right_comm _ _ _
  simpa only [swap] using moment_real_before_twist A hA U V σ hV s hs u b

/-- Specialization in the coefficient grouping of the normalized holomorphic columns. -/
theorem moment_hol (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (u : ℕ → ℂ) (k : Weights false) :
    ∑ i, ‖∑ n ∈ s, u n * (H11.scale k n * V i n)‖ ^ 2 =
      ∑ i, ‖∑ n ∈ s, (u n * σ n) * (H11.scale k n * U i n)‖ ^ 2 := by
  simpa only [H11.scale, mul_assoc] using
    moment_real A hA U V σ hV s hs u (fun n ↦ (n : ℝ) ^ (-(((k.val : ℝ) - 1) / 2)))

#print axioms moment
#print axioms moment_real_before_twist
#print axioms moment_real
#print axioms moment_hol

end L10
end R15
end GoldbachBelowTwo.Hydra051.Independent
