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

namespace Lemma03

/-- Young's inequality for the real part of a complex product, summed over a finite set. -/
private theorem sum_cross_le {α : Type} (s : Finset α) (x y : α → ℂ) :
    2 * (∑ i ∈ s, x i * y i).re ≤ (∑ i ∈ s, ‖x i‖ ^ 2) + ∑ i ∈ s, ‖y i‖ ^ 2 := by
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := Complex.re_le_norm (x i * y i)
  rw [norm_mul] at h
  linarith only [h, sq_nonneg (‖x i‖ - ‖y i‖)]

/-- The discrete and weighted integral cross terms are bounded by the two energies. -/
theorem cross_le {ι : Type} [Fintype ι] (a d : ℕ → ℂ) (b e : ℝ → ι → ℂ)
    (μ : Measure ℝ) (M : ℕ) (hb : ∀ j, MemLp (fun t ↦ b t j) 2 μ)
    (he : ∀ j, MemLp (fun t ↦ e t j) 2 μ) {c : ℝ} (hc : 0 ≤ c) :
    2 * ((∑ i ∈ Finset.range M, a i * d i) +
      (c : ℂ) * (∫ t, ∑ j, b t j * e t j ∂μ)).re ≤
    ((∑ i ∈ Finset.range M, ‖a i‖ ^ 2) + c * (∫ t, ∑ j, ‖b t j‖ ^ 2 ∂μ)) +
    ((∑ i ∈ Finset.range M, ‖d i‖ ^ 2) + c * (∫ t, ∑ j, ‖e t j‖ ^ 2 ∂μ)) := by
  have hp : Integrable (fun t ↦ ∑ j, b t j * e t j) μ :=
    integrable_finsetSum Finset.univ (f := fun j t ↦ b t j * e t j)
      fun j _ ↦ (hb j).integrable_mul (he j)
  have hB : Integrable (fun t ↦ ∑ j, ‖b t j‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ (f := fun j t ↦ ‖b t j‖ ^ 2)
      fun j _ ↦ (hb j).norm.integrable_sq
  have hE : Integrable (fun t ↦ ∑ j, ‖e t j‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ (f := fun j t ↦ ‖e t j‖ ^ 2)
      fun j _ ↦ (he j).norm.integrable_sq
  have hr : (∫ t, ∑ j, b t j * e t j ∂μ).re =
      ∫ t, (∑ j, b t j * e t j).re ∂μ := (integral_re hp).symm
  have hi : 2 * (∫ t, ∑ j, b t j * e t j ∂μ).re ≤
      (∫ t, ∑ j, ‖b t j‖ ^ 2 ∂μ) + (∫ t, ∑ j, ‖e t j‖ ^ 2 ∂μ) := by
    rw [hr, ← integral_const_mul, ← integral_add hB hE]
    exact integral_mono (hp.re.const_mul 2) (hB.add hE)
      fun t ↦ sum_cross_le Finset.univ (b t) (e t)
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_add, mul_left_comm (2 : ℝ) c]
  exact (add_le_add (sum_cross_le (Finset.range M) a d) (mul_le_mul_of_nonneg_left hi hc)).trans
    (le_of_eq (by rw [mul_add, add_add_add_comm]))

#print axioms cross_le

end Lemma03
end R25
end GoldbachBelowTwo.Hydra051.Independent
