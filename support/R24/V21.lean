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

namespace Unit21

theorem paired_int {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (B : ℝ → α → ℂ) (X : α → ℂ)
    (hi : Integrable (fun z => conj (X z)) μ)
    (hm : AEStronglyMeasurable (fun p : ℝ × α => B p.1 p.2 * conj (X p.2)) (ν.prod μ))
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ᵐ t ∂ν, ∀ z, X z ≠ 0 → ‖B t z‖ ≤ C) :
    Integrable (fun p : ℝ × α =>
      conj (∫ z, B p.1 z * conj (X z) ∂μ) * (B p.1 p.2 * conj (X p.2))) (ν.prod μ) := by
  have hm₁ : AEStronglyMeasurable
      (fun p : ℝ × α ↦ conj (∫ z, B p.1 z * conj (X z) ∂μ)) (ν.prod μ) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hm.integral_prod_right').comp_fst
  have hdom : Integrable
      (fun p : ℝ × α ↦ C * (∫ z, ‖X z‖ ∂μ) * C * ‖conj (X p.2)‖) (ν.prod μ) :=
    (hi.norm.const_mul (C * (∫ z, ‖X z‖ ∂μ) * C)).comp_snd ν
  refine hdom.mono' (hm₁.mul hm) ?_
  have hp : ∀ᵐ p ∂ν.prod μ, ∀ z, X z ≠ 0 → ‖B p.1 z‖ ≤ C :=
    Measure.quasiMeasurePreserving_fst.ae hb
  filter_upwards [hp] with p ht
  have hpoint (z : α) : ‖B p.1 z * conj (X z)‖ ≤ C * ‖conj (X z)‖ := by
    by_cases hz : X z = 0
    · simp [hz]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ht z hz) (norm_nonneg _)
  have hint : ‖∫ z, B p.1 z * conj (X z) ∂μ‖ ≤ C * (∫ z, ‖X z‖ ∂μ) := by
    calc
      _ ≤ ∫ z, C * ‖conj (X z)‖ ∂μ :=
        norm_integral_le_of_norm_le (hi.norm.const_mul C) (Eventually.of_forall hpoint)
      _ = _ := by simp only [integral_const_mul, Complex.norm_conj]
  rw [norm_mul, Complex.norm_conj, mul_assoc (C * (∫ z, ‖X z‖ ∂μ))]
  exact mul_le_mul hint (hpoint p.2) (norm_nonneg _)
    (mul_nonneg hc (integral_nonneg fun _ ↦ norm_nonneg _))

#print axioms paired_int

end Unit21
end R24
end GoldbachBelowTwo.Hydra051.Independent
