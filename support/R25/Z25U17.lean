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

namespace Lemma17

/-- Complex conjugation preserves smoothness, invariance, the bound and all cusp means. -/
theorem conjugate_cusp (q : ℕ) [NeZero q] (C : Spatial.CuspBasis q) (i : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((fun z ↦ conj (C.form i z)) ∘ ↑UpperHalfPlane.ofComplex)
      {z : ℂ | 0 < z.im} ∧
    Invar q (fun z ↦ conj (C.form i z)) ∧
    (∃ B, ∀ z, ‖conj (C.form i z)‖ ≤ B) ∧
    ∀ σ : SL2R, IsScalingMatrix q σ → ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0 : ℝ)..1, conj (C.form i (σ • hpt x y hy))) = 0 := by
  have h := C.eig i
  refine ⟨Complex.conjCLE.contDiff.comp_contDiffOn h.eig.sm, ?_, ?_, ?_⟩
  · intro γ hγ z
    exact congrArg (conj : ℂ → ℂ) (h.inv γ hγ z)
  · obtain ⟨B, hB⟩ := h.bound
    exact ⟨B, fun z ↦ by simpa only [Complex.norm_conj] using hB z⟩
  · intro σ hσ y hy
    -- Every scaling matrix gives the same cusp as a chart, up to a horizontal shift.
    let s : Review205.Seeds q := ⟨Review205.orbit q σ, σ, hσ, rfl⟩
    obtain ⟨j, hj⟩ := (seed_bijective q).2 s
    have e : Review205.orbit q (chart j) = Review205.orbit q σ := congrArg Subtype.val hj
    obtain ⟨t, act⟩ := R7.move (NeZero.pos q) h.inv e
    let F : ℝ → ℂ := fun x ↦ C.form i (chart j • hpt x y hy)
    have per : Function.Periodic F 1 := by
      intro x
      have ht : Review205.shift 1 • hpt x y hy = hpt (x + 1) y hy :=
        Review208.line_shift hy x 1
      unfold F
      rw [← ht]
      exact R7.shifted _ (chart_ok j).1 h.inv _
    have shift (x : ℝ) : Review205.shift t • hpt x y hy = hpt (x + t) y hy :=
      Review208.line_shift hy x t
    have mean : (∫ x in (0 : ℝ)..1, F x) = 0 := h.mean j y hy
    rw [intervalIntegral.intervalIntegral_conj]
    simp only [act, shift]
    change conj (∫ x in (0 : ℝ)..1, F (x + t)) = 0
    rw [intervalIntegral.integral_comp_add_right F, zero_add, add_comm (1 : ℝ) t,
      per.intervalIntegral_add_eq t 0, zero_add, mean, map_zero]

/-- The diagonal Gram identity supplies the remaining L² premise of Parseval. -/
theorem conjugate_memLp (q : ℕ) [NeZero q] (C : Spatial.CuspBasis q) (i : ℕ) :
    MemLp (fun z ↦ conj (C.form i z)) 2 (areaAt q) := by
  have hc : Continuous (C.form i) := C14.continuous_of_smooth (C.eig i).eig.sm
  have hc' : Continuous (fun z ↦ conj (C.form i z)) := Complex.continuous_conj.comp hc
  apply (memLp_two_iff_integrable_sq_norm hc'.aestronglyMeasurable).mpr
  have hint : Integrable (fun z ↦ C.form i z * conj (C.form i z)) (areaAt q) := by
    by_contra hn
    have h := C.gram i i
    rw [integral_undef hn, ite_eq_left rfl] at h
    exact zero_ne_one h
  simpa only [norm_mul, Complex.norm_conj, pow_two] using hint.norm

#print axioms conjugate_memLp

#print axioms conjugate_cusp

end Lemma17
end R25
end GoldbachBelowTwo.Hydra051.Independent
