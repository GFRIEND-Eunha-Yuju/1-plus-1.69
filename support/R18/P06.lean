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
namespace R18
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
namespace P06

/-- The T17 quadrant selects a unique square root, including at the threshold. -/
theorem branch_eq_spec {a : ℝ} {u : ℂ} (he : 1/4 + u ^ 2 = (a : ℂ))
    (hr : 0 ≤ u.re) (hi : u.im ≤ 0) : u = spec a := by
  have hs : 0 ≤ (spec a).re ∧ (spec a).im ≤ 0 := by
    unfold spec
    split <;> simp [Review207.Scalar216.theta, Real.sqrt_nonneg]
  have hsq : u ^ 2 = spec a ^ 2 := add_left_cancel (he.trans (spec_sq a).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · rw [h, Complex.neg_re] at hr
    rw [h, Complex.neg_im] at hi
    rw [h]
    apply Complex.ext
    · rw [Complex.neg_re]
      linarith only [hr, hs.1]
    · rw [Complex.neg_im]
      linarith only [hi, hs.2]

variable {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q) (w : Bool)
    (t : ℕ → ℂ) (ρ σ : ℕ → ℤ → ℂ)
    (he : ∀ i, 1/4 + t i ^ 2 = (C.ev i : ℂ))
    (hr : ∀ i, 0 ≤ (t i).re) (hi : ∀ i, (t i).im ≤ 0)
    (hρ : ∀ i, B9.Fourier (t i) (ρ i) (C.form i))
    (hσ : ∀ i, B9.Fourier (t i) (σ i) (fun z ↦ C.form i (TwoCusps.chart q w • z)))

include he hr hi hρ hσ

/-- Recover both charts at every nonzero signed frequency from the given expansions. -/
theorem lookup (i : ℕ) :
    t i = spec (C.ev i) ∧ ∀ m : ℤ, m ≠ 0 →
      ρ i m = Fiber.rho C 1 i m ∧ σ i m = Fiber.rho C (TwoCusps.chart q w) i m := by
  refine ⟨branch_eq_spec (he i) (hr i) (hi i), ?_⟩
  intro m hm
  constructor
  · simpa only [Fiber.rho, one_smul] using G09.eq_coeff (C.positive i) (he i) (hρ i) hm
  · exact G09.eq_coeff (C.positive i) (he i) (hσ i) hm

/-- The two arbitrary Fourier expansions give the printed discrete sum for either sign. -/
theorem row_eq (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    Printed.row C w b h n f =
      ∑' i : ℕ, conj (ρ i h) * σ i (Kuz.signed b n) *
        ((Real.sqrt ((h : ℝ) * n) : ℂ) / Complex.cosh (Real.pi * t i)) *
          Kuz.transform b f (t i) := by
  have hm : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have hs : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed, hn.ne']
  unfold Printed.row
  refine tsum_congr fun i ↦ ?_
  obtain ⟨ht, hc⟩ := lookup C w t ρ σ he hr hi hρ hσ i
  rw [ht, (hc h hm).1, (hc _ hs).2]

#print axioms branch_eq_spec
#print axioms lookup
#print axioms row_eq

end P06
end R18
end GoldbachBelowTwo.Hydra051.Independent
