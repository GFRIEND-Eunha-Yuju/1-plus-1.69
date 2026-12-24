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

namespace L06
open scoped ModularForm

variable {q : ℕ} [NeZero q]

/-- The integral translation fixes the form, leaving the shift by +1/q on the right. -/
theorem slash_sigma {w : ℕ} {f : ℍ → ℂ} (hf : IsHoloCuspForm q w f) (z : ℍ) :
    slashH (sigmaCusp q 1) w f z =
      slashH (fricke q (NeZero.pos q)) w f (Review205.shift (1 / (q : ℝ)) • z) := by
  have ht : InGamma0 q (Review205.shift 1) := by
    simpa only [one_mul, inv_one, mul_one] using unit_shift (charts (NeZero.pos q)).1
  have hi : slashH (Review205.shift 1) w f = f := by
    rw [← slash_as_translate]
    obtain ⟨A, rfl⟩ := hf
    exact A.slash_action_eq' _ (gamma_mem ht)
  rw [FrickePoint43.sigma_decomp (NeZero.pos q), ← Action62.compose, ← Action62.compose, hi]
  simp [slashH, Review205.shift, ent]

/-- Untwisting the positive modes at the cusp 1 recovers the actual Fricke coefficients. -/
theorem hol_phase {H : HolData} (a : B2.AreaHol q H) (k : Weights false) :
    ∀ (i : Fin (H.dim k.val)) (n : ℕ), 0 < n →
      GoldbachBelowTwo.Hydra051.Forum40.untwist q (sigmaCusp q 1) n *
        PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
          (slashH (sigmaCusp q 1) k.val (H.form k.val i))) =
      PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
        (slashH (fricke q (NeZero.pos q)) k.val (H.form k.val i))) := by
  intro i n hn
  have hf := (a k).1 i
  have hw := R12.I21.fricke_hol hf
  rw [R12.Hol.atW] at hw
  simpa only [R12.Hol.atI] using
    ChartSlash42.untwist_coeff (NeZero.pos q) hw hf (slash_sigma hf) hn

#print axioms slash_sigma
#print axioms hol_phase
end L06
end R15
end GoldbachBelowTwo.Hydra051.Independent
