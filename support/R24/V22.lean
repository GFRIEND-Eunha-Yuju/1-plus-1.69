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

namespace Unit22

/-- A jointly continuous representative gives a uniform bound on the nonzero locus of
`X` when each orbit there meets a fixed compact set. The exceptional times are uniform in `z`. -/
theorem compact_bound_ae {q : ℕ} [NeZero q] (B : ℝ → ℍ → ℂ)
    (hinv : ∀ᵐ t : ℝ, Space23.invariant q (B t))
    (hcont : ∃ B' : ℝ → ℍ → ℂ, Continuous (fun p : ℝ × ℍ ↦ B' p.1 p.2) ∧
      ∀ᵐ t : ℝ, ∀ z, B t z = B' t z)
    (X : ℍ → ℂ)
    (hk : ∃ K : Set ℍ, IsCompact K ∧
      ∀ z : ℍ, X z ≠ 0 → ∃ γ : SL2R, InGamma0 q γ ∧ γ • z ∈ K)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂(volume.restrict (Icc (-(N : ℝ)) N)),
      ∀ z, X z ≠ 0 → ‖B t z‖ ≤ C := by
  obtain ⟨B', hc, heq⟩ := hcont
  obtain ⟨K, hK, horbit⟩ := hk
  have hI : IsCompact (Icc (-(N : ℝ)) N) := isCompact_Icc
  obtain ⟨C, hC⟩ := (hI.prod hK).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hinv.and heq)]
    with t ht h
  intro z hz
  obtain ⟨γ, hγ, hmem⟩ := horbit z hz
  rw [← h.1 γ hγ z, h.2 (γ • z)]
  exact (hC (t, γ • z) ⟨ht, hmem⟩).trans (le_max_left _ _)

/-- Uniform bound on the nonzero locus of `X` for a jointly continuous family. -/
theorem compact_bound {q : ℕ} [NeZero q] (B : ℝ → ℍ → ℂ)
    (hinv : ∀ᵐ t : ℝ, Space23.invariant q (B t))
    (hcont : Continuous (fun p : ℝ × ℍ ↦ B p.1 p.2))
    (X : ℍ → ℂ)
    (hk : ∃ K : Set ℍ, IsCompact K ∧
      ∀ z : ℍ, X z ≠ 0 → ∃ γ : SL2R, InGamma0 q γ ∧ γ • z ∈ K)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂(volume.restrict (Icc (-(N : ℝ)) N)),
      ∀ z, X z ≠ 0 → ‖B t z‖ ≤ C :=
  compact_bound_ae B hinv ⟨B, hcont, Eventually.of_forall fun _ _ ↦ rfl⟩ X hk N

#print axioms compact_bound
#print axioms compact_bound_ae

end Unit22
end R24
end GoldbachBelowTwo.Hydra051.Independent
