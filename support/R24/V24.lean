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

namespace Unit24

/-- Transfer a common bound on orbit representatives without changing the envelope. -/
theorem joint_bound_on {q : ℕ} {μ : Measure ℝ} (B : ℝ → ℍ → ℂ)
    (hinv : ∀ᵐ t ∂μ, Space23.invariant q (B t))
    (X : ℍ → ℂ) {K : Set ℍ}
    (hk : ∀ z : ℍ, X z ≠ 0 → ∃ γ : SL2R, InGamma0 q γ ∧ γ • z ∈ K)
    {C : ℝ → ℝ} (hb : ∀ᵐ t ∂μ, ∀ z ∈ K, ‖B t z‖ ≤ C t) :
    ∀ᵐ t ∂μ, ∀ z, X z ≠ 0 → ‖B t z‖ ≤ C t := by
  filter_upwards [hinv, hb] with t hi ht z hz
  obtain ⟨γ, hγ, hmem⟩ := hk z hz
  rw [← hi γ hγ z]
  exact ht _ hmem

/-- A compact bound uniform in the spectral window controls the nonzero locus of X. -/
theorem joint_bound {q : ℕ} [NeZero q] (B : ℝ → ℍ → ℂ)
    (hinv : ∀ᵐ t : ℝ, Space23.invariant q (B t))
    (hb : ∀ K : Set ℍ, IsCompact K → ∀ N : ℕ, ∃ C : ℝ,
      ∀ᵐ t ∂(volume.restrict (Icc (-(N : ℝ)) N)), ∀ z ∈ K, ‖B t z‖ ≤ C)
    (X : ℍ → ℂ)
    (hk : ∃ K : Set ℍ, IsCompact K ∧
      ∀ z : ℍ, X z ≠ 0 → ∃ γ : SL2R, InGamma0 q γ ∧ γ • z ∈ K)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂(volume.restrict (Icc (-(N : ℝ)) N)),
      ∀ z, X z ≠ 0 → ‖B t z‖ ≤ C := by
  obtain ⟨K, hK, horbit⟩ := hk
  obtain ⟨C, hC⟩ := hb K hK N
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  have h := joint_bound_on (C := fun _ => C) B (ae_restrict_of_ae hinv) X horbit hC
  exact h.mono fun t ht z hz => (ht z hz).trans (le_max_left _ _)

/-- The same transfer with a measurable square-integrable envelope on each window. -/
theorem joint_bound_L2 {q : ℕ} [NeZero q] (B : ℝ → ℍ → ℂ)
    (hinv : ∀ᵐ t : ℝ, Space23.invariant q (B t))
    (hb : ∀ K : Set ℍ, IsCompact K → ∀ N : ℕ, ∃ C : ℝ → ℝ,
      Measurable C ∧ MemLp C 2 (volume.restrict (Icc (-(N : ℝ)) N)) ∧
      ∀ᵐ t ∂(volume.restrict (Icc (-(N : ℝ)) N)), ∀ z ∈ K, ‖B t z‖ ≤ C t)
    (X : ℍ → ℂ)
    (hk : ∃ K : Set ℍ, IsCompact K ∧
      ∀ z : ℍ, X z ≠ 0 → ∃ γ : SL2R, InGamma0 q γ ∧ γ • z ∈ K)
    (N : ℕ) :
    ∃ C : ℝ → ℝ, Measurable C ∧ MemLp C 2 (volume.restrict (Icc (-(N : ℝ)) N)) ∧
      (∀ t, 0 ≤ C t) ∧ ∀ᵐ t ∂(volume.restrict (Icc (-(N : ℝ)) N)),
        ∀ z, X z ≠ 0 → ‖B t z‖ ≤ C t := by
  obtain ⟨K, hK, horbit⟩ := hk
  obtain ⟨C, hm, h₂, hC⟩ := hb K hK N
  refine ⟨fun t => ‖C t‖, hm.norm, h₂.norm, fun t => norm_nonneg _, ?_⟩
  have h := joint_bound_on (C := C) B (ae_restrict_of_ae hinv) X horbit hC
  exact h.mono fun t ht z hz => (ht z hz).trans (by
    change C t ≤ ‖C t‖
    rw [Real.norm_eq_abs]
    exact le_abs_self _)

#print axioms joint_bound_on
#print axioms joint_bound
#print axioms joint_bound_L2

end Unit24
end R24
end GoldbachBelowTwo.Hydra051.Independent
