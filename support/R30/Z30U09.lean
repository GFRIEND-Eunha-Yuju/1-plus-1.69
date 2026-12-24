import FinalR29
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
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
namespace R30
open R29
open R28
open R27
open R26
open R25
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
namespace Lemma09

/-- The increasing truncations exhaust exactly the set where `r` is positive. -/
lemma restrict_limit {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (H : X → ℂ) (hi : Integrable H μ) (r : X → ℝ) (hr : Measurable r) :
    Tendsto (fun N : ℕ ↦ ∫ z in {z | 0 < r z ∧ r z ≤ (N : ℝ)}, H z ∂μ)
      atTop (𝓝 (∫ z in {z | 0 < r z}, H z ∂μ)) := by
  let s : ℕ → Set X := fun N ↦ {z | 0 < r z ∧ r z ≤ (N : ℝ)}
  have hs : ∀ N, MeasurableSet (s N) := fun N ↦
    (measurableSet_Ioc (a := (0 : ℝ)) (b := (N : ℝ))).preimage hr
  have hmono : Monotone s := by
    intro m n h z hz
    exact ⟨hz.1, hz.2.trans (Nat.cast_le.mpr h)⟩
  have hu : (⋃ N, s N) = {z | 0 < r z} := by
    ext z
    constructor
    · intro hz
      obtain ⟨N, hN⟩ := mem_iUnion.mp hz
      exact hN.1
    · intro hz
      obtain ⟨N, hN⟩ := exists_nat_gt (r z)
      exact mem_iUnion.mpr ⟨N, hz, hN.le⟩
  have h := tendsto_setIntegral_of_monotone hs hmono hi.integrableOn
  rw [hu] at h
  exact h

/-- Almost everywhere positivity makes the limiting integral the full integral. -/
lemma restrict_limit_of_ae_pos {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (H : X → ℂ) (hi : Integrable H μ) (r : X → ℝ) (hr : Measurable r)
    (hpos : ∀ᵐ z ∂μ, 0 < r z) :
    Tendsto (fun N : ℕ ↦ ∫ z in {z | 0 < r z ∧ r z ≤ (N : ℝ)}, H z ∂μ)
      atTop (𝓝 (∫ z, H z ∂μ)) := by
  have h := restrict_limit H hi r hr
  rw [Measure.restrict_eq_self_of_ae_mem (s := {z | 0 < r z}) hpos] at h
  exact h

#print axioms restrict_limit
#print axioms restrict_limit_of_ae_pos

end Lemma09
end R30
end GoldbachBelowTwo.Hydra051.Independent
