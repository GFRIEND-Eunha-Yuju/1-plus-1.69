import Z30U24
import FinalR30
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
namespace R31
open R30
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
namespace Lemma17

/-- A countable family of almost-everywhere sections holds on one common full-measure set. -/
lemma ae_sections {ι X : Type} [MeasurableSpace X] (μ : Measure X) (P : ι → ℕ → X → Prop) :
    (∀ n : ℕ, ∀ᵐ x ∂μ, ∀ j, P j n x) ↔ (∀ᵐ x ∂μ, ∀ j n, P j n x) := by
  constructor
  · intro h
    have hall : ∀ᵐ x ∂μ, ∀ n j, P j n x := ae_all_iff.mpr h
    exact hall.mono fun _ hx j n ↦ hx n j
  · intro h n
    exact h.mono fun _ hx j ↦ hx j n

#print axioms ae_sections

/-- Almost everywhere, each index and positive level admits a convergent subsequence. -/
lemma positive_ae {ι : Type} [Fintype ι] {X : Type} [MeasurableSpace X] (μ : Measure X)
    (F : ι → ℕ → ℕ → X → ℂ)
    (h : ∀ j k, 0 < k → ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ F j k (u n) x) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ j k, 0 < k → ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun n ↦ F j k (u n) x) atTop (𝓝 0) := by
  apply (ae_sections μ _).mp
  intro k
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro hk
  obtain ⟨u, hu, ht⟩ := h j k hk
  exact ht.mono fun _ hx ↦ ⟨u, hu, hx⟩

#print axioms positive_ae

end Lemma17
end R31
end GoldbachBelowTwo.Hydra051.Independent
