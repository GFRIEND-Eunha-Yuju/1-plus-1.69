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
namespace R23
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

namespace Part13

-- This Mathlib revision calls the a.e. congruence lemma MemLp.ae_eq.
private theorem MemLp.congr {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hfg : f =ᵐ[volume] g) :
    MemLp g 2 volume :=
  MeasureTheory.MemLp.ae_eq hfg hf

theorem transport {ι : Type} [Fintype ι] {D D' : ℕ → ℂ} {E E' : ℝ → ι → ℂ} {A : ℝ}
    (hd : ∀ i, D i = D' i) (he : ∀ᵐ t : ℝ, ∀ j, E t j = E' t j)
    (h : R21.Energy21.energy D E A) : R21.Energy21.energy D' E' A := by
  rw [← funext hd]
  refine ⟨h.1, ?_, ?_⟩
  · intro j
    exact MemLp.congr (h.2.1 j) (he.mono fun t ht ↦ ht j)
  · have hi : (∫ t : ℝ, ∑ j, ‖E t j‖ ^ 2) = (∫ t : ℝ, ∑ j, ‖E' t j‖ ^ 2) := by
      apply integral_congr_ae
      filter_upwards [he] with t ht
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ht j]
    rw [← hi]
    exact h.2.2

theorem pairing_congr {ι : Type} [Fintype ι] {E F E' F' : ℝ → ι → ℂ}
    (he : ∀ᵐ t : ℝ, ∀ j, E t j = E' t j) (hf : ∀ᵐ t : ℝ, ∀ j, F t j = F' t j) :
    (∫ t : ℝ, ∑ j, conj (E t j) * F t j) = (∫ t : ℝ, ∑ j, conj (E' t j) * F' t j) := by
  apply integral_congr_ae
  filter_upwards [he, hf] with t ht hu
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ht j, hu j]

#print axioms transport
#print axioms pairing_congr

end Part13
end R23
end GoldbachBelowTwo.Hydra051.Independent
