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
namespace R26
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

namespace Lemma11

/-- The finite sum of coordinatewise products of two square-integrable families is integrable. -/
theorem regular {ι : Type} [Fintype ι] (u : ℝ → ι → ℂ) (b : ℝ → ι → ℂ) (μ : Measure ℝ)
    (hu : ∀ j, MemLp (fun t ↦ u t j) 2 μ) (hb : ∀ j, MemLp (fun t ↦ b t j) 2 μ) :
    Integrable (fun t ↦ ∑ j, b t j * u t j) μ := by
  exact integrable_finsetSum (f := fun j t ↦ b t j * u t j) Finset.univ
    fun j _ ↦ (hb j).integrable_mul (hu j)

/-- Continuity on the ambient compact interval suffices for square integrability on any subset. -/
theorem mem_of_cont (S : Set ℝ) (N : ℕ) (hs : S ⊆ Icc (-(N : ℝ)) N) (u : ℝ → ℂ)
    (h : ContinuousOn u (Icc (-(N : ℝ)) N)) : MemLp u 2 (volume.restrict S) := by
  have hI : MemLp u 2 (volume.restrict (Icc (-(N : ℝ)) N)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
    exact MemLp.of_bound (h.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_mem measurableSet_Icc).mono hC)
  exact hI.mono_measure (Measure.restrict_mono hs le_rfl)

#print axioms regular
#print axioms mem_of_cont

end Lemma11
end R26
end GoldbachBelowTwo.Hydra051.Independent
