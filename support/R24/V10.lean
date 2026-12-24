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

namespace Unit10

/-- The support bound is used only on the positive half-plane. -/
theorem integrable (K : ℝ → ℝ → ℂ) {a b : ℝ} (ha : 0 < a)
    (hc : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.univ ×ˢ Ioi 0))
    (hs : ∀ s w, 0 < w → K s w ≠ 0 → s ∈ Icc (-1) 1 ∧ w ∈ Icc a b) :
    Integrable (Function.uncurry K)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hsub : Icc (-1 : ℝ) 1 ×ˢ Icc a b ⊆ (Set.univ : Set ℝ) ×ˢ Ioi 0 := by
    intro p hp
    exact ⟨Set.mem_univ _, ha.trans_le hp.2.1⟩
  have hrect : IntegrableOn (Function.uncurry K) (Icc (-1) 1 ×ˢ Icc a b)
      ((volume : Measure ℝ).prod volume) :=
    (hc.mono hsub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hpos : IntegrableOn (Function.uncurry K) (Set.univ ×ˢ Ioi 0)
      ((volume : Measure ℝ).prod volume) := by
    refine hrect.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioi) ?_
    intro p hp
    by_contra hne
    exact hp.2 (hs p.1 p.2 hp.1.2 hne)
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hpos
  exact hpos

/-- Fubini on the real line times the positive half-line. -/
theorem swap (K : ℝ → ℝ → ℂ) {a b : ℝ} (ha : 0 < a)
    (hc : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.univ ×ˢ Ioi 0))
    (hs : ∀ s w, 0 < w → K s w ≠ 0 → s ∈ Icc (-1) 1 ∧ w ∈ Icc a b) :
    (∫ w in Ioi (0 : ℝ), ∫ s : ℝ, K s w) = ∫ s : ℝ, ∫ w in Ioi (0 : ℝ), K s w :=
  (MeasureTheory.integral_integral_swap (f := K) (integrable K ha hc hs)).symm

#print axioms integrable
#print axioms swap

end Unit10
end R24
end GoldbachBelowTwo.Hydra051.Independent
