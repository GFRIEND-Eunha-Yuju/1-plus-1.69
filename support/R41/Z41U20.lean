import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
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
namespace R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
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
namespace Lemma20
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
theorem continuous_of_smooth {G : ℍ → ℂ}
    (hs : ContDiffOn ℝ ∞ (G ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}) :
    Continuous G := by
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using
    hs.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun z ↦ z.im_pos)

theorem continuous_of_smooth_l2 {q : ℕ} [NeZero q] {G : ℍ → ℂ}
    (hs : ContDiffOn ℝ ∞ (G ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (_h₂ : MemLp G 2 (areaAt q)) : Continuous G :=
  continuous_of_smooth hs

theorem continuous_of_cusp_smooth {q : ℕ} [NeZero q] {G : ℍ → ℂ}
    (h : CuspR25.Smooth q G) : Continuous G :=
  continuous_of_smooth_l2 h.smooth h.mem

theorem bdd {q : ℕ} [NeZero q] {G : ℍ → ℂ}
    (hs : ContDiffOn ℝ ∞ (G ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (hi : Space23.invariant q G) (hk : Small24.CompactMod q G) :
    Continuous G ∧ ∃ B : ℝ, ∀ z, ‖G z‖ ≤ B := by
  have hc := continuous_of_smooth hs
  obtain ⟨K, hK, hrep⟩ := hk
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc, max B 0, fun z ↦ ?_⟩
  by_cases hz : G z = 0
  · rw [hz, norm_zero]
    exact le_max_right _ _
  obtain ⟨γ, hγ, hzK⟩ := hrep z hz
  rw [← hi γ hγ z]
  exact (hB _ hzK).trans (le_max_left _ _)

#print axioms continuous_of_smooth
#print axioms continuous_of_smooth_l2
#print axioms continuous_of_cusp_smooth
#print axioms bdd

end Lemma20
end R41
end GoldbachBelowTwo.Hydra051.Independent
