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
namespace R39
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
namespace Lemma16
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- A smooth cusp representative orthogonal to the cusp basis vanishes almost everywhere. -/
theorem zero_smooth {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q) {Y : ℍ → ℂ}
    (hy : CuspR25.Smooth q Y)
    (ho : ∀ i, (∫ z, C.form i z * conj (Y z) ∂areaAt q) = 0) :
    Y =ᵐ[areaAt q] 0 := by
  have h := CuspOrtR25.smooth_pair C hy hy.mem ho
  rw [← CuspOrtR25.pair_L2 hy.mem hy.mem, inner_self_eq_zero] at h
  exact hy.mem.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h)

/-- Orthogonality can be tested on any version of the smooth representative. -/
theorem zero_smooth_rep {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q) {X Y : ℍ → ℂ}
    (hx : CuspR25.Smooth q X) (hrep : Y =ᵐ[areaAt q] X)
    (ho : ∀ i, (∫ z, C.form i z * conj (Y z) ∂areaAt q) = 0) :
    Y =ᵐ[areaAt q] 0 := by
  refine hrep.trans (zero_smooth C hx fun i ↦ ?_)
  refine Eq.trans (integral_congr_ae ?_) (ho i)
  filter_upwards [hrep] with z hz
  rw [hz]

/-- For a bounded smooth automorphic function with vanishing cusp means, continuity gives
measurability and finite area gives square integrability. -/
theorem zero_bounded_automorphic {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q) {Y : ℍ → ℂ}
    (hs : ContDiffOn ℝ ∞ (Y ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (hi : Invar q Y) (hb : ∃ B, ∀ z, ‖Y z‖ ≤ B)
    (hc : ∀ σ : SL2R, IsScalingMatrix q σ → ∀ (y : ℝ) (hy : 0 < y),
      (∫ x : ℝ in 0..1, Y (σ • hpt x y hy)) = 0)
    (ho : ∀ i, (∫ z, C.form i z * conj (Y z) ∂areaAt q) = 0) :
    Y =ᵐ[areaAt q] 0 := by
  have : IsFiniteMeasure (areaAt q) := R6.area_finite (NeZero.pos q)
  have hcont : Continuous Y := C14.continuous_of_smooth hs
  obtain ⟨B, hB⟩ := hb
  have hm : MemLp Y 2 (areaAt q) :=
    MemLp.of_bound hcont.aestronglyMeasurable B (ae_of_all _ hB)
  exact zero_smooth C ⟨hs, hi, ⟨B, hB⟩, hm, hc⟩ ho

#print axioms zero_smooth
#print axioms zero_smooth_rep
#print axioms zero_bounded_automorphic

end Lemma16
end R39
end GoldbachBelowTwo.Hydra051.Independent
