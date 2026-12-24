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
namespace R37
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
namespace Lemma17
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Finite area gives L² membership. A change of scaling matrix translates a period. -/
theorem smooth {q : ℕ} [NeZero q] {v : ℝ} {X : ℍ → ℂ} (he : Spatial.Eigen q v X) :
    R25.CuspR25.Smooth q X := by
  refine ⟨he.eig.sm, he.inv, he.bound, ?_, ?_⟩
  · have : IsFiniteMeasure (areaAt q) := R6.area_finite (NeZero.pos q)
    have hc : Continuous X := C14.continuous_of_smooth he.eig.sm
    obtain ⟨B, hB⟩ := he.bound
    exact MemLp.of_bound hc.aestronglyMeasurable B (ae_of_all _ hB)
  · intro σ hσ y hy
    let s : Review205.Seeds q := ⟨Review205.orbit q σ, σ, hσ, rfl⟩
    obtain ⟨j, hj⟩ := (seed_bijective q).2 s
    have e : Review205.orbit q (chart j) = Review205.orbit q σ := congrArg Subtype.val hj
    obtain ⟨t, act⟩ := R7.move (NeZero.pos q) he.inv e
    let F : ℝ → ℂ := fun x ↦ X (chart j • hpt x y hy)
    have shift (x u : ℝ) : Review205.shift u • hpt x y hy = hpt (x + u) y hy :=
      Review208.line_shift hy x u
    have per : Function.Periodic F 1 := by
      intro x
      unfold F
      rw [← shift x 1]
      exact R7.shifted _ (chart_ok j).1 he.inv _
    simp only [act, shift]
    change (∫ x in (0 : ℝ)..1, F (x + t)) = 0
    rw [intervalIntegral.integral_comp_add_right F, zero_add, add_comm (1 : ℝ) t,
      per.intervalIntegral_add_eq t 0, zero_add]
    exact he.mean j y hy

/-- The eigenvalues may vary with the index. No Gram identity is needed. -/
theorem raw_gram {q : ℕ} [NeZero q] {α : Type} {ev : α → ℝ} (φ : α → ℍ → ℂ)
    (h : ∀ i, Spatial.Eigen q (ev i) (φ i)) : ∀ i, R25.CuspR25.Smooth q (φ i) :=
  fun i ↦ smooth (h i)

#print axioms smooth
#print axioms raw_gram

end Lemma17
end R37
end GoldbachBelowTwo.Hydra051.Independent
