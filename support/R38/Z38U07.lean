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
namespace R38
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
namespace Lemma07
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Almost everywhere norm domination implies mass domination. -/
theorem gap {q : ℕ} [NeZero q] (X Y : ℍ → ℂ) (hx : MemLp X 2 (areaAt q))
    (hy : MemLp Y 2 (areaAt q)) (h : ∀ᵐ z ∂areaAt q, ‖X z‖ ≤ ‖Y z‖) :
    Parse23.mass q X ≤ Parse23.mass q Y := by
  unfold Parse23.mass
  refine integral_mono_ae hx.norm.integrable_sq hy.norm.integrable_sq ?_
  filter_upwards [h] with z hz
  exact pow_le_pow_left₀ (norm_nonneg (X z)) hz 2

#print axioms gap

/-- It suffices to check norm domination where the first function is nonzero. -/
theorem almost {q : ℕ} [NeZero q] (X Y : ℍ → ℂ) (hx : MemLp X 2 (areaAt q))
    (hy : MemLp Y 2 (areaAt q)) (h : ∀ᵐ z ∂areaAt q, X z ≠ 0 → ‖X z‖ ≤ ‖Y z‖) :
    Parse23.mass q X ≤ Parse23.mass q Y := by
  apply gap X Y hx hy
  filter_upwards [h] with z hz
  by_cases hzero : X z = 0
  · rw [hzero, norm_zero]
    exact norm_nonneg _
  · exact hz hzero

#print axioms almost

/-- Each frequent lower bound passes to the limit. -/
theorem squeeze (x u : ℝ) (a : ℕ → ℝ) (h : Tendsto a atTop (𝓝 u))
    (d : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, x - ε ≤ a n) : x ≤ u := by
  refine le_of_not_gt fun hux ↦ ?_
  obtain ⟨v, huv, hvx⟩ := exists_between hux
  have hv : x - (x - v) ≤ u := ge_of_tendsto_of_frequently h (d _ (sub_pos.mpr hvx))
  rw [sub_sub_cancel] at hv
  exact huv.not_ge hv

#print axioms squeeze

end Lemma07
end R38
end GoldbachBelowTwo.Hydra051.Independent
