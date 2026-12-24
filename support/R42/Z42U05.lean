import PairedR41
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
namespace R42
open R41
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
namespace Lemma05
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem recover (f : ℝ → ℂ) (h : ∀ᶠ y in atTop, f y ≠ 0) (c : ℂ) :
    Tendsto (fun y ↦ c * f y / f y) atTop (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with y hy
  exact (mul_div_cancel_right₀ c hy).symm

theorem recover_unique (g f : ℝ → ℂ) (h : ∀ᶠ y in atTop, f y ≠ 0) (a c : ℂ)
    (hk : ∀ y, 0 < y → g y = c * f y)
    (hl : Tendsto (fun y ↦ g y / f y) atTop (𝓝 a)) : a = c := by
  refine tendsto_nhds_unique hl ((recover f h c).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [hk y hy]

theorem recover_weak (g f : ℝ → ℂ) (a c : ℂ) (hk : ∀ y, 0 < y → g y = c * f y)
    (hw : ∃ y, 0 < y ∧ f y ≠ 0 ∧ g y = a * f y) : a = c := by
  obtain ⟨y, hy, hfy, hgy⟩ := hw
  exact mul_right_cancel₀ hfy (hgy.symm.trans (hk y hy))

-- The coefficient changes by the same factor even without a unit hypothesis.
theorem recover_unit (f : ℝ → ℂ) (h : ∀ᶠ y in atTop, f y ≠ 0) (c u : ℂ) :
    Tendsto (fun y ↦ u * (c * f y) / f y) atTop (𝓝 (u * c)) := by
  simpa only [mul_assoc] using recover f h (u * c)

theorem recover_unique_unit (g f : ℝ → ℂ) (h : ∀ᶠ y in atTop, f y ≠ 0) (a c u : ℂ)
    (hk : ∀ y, 0 < y → g y = u * (c * f y))
    (hl : Tendsto (fun y ↦ g y / f y) atTop (𝓝 a)) : a = u * c := by
  exact recover_unique g f h a (u * c) (fun y hy ↦ (hk y hy).trans (mul_assoc u c (f y)).symm) hl

theorem recover_weak_unit (g f : ℝ → ℂ) (a c u : ℂ)
    (hk : ∀ y, 0 < y → g y = u * (c * f y))
    (hw : ∃ y, 0 < y ∧ f y ≠ 0 ∧ g y = a * f y) : a = u * c := by
  exact recover_weak g f a (u * c) (fun y hy ↦ (hk y hy).trans (mul_assoc u c (f y)).symm) hw

theorem recover_unique_unit_norm (g f : ℝ → ℂ) (h : ∀ᶠ y in atTop, f y ≠ 0) (a c u : ℂ)
    (hu : ‖u‖ = 1) (hk : ∀ y, 0 < y → g y = u * (c * f y))
    (hl : Tendsto (fun y ↦ g y / f y) atTop (𝓝 a)) : ‖a‖ = ‖c‖ := by
  rw [recover_unique_unit g f h a c u hk hl, norm_mul, hu, one_mul]

theorem recover_weak_unit_norm (g f : ℝ → ℂ) (a c u : ℂ) (hu : ‖u‖ = 1)
    (hk : ∀ y, 0 < y → g y = u * (c * f y))
    (hw : ∃ y, 0 < y ∧ f y ≠ 0 ∧ g y = a * f y) : ‖a‖ = ‖c‖ := by
  rw [recover_weak_unit g f a c u hk hw, norm_mul, hu, one_mul]

#print axioms recover
#print axioms recover_unique
#print axioms recover_weak
#print axioms recover_unit
#print axioms recover_unique_unit
#print axioms recover_weak_unit
#print axioms recover_unique_unit_norm
#print axioms recover_weak_unit_norm

end Lemma05
end R42
end GoldbachBelowTwo.Hydra051.Independent
