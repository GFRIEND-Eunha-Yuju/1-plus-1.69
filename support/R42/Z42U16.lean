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
namespace Lemma16
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The limit of the modulus cutoffs uniquely determines the Kloosterman side. -/
theorem cut (q : ℕ) [NeZero q] (w b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) (hf : FoldPairs.test f) (z : ℂ) :
    Tendsto (fun N : ℕ ↦ ∑' γ : modulusSet q 1 (TwoCusps.chart q w),
      if γ.val ≤ (N : ℝ) then
        kloostermanSum q 1 (TwoCusps.chart q w) h (Kuz.signed b n) γ.val / (γ.val : ℂ) *
          f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / γ.val)
      else 0) atTop (𝓝 z) ↔
      kloostermanSide q 1 (TwoCusps.chart q w) h (Kuz.signed b n) f = z := by
  have lim := R18.ClassicalTrace.geom_limit q w b hh hn hf
  constructor
  · exact fun hz ↦ tendsto_nhds_unique lim hz
  · rintro rfl
    exact lim

/-- Every sufficiently large cutoff already includes all nonzero summands. -/
theorem cut_eventually_eq (q : ℕ) [NeZero q] (w b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) (hf : FoldPairs.test f) :
    ∀ᶠ N : ℕ in atTop, (∑' γ : modulusSet q 1 (TwoCusps.chart q w),
      if γ.val ≤ (N : ℝ) then
        kloostermanSum q 1 (TwoCusps.chart q w) h (Kuz.signed b n) γ.val / (γ.val : ℂ) *
          f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / γ.val)
      else 0) = kloostermanSide q 1 (TwoCusps.chart q w) h (Kuz.signed b n) f := by
  filter_upwards [R18.P04.cutoff_eventually_eq q w b hh hn hf] with N hN
  refine Eq.trans ?_ hN
  refine tsum_congr fun γ ↦ ?_
  simp only [R18.P04.summand, show Kuz.signed b n = Review101.idx b n by cases b <;> rfl,
    Z216.Fold.Print.T17.idx_abs, Complex.ofReal_div, Complex.ofReal_one]
  split <;> ring

/-- The same characterization holds with eventual equality in place of convergence. -/
theorem cut_eventually_iff (q : ℕ) [NeZero q] (w b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) (hf : FoldPairs.test f) (z : ℂ) :
    (∀ᶠ N : ℕ in atTop, (∑' γ : modulusSet q 1 (TwoCusps.chart q w),
      if γ.val ≤ (N : ℝ) then
        kloostermanSum q 1 (TwoCusps.chart q w) h (Kuz.signed b n) γ.val / (γ.val : ℂ) *
          f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / γ.val)
      else 0) = z) ↔
      kloostermanSide q 1 (TwoCusps.chart q w) h (Kuz.signed b n) f = z := by
  have stable := cut_eventually_eq q w b hh hn f hf
  constructor
  · intro hz
    obtain ⟨_, hs, he⟩ := (stable.and hz).exists
    exact hs.symm.trans he
  · rintro rfl
    exact stable

#print axioms cut
#print axioms cut_eventually_eq
#print axioms cut_eventually_iff

end Lemma16
end R42
end GoldbachBelowTwo.Hydra051.Independent
