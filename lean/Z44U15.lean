import CommonR43
import Operator10
import SelectedR42
import PhaseR42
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
namespace R44
open R43
open R42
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
namespace Lemma15

open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
open R23.Columns23 R23.Parse23 R21.Cell24 R33.FixedR33
open R25.SpectrumR25 R25.BisectR25 R38.WavesR38

/-- The height identity determines a coefficient even at an individual real parameter. -/
theorem wave_mode_unique {q : ℕ} [NeZero q] (D : R42.GermR42.SeriesData q)
    (t : ℝ) (j : D.ι) (w b : Bool) {n : ℕ} (hn : 0 < n) {c : ℂ}
    (h : ∀ y : ℝ, 0 < y →
      R42.ModesR42.integral (R42.SpaceR42.value D j t) (TwoCusps.chart q w)
        (Kuz.signed b n) y = c * R42.ModesR42.radial (t : ℂ) n y) :
    c = R42.SpaceR42.line D t j w b n := by
  have he : 1/4 + (t : ℂ)^2 = ((1/4 + t^2 : ℝ) : ℂ) := by push_cast; rfl
  exact (R42.ModesR42.limit (R42.SpaceR42.value D j t) (TwoCusps.chart q w)
    (by positivity) he b hn h).limUnder_eq.symm

/-- One conull set works for all indices, cusps, signs, positive modes and heights. -/
theorem waves_modes {q : ℕ} [NeZero q] (D : R42.GermR42.SeriesData q) :
    ∀ᵐ t : ℝ, ∀ j : D.ι, ∀ (w b : Bool) (n : ℕ), 0 < n → ∀ y : ℝ, 0 < y →
      R42.ModesR42.integral (R42.SpaceR42.value D j t) (TwoCusps.chart q w)
        (Kuz.signed b n) y =
        R42.SpaceR42.line D t j w b n * R42.ModesR42.radial (t : ℂ) n y := by
  obtain ⟨e, he⟩ := R42.SpaceR42.align D
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun w => ae_all_iff.mpr fun b =>
    ae_all_iff.mpr fun n => ?_
  by_cases hn : 0 < n
  · filter_upwards [R42.Lemma02.eis (incident q) (e j) n hn w b] with t ht
    intro _
    have hx : R42.SpaceR42.value D j t =
        fun z => (incident q).E (e j) z (spectral t) := funext (he j t)
    have hm : ∀ y : ℝ, 0 < y →
        R42.ModesR42.integral (R42.SpaceR42.value D j t) (TwoCusps.chart q w)
          (Kuz.signed b n) y =
          (if w then (incident q).Y else (incident q).X) t (e j) (Kuz.signed b n) *
            R42.ModesR42.radial (t : ℂ) n y := by
      rw [hx]
      exact ht
    rw [← wave_mode_unique D t j w b hn hm]
    exact hm
  · exact ae_of_all _ fun _ h => (hn h).elim

/-- Any other assignment satisfying the height identities agrees on all positive modes. -/
theorem waves_modes_unique {q : ℕ} [NeZero q] (D : R42.GermR42.SeriesData q)
    (C : ℝ → D.ι → Bool → Bool → ℕ → ℂ)
    (hC : ∀ᵐ t : ℝ, ∀ j : D.ι, ∀ (w b : Bool) (n : ℕ), 0 < n → ∀ y : ℝ, 0 < y →
      R42.ModesR42.integral (R42.SpaceR42.value D j t) (TwoCusps.chart q w)
        (Kuz.signed b n) y = C t j w b n * R42.ModesR42.radial (t : ℂ) n y) :
    ∀ᵐ t : ℝ, ∀ j : D.ι, ∀ (w b : Bool) (n : ℕ), 0 < n →
      C t j w b n = R42.SpaceR42.line D t j w b n := by
  filter_upwards [hC] with t ht
  exact fun j w b n hn => wave_mode_unique D t j w b hn (ht j w b n hn)

#print axioms wave_mode_unique
#print axioms waves_modes
#print axioms waves_modes_unique

end Lemma15
end R44
end GoldbachBelowTwo.Hydra051.Independent
