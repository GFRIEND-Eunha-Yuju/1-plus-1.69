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
namespace Lemma03
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- A one-sided almost everywhere spectral zero set determines an entire function. -/
theorem identity (f : ℂ → ℂ) (hd : Differentiable ℂ f) (o : Bool)
    (h : ∀ᵐ t ∂volume.restrict (SpectrumR25.side o), f (spectral t) = 0) :
    ∀ s, f s = 0 := by
  obtain ⟨U, hU, hsub, a, ha⟩ :
      ∃ U : Set ℝ, IsOpen U ∧ U ⊆ SpectrumR25.side o ∧ ∃ a, a ∈ U := by
    cases o with
    | false =>
      refine ⟨Iio 0, isOpen_Iio, ?_, -1, mem_Iio.mpr neg_one_lt_zero⟩
      intro t ht
      change ¬ (0 < t)
      exact not_lt.mpr (mem_Iio.mp ht).le
    | true => exact ⟨Ioi 0, isOpen_Ioi, Subset.rfl, 1, mem_Ioi.mpr zero_lt_one⟩
  have hc : Continuous (spectral : ℝ → ℂ) := by
    unfold spectral
    fun_prop
  have he : (fun t : ℝ ↦ f (spectral t)) =ᵐ[volume.restrict U] (fun _ ↦ (0 : ℂ)) :=
    ae_restrict_of_ae_restrict_of_subset hsub h
  have hz := Measure.eqOn_open_of_ae_eq he hU (hd.continuous.comp hc).continuousOn
    continuousOn_const
  have ht : Tendsto spectral (𝓝[≠] a) (𝓝[≠] (spectral a)) := by
    apply hc.continuousWithinAt.tendsto_nhdsWithin
    intro t hne
    change t ≠ a at hne
    change spectral t ≠ spectral a
    intro heq
    exact hne (by simpa [spectral] using congrArg Complex.im heq)
  have hacc : ∃ᶠ z in 𝓝[≠] (spectral a), f z = 0 := by
    apply ht.frequently
    apply Filter.Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ha)] with t htU
    exact hz htU
  have han : AnalyticOnNhd ℂ f univ := hd.differentiableOn.analyticOnNhd isOpen_univ
  exact fun s ↦ han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ _) hacc (mem_univ s)

#print axioms identity

/-- Entire functions agreeing almost everywhere along the spectral line agree globally. -/
theorem eq_of_ae_spectral (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ᵐ t : ℝ, f (spectral t) = g (spectral t)) : f = g := by
  have hz : ∀ᵐ t : ℝ, (f - g) (spectral t) = 0 :=
    h.mono fun _ ht ↦ sub_eq_zero.mpr ht
  funext s
  exact sub_eq_zero.mp (identity (f - g) (hf.sub hg) true (ae_restrict_of_ae hz) s)

#print axioms eq_of_ae_spectral

end Lemma03
end R41
end GoldbachBelowTwo.Hydra051.Independent
