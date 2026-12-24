import Z37U07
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
namespace GermR42
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

/-- Evaluation of the regularized germ ignores artificial point modifications. -/
def regular (F : ℂ → ℂ) (t : ℝ) := toMeromorphicNFAt F (spectral t) (spectral t)

theorem regular_eq (f g : ℂ → ℂ) (t : ℝ)
    (hf : MeromorphicAt f (spectral t)) (hg : AnalyticAt ℂ g (spectral t))
    (h : ∀ u : ℝ, AnalyticAt ℂ f (spectral u) → f (spectral u) = g (spectral u)) :
    regular f t = g (spectral t) := by
  have hc : Continuous (spectral : ℝ → ℂ) := by unfold spectral; fun_prop
  have ht : Tendsto spectral (𝓝[≠] t) (𝓝[≠] (spectral t)) := by
    apply hc.continuousWithinAt.tendsto_nhdsWithin
    intro y hy
    change y ≠ t at hy
    change spectral y ≠ spectral t
    exact fun he => hy (by simpa [spectral] using congrArg Complex.im he)
  have he : f =ᶠ[𝓝[≠] (spectral t)] g := by
    rcases (hf.sub hg.meromorphicAt).eventually_eq_zero_or_eventually_ne_zero with e | e
    · exact e.mono fun _ hz => sub_eq_zero.mp hz
    · obtain ⟨u,hu,hu'⟩ := ((ht.eventually e).and (ht.eventually hf.eventually_analyticAt)).exists
      exact (hu (sub_eq_zero.mpr (h u hu'))).elim
  have eq := (toMeromorphicNFAt_eventuallyEq_nhds_congr he).eq_of_nhds
  rw [toMeromorphicNFAt_eq_self.mpr hg.meromorphicNFAt] at eq
  exact eq

/-- The convergent series on the right half-plane suffices. No common exceptional
set for all points of the upper half-plane is part of the input. -/
structure SeriesData (q : ℕ) [NeZero q] where
  ι : Type
  fin : Fintype ι
  σ : ι → SL2R
  hs : ∀ j, IsScalingMatrix q (σ j)
  hc : Review200.PrintedRaw.Covers q σ
  hi : ∀ j k, SameCusp q (σ j) (σ k) → j = k
  E : ι → Review208.Series
  cont : ∀ j z, MeromorphicOn (E j z) Set.univ ∧
    ∀ s : HalfPlane, HasSum (cosetTerm (hs j) z s) (E j z s.val)

attribute [instance] SeriesData.fin

theorem axis (D : SeriesData q) :
    ∃ e : D.ι ≃ IndexB q, ∀ j z t, regular (D.E j z) t = Regular60.E (e j) z (spectral t) := by
  obtain ⟨e,he⟩ := R37.Lemma07.raw_reindex D.hs D.hc D.hi
  refine ⟨e,fun j z t => regular_eq _ _ t ((D.cont j z).1 _ (mem_univ _))
    (Regular60.analytic _ _ _) ?_⟩
  exact he D.E (fun l x => (D.cont l x).1) (fun l x => (D.cont l x).2) j z

theorem available (q : ℕ) [NeZero q] : Nonempty (SeriesData q) := by
  let J := incident q
  exact ⟨⟨J.ι,J.fin,J.σ,J.hs,J.hc,J.hi,J.E,J.cont⟩⟩

#print axioms regular_eq
#print axioms axis
#print axioms available

end GermR42
end R42
end GoldbachBelowTwo.Hydra051.Independent
