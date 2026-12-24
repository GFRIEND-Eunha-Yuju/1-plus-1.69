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
namespace Lemma07
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The inverse of the original spatial reindexing matches all three columns at once. -/
theorem canonical_e {q : ℕ} [NeZero q] :
    ∃ e : IndexB q ≃ (FixedR33.incident q).ι, ∀ i,
      (FixedR33.incident q).E (e i) = Regular60.E i ∧
      (∀ t, (FixedR33.incident q).X t (e i) = infinityW q t i) ∧
      (∀ t, (FixedR33.incident q).Y t (e i) = frickeRows (infinityW q) t i) := by
  unfold FixedR33.incident
  obtain ⟨e, hE, _, hX, hY, _⟩ := (R33.Lemma16.canonical_spatial q).choose_spec
  refine ⟨e.symm, fun i ↦ ⟨?_, fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · simpa only [Equiv.apply_symm_apply] using hE (e.symm i)
  · simpa only [Equiv.apply_symm_apply] using hX t (e.symm i)
  · simpa only [Equiv.apply_symm_apply] using hY t (e.symm i)

#print axioms canonical_e

variable {q : ℕ} [NeZero q] (j : (FixedR33.incident q).ι) (R : Review208.Series)
  (hm : ∀ z, MeromorphicOn (R z) univ)
  (hsum : ∀ z (s : HalfPlane),
    HasSum (cosetTerm ((FixedR33.incident q).hs j) z s) (R z s))

section
include hm hsum

/-- The given scaling determines the regularized continuation on the entire spectral line. -/
theorem series_regularized (t : ℝ) (z : ℍ) :
    Review208.regularize (R z) (spectral t) =
      (FixedR33.incident q).E j z (spectral t) := by
  have hE := (FixedR33.incident q).cont j z
  have he (s : ℂ) (hs : 1 < s.re) : R z s = 1 * (FixedR33.incident q).E j z s := by
    rw [one_mul]
    exact (hsum z ⟨s, hs⟩).unique (hE.2 ⟨s, hs⟩)
  have h := Review208.continuation_unique (hm z) hE.1 one_ne_zero he (spectral t)
  rw [one_mul, Review208.regularize_at hE.1 ((FixedR33.properties q).1 j z t)] at h
  exact h

/-- At a regular point of the supplied series no change of representative is needed. -/
theorem series_at (z : ℍ) (t : ℝ) (ha : AnalyticAt ℂ (R z) (spectral t)) :
    R z (spectral t) = (FixedR33.incident q).E j z (spectral t) := by
  rw [← Review208.regularize_at (hm z) ha]
  exact series_regularized j R hm hsum t z

/-- For each spatial point the two raw series agree outside a spectral null set. -/
theorem series_ae (z : ℍ) :
    ∀ᵐ t : ℝ, R z (spectral t) = (FixedR33.incident q).E j z (spectral t) := by
  filter_upwards [Review208.regular_ae (hm z)] with t ht
  exact series_at j R hm hsum z t ht

#print axioms series_regularized
#print axioms series_at
#print axioms series_ae

end

/-- For a family of continuations, one spectral null set per point suffices for all cusps. -/
theorem series_ae_all_cusps (S : (FixedR33.incident q).ι → Review208.Series)
    (hM : ∀ k z, MeromorphicOn (S k z) univ)
    (hS : ∀ k z (s : HalfPlane),
      HasSum (cosetTerm ((FixedR33.incident q).hs k) z s) (S k z s)) (z : ℍ) :
    ∀ᵐ t : ℝ, ∀ k, S k z (spectral t) = (FixedR33.incident q).E k z (spectral t) :=
  ae_all_iff.mpr fun k ↦ series_ae k (S k) (hM k) (hS k) z

#print axioms series_ae_all_cusps

end Lemma07
end R42
end GoldbachBelowTwo.Hydra051.Independent
