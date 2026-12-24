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
namespace Lemma07
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

variable {q : ℕ} [NeZero q]

/-- The cusp reindexing depends only on the scalings and works for every continuation. -/
theorem raw_reindex {ι : Type} [Fintype ι] {σ : ι → SL2R}
    (hs : ∀ j, IsScalingMatrix q (σ j)) (hc : Covers q σ)
    (hi : ∀ j k, SameCusp q (σ j) (σ k) → j = k) :
    ∃ e : ι ≃ IndexB q, ∀ R : ι → Review208.Series,
      (∀ j z, MeromorphicOn (R j z) univ) →
      (∀ j z (s : HalfPlane), HasSum (cosetTerm (hs j) z s) (R j z s)) →
      ∀ j z (t : ℝ), AnalyticAt ℂ (R j z) (spectral t) →
        R j z (spectral t) = Regular60.E (e j) z (spectral t) := by
  obtain ⟨e, he, _⟩ := B20.trace_reindex hs hc hi
  refine ⟨e, ?_⟩
  intro R hm hsum j z t ha
  let E : IndexB q → Review208.Series := fun i ↦ R (e.symm i)
  have hE : IncomingSeries E := by
    intro i w
    refine ⟨hm _ w, fun s ↦ ?_⟩
    have eq := (hsum (e.symm i) w s).unique ((he _).2 w s)
    rw [e.apply_symm_apply] at eq
    exact eq.trans (((prescribed_incoming q).1 i w).2 s)
  have h : AnalyticAt ℂ (E (e j) z) (spectral t) := by simpa [E] using ha
  simpa [E] using incoming_unique hE (e j) h

set_option maxHeartbeats 250000

private theorem agree_axis (a b : IndexB q) (z : ℍ)
    (h : (fun u : ℝ ↦ Regular60.E a z (spectral u)) =ᵐ[volume]
      (fun u ↦ Regular60.E b z (spectral u))) (t : ℝ) :
    Regular60.E a z (spectral t) = Regular60.E b z (spectral t) := by
  have hz : Continuous (fun u : ℝ ↦ (z, u)) := continuous_const.prodMk continuous_id
  have h₁ := (GlobalR33.joint_E a).comp hz
  have h₂ := (GlobalR33.joint_E b).comp hz
  exact congrFun (Measure.eq_of_ae_eq h h₁ h₂) t

/-- Fix the index chosen by R33 using the reference system only to compare regular series. -/
theorem along_regular (J : Incident q) (R : J.ι → Review208.Series)
    (hm : ∀ j z, MeromorphicOn (R j z) univ)
    (hsum : ∀ j z (s : HalfPlane), HasSum (cosetTerm (J.hs j) z s) (R j z s))
    (j : J.ι) (z : ℍ) (t : ℝ) (ha : AnalyticAt ℂ (R j z) (spectral t)) :
    R j z (spectral t) = Regular60.E (ExplicitR33.index J j) z (spectral t) := by
  obtain ⟨e, he⟩ := raw_reindex J.hs J.hc J.hi
  have hJ := he J.E (fun k w ↦ (J.cont k w).1) (fun k w ↦ (J.cont k w).2)
  have hagree : (fun u : ℝ ↦ Regular60.E (e j) z (spectral u)) =ᵐ[volume]
      (fun u ↦ Regular60.E (ExplicitR33.index J j) z (spectral u)) := by
    filter_upwards [J.coeff j, ExplicitR33.agree J j] with u hu hv
    have heq : J.E j z (spectral u) = Regular60.E (ExplicitR33.index J j) z (spectral u) :=
      hv z
    exact (hJ j z u (hu.1 z)).symm.trans heq
  have hfix := agree_axis (e j) (ExplicitR33.index J j) z hagree t
  exact (he R hm hsum j z t ha).trans hfix

/-- Analyticity off 1 gives agreement at every point on the spectral line. -/
theorem along (J : Incident q) (R : J.ι → Review208.Series)
    (hm : ∀ j z, MeromorphicOn (R j z) univ)
    (ha : ∀ j z (s : ℂ), s ≠ 1 → AnalyticAt ℂ (R j z) s)
    (hsum : ∀ j z (s : HalfPlane), HasSum (cosetTerm (J.hs j) z s) (R j z s))
    (j : J.ι) (z : ℍ) (t : ℝ) :
    R j z (spectral t) = Regular60.E (ExplicitR33.index J j) z (spectral t) := by
  refine along_regular J R hm hsum j z t (ha j z (spectral t) ?_)
  intro h
  have h' := congrArg Complex.re h
  norm_num [spectral, Complex.div_re] at h'

#print axioms raw_reindex
#print axioms along_regular
#print axioms along

end Lemma07
end R37
end GoldbachBelowTwo.Hydra051.Independent
