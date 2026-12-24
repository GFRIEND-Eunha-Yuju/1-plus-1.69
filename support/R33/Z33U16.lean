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
namespace R33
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

/-- Retain the reindexing in the construction of `Article5.hasIncident`.
The coefficient rows are fixed for every parameter. Both spatial expansions hold
on a single full-measure set for all cusps. -/
theorem canonical_spatial (q : ℕ) [NeZero q] :
    ∃ J : Incident q, ∃ e : J.ι ≃ IndexB q,
      (∀ j, J.E j = Regular60.E (e j)) ∧
      (∀ j z t, AnalyticAt ℂ (J.E j z) (spectral t)) ∧
      (∀ t j, J.X t j = infinityW q t (e j)) ∧
      (∀ t j, J.Y t j = frickeRows (infinityW q) t (e j)) ∧
      ∀ᵐ t : ℝ, ∀ j,
        Fourier t (fun z ↦ J.E j z (spectral t)) (infinityW q t (e j)) ∧
        Fourier t (fun z ↦ J.E j (fricke q (NeZero.pos q) • z) (spectral t))
          (frickeRows (infinityW q) t (e j)) := by
  obtain ⟨σ, hs, ho, hc⟩ := Bridge38.cover q (NeZero.pos q)
  have hi : ∀ i j, SameCusp q (σ i) (σ j) → i = j := by
    intro i j h
    apply Subtype.ext
    exact (ho i).trans (((same_iff_orbit (hs i) (hs j)).mp h).trans (ho j).symm)
  let _ : Fintype (Review205.Seeds q) := Fintype.ofEquiv _ (seedEquiv q)
  obtain ⟨e, he, _⟩ := B20.trace_reindex hs hc hi
  let J : Incident q :=
    ⟨Review205.Seeds q, inferInstance, σ, hs, hc, hi, fun j ↦ Regular60.E (e j),
      fun j z ↦ ⟨((prescribed_incoming q).1 (e j) z).1, (he j).2 z⟩,
      fun t j ↦ infinityW q t (e j),
      fun t j ↦ frickeRows (infinityW q) t (e j), by
        intro j
        filter_upwards [spatial_constructed q] with t ht
        exact ⟨fun z ↦ Regular60.analytic (e j) z t, ht (e j)⟩⟩
  refine ⟨J, e, fun _ ↦ rfl, fun j ↦ Regular60.analytic (e j),
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  filter_upwards [spatial_constructed q] with t ht
  exact fun j ↦ ht (e j)

/-- A single incident system realizes the regular series along the entire spectral axis. -/
theorem canonical : ∀ q : ℕ, ∀ [NeZero q], ∃ J : Incident q, ∃ e : J.ι ≃ IndexB q,
    (∀ j, J.E j = Regular60.E (e j)) ∧
    (∀ j z t, AnalyticAt ℂ (J.E j z) (spectral t)) := by
  intro q hq
  obtain ⟨J, e, hE, ha, _⟩ := canonical_spatial q
  exact ⟨J, e, hE, ha⟩

#print axioms canonical_spatial
#print axioms canonical

end Lemma16
end R33
end GoldbachBelowTwo.Hydra051.Independent
