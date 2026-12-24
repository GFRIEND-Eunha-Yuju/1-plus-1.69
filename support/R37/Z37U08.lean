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
namespace Lemma08
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- A finite cusp transversal with meromorphic continuations regular almost everywhere
on the spectral line, uniformly in the spatial point for each cusp. -/
structure Catalog (q : ℕ) [NeZero q] where
  ι : Type
  fin : Fintype ι
  σ : ι → SL2R
  hs : ∀ j, IsScalingMatrix q (σ j)
  hc : Review200.PrintedRaw.Covers q σ
  hi : ∀ j k, SameCusp q (σ j) (σ k) → j = k
  E : ι → Review208.Series
  cont : ∀ j z, MeromorphicOn (E j z) Set.univ ∧
    ∀ s : HalfPlane, HasSum (cosetTerm (hs j) z s) (E j z s.val)
  reg : ∀ j, ∀ᵐ t : ℝ, ∀ z, AnalyticAt ℂ (E j z) (spectral t)

attribute [instance] Catalog.fin

/-- The reindexing depends only on the cusp data and works at every regular parameter. -/
theorem along_regular {q : ℕ} [NeZero q] (S : Catalog q) :
    ∃ e : S.ι ≃ IndexB q, ∀ j, ∀ t : ℝ,
      (∀ z, AnalyticAt ℂ (S.E j z) (spectral t)) →
      ∀ z, S.E j z (spectral t) = Regular60.E (e j) z (spectral t) := by
  obtain ⟨e, he, _⟩ := B20.trace_reindex S.hs S.hc S.hi
  let E : IndexB q → Review208.Series := fun i ↦ S.E (e.symm i)
  have extE : IncomingSeries E := by
    intro i z
    refine ⟨(S.cont _ z).1, fun s ↦ ?_⟩
    have eq := ((S.cont (e.symm i) z).2 s).unique ((he _).2 z s)
    rw [e.apply_symm_apply] at eq
    exact eq.trans (((prescribed_incoming q).1 i z).2 s)
  refine ⟨e, ?_⟩
  intro j t ha z
  have h : AnalyticAt ℂ (E (e j) z) (spectral t) := by simpa [E] using ha z
  simpa [E] using incoming_unique extE (e j) h

/-- For each cusp the exceptional null set is independent of the spatial point. -/
theorem along {q : ℕ} [NeZero q] (S : Catalog q) :
    ∃ e : S.ι ≃ IndexB q, ∀ j, ∀ᵐ t : ℝ, ∀ z,
      S.E j z (spectral t) = Regular60.E (e j) z (spectral t) := by
  obtain ⟨e, he⟩ := along_regular S
  exact ⟨e, fun j ↦ (S.reg j).mono (fun t ht ↦ he j t ht)⟩

#print axioms along_regular
#print axioms along

end Lemma08
end R37
end GoldbachBelowTwo.Hydra051.Independent
