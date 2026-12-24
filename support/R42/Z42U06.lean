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
namespace Lemma06
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- In the fixed system the chosen reindexing identifies both rows at every parameter. -/
theorem col (q : ℕ) [NeZero q] :
    ∃ e : IndexB q ≃ (FixedR33.incident q).ι, ∀ t i,
      (FixedR33.incident q).X t (e i) = infinityW q t i ∧
      (FixedR33.incident q).Y t (e i) = frickeRows (infinityW q) t i := by
  obtain ⟨e, _, _, hx, hy, _⟩ := (R33.Lemma16.canonical_spatial q).choose_spec
  refine ⟨e.symm, fun t i ↦ ?_⟩
  have h := And.intro (hx t (e.symm i)) (hy t (e.symm i))
  rw [e.apply_symm_apply] at h
  exact h

#print axioms col

/-- All cusps and both rows agree off zero on a single full-measure set.
The constant term in `Fourier` is specified separately from the row. -/
theorem canonical {q : ℕ} [NeZero q] (J : Incident q) :
    ∃ e : J.ι ≃ IndexB q, ∀ᵐ t : ℝ, ∀ j, ∀ k : ℤ, k ≠ 0 →
      J.X t j k = infinityW q t (e j) k ∧
      J.Y t j k = frickeRows (infinityW q) t (e j) k := by
  obtain ⟨e, he⟩ := J.matching
  exact ⟨e, ae_all_iff.mpr he⟩

#print axioms canonical

end Lemma06
end R42
end GoldbachBelowTwo.Hydra051.Independent
