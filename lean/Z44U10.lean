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
namespace Lemma10

/-- A single cusp reindexing works at every spectral parameter, including for mode zero. -/
theorem line_eq {q : ℕ} [NeZero q] (D E : R42.GermR42.SeriesData q) :
    ∃ e : D.ι ≃ E.ι, ∀ j t w b n,
      R42.SpaceR42.line D t j w b n = R42.SpaceR42.line E t (e j) w b n := by
  obtain ⟨d, hd⟩ := R42.GermR42.axis D
  obtain ⟨a, ha⟩ := R42.GermR42.axis E
  refine ⟨d.trans a.symm, ?_⟩
  intro j t w b n
  have hv : R42.SpaceR42.value D j t = R42.SpaceR42.value E ((d.trans a.symm) j) t := by
    funext z
    unfold R42.SpaceR42.value
    rw [hd, ha, Equiv.trans_apply, Equiv.apply_symm_apply]
  -- At fixed t the functions passed to limUnder coincide, even without convergence.
  unfold R42.SpaceR42.line R42.ModesR42.coeff
  rw [hv]

theorem waves_eq {q : ℕ} [NeZero q] (D E : R42.GermR42.SeriesData q)
    (w b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    R42.FormR42.waves D w b h n f = R42.FormR42.waves E w b h n f := by
  -- Positivity is part of the waves interface, but line_eq holds for all modes.
  clear hh hn
  obtain ⟨e, he⟩ := line_eq D E
  unfold R42.FormR42.waves
  refine Fintype.sum_equiv e _ _ ?_
  intro j
  simp_rw [he j]

#print axioms line_eq
#print axioms waves_eq

end Lemma10
end R44
end GoldbachBelowTwo.Hydra051.Independent
