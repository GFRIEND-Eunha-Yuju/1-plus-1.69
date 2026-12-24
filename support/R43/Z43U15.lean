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
namespace R43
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
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The Maass mass on a closed real window is independent of the choice of bases. -/
theorem mc_basis_eq (D E : Original.Bases) (q : ℕ) [NeZero q] {T : ℝ} (hT : 1 ≤ T)
    {n : ℕ} (hn : 0 < n) :
    R42.QuadR42.mc D q T n = R42.QuadR42.mc E q T n := by
  rw [R42.QuadR42.mc_eq D q hT hn, R42.QuadR42.mc_eq E q hT hn,
    R42.Lemma11.maass_sum, R42.Lemma11.maass_sum]
  apply congrArg (fun x : ℝ ↦ 4 * x)
  let A := D.atQ q
  let C := E.atQ q
  have rot := B4.rotate (Article5.atI A.toPair) (Article5.atI C.toPair) T hn
  change B4.moment A.S.F.ev A.S.F.form (mc17 (A.S.base A.H).discrete T) n =
    B4.moment C.S.F.ev C.S.F.form (mc17 (C.S.base C.H).discrete T) n at rot
  simpa only [B4.moment, fun i ↦ A.S.sample A.H i hn,
    fun i ↦ C.S.sample C.H i hn, R6.Sources.cosh_param] using rot

/-- The same constant from the witnessing bases works on any prescribed bases. -/
theorem mc_on (h : R42.QuadR42.First) (D : Original.Bases) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
        R42.QuadR42.mc D q T n ≤ M * R28.Lemma44.reduced q n T ε := by
  obtain ⟨E, bound⟩ := h
  intro ε hε
  obtain ⟨M, hM, hbound⟩ := bound ε hε
  refine ⟨M, hM, ?_⟩
  intro q _ T hT n hn
  rw [mc_basis_eq D E q hT hn]
  exact hbound q T hT n hn

#print axioms mc_basis_eq
#print axioms mc_on

end Lemma15
end R43
end GoldbachBelowTwo.Hydra051.Independent
