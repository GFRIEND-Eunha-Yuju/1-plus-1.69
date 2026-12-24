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
namespace R39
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
namespace Lemma01
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open Review208 Core22 Piece06 Measure22

/-- Integrability of the absolute coset sum implies integrability on the translation strip. -/
theorem back_strip {q : ℕ} [NeZero q] {σ : SL2R} (hσ : IsScalingMatrix q σ) {f : ℍ → ℂ}
    (hf : Measurable f) (hp : ∀ j : ℤ, ∀ x : ℍ, f ((ModularGroup.T ^ j) • x) = f x)
    (hs : ∀ z, Summable (fun i : Review208.Cosets hσ ↦ ‖f (Cosets21.point i z)‖))
    (hi : Integrable (fun z ↦ ∑' i : Review208.Cosets hσ, ‖f (Cosets21.point i z)‖)
      (areaAt q)) : IntegrableOn f Measure22.strip := by
  have : Countable (Cosets hσ) := Series21.countable_cosets hσ
  let P (i : Cosets hσ × ℤ) := ⇑(piece hσ i)
  have m (i) : Measurable (P i) := (piece hσ i).measurable
  have t (z : ℍ) := Piece09.prod_trace (τ := T_zpow_equiv) (E := strip)
    (f := f) existsUnique_T_zpow_re_mem_Ico hp (fun i : Cosets hσ ↦ Cosets21.point i z) (hs z)
  have he : (fun z ↦ ∑' i, ‖strip.indicator f (P i z)‖) =
      (fun z ↦ ∑' i : Cosets hσ, ‖f (Cosets21.point i z)‖) :=
    funext fun z ↦ (t z).2.2.2
  apply (integrable_indicator_iff measurable_strip).mp
  refine Piece08.integrable_of_integrable_tsum_norm_map m (Tess22.tiling hσ)
    (hf.indicator measurable_strip) ?_ (fun z ↦ (t z).1)
  rw [he]
  exact hi

#print axioms back_strip

end Lemma01
end R39
end GoldbachBelowTwo.Hydra051.Independent
