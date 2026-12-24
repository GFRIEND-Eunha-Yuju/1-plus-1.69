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
namespace Lemma02

theorem weyl_law {ι : Type} (e : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun T : ℝ ↦ (Nat.card {i : ι // ‖spec (e i)‖ ≤ T} : ℝ) / T^2) atTop (𝓝 c))
    (cut : ∀ x : ℝ, 1 ≤ x → ∀ i, ‖spec (e i)‖ ≤ Real.sqrt (x - 1/4) ↔ e i ≤ x) :
    R10.Resolution.Law e := by
  refine ⟨c, hc, ?_⟩
  have shift : Tendsto (fun x : ℝ ↦ x - 1/4) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  have small : Tendsto (fun x : ℝ ↦ (1/4) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have one : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have prod := (h.comp (Real.tendsto_sqrt_atTop.comp shift)).mul (one.sub small)
  rw [sub_zero, mul_one] at prod
  refine prod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have xpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpos : 0 < x - 1/4 := by linarith
  have ratio : 1 - (1/4) / x = (x - 1/4) / x := by rw [sub_div, div_self xpos.ne']
  simp only [Function.comp_apply, Real.sq_sqrt hpos.le, ratio,
    Nat.card_congr (Equiv.subtypeEquivRight (cut x hx)), div_mul_div_cancel₀ hpos.ne']

#print axioms weyl_law

end Lemma02
end R44
end GoldbachBelowTwo.Hydra051.Independent
