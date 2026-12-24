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
namespace Lemma19
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- A bump at the first sampling node, constant on a neighborhood of that node. -/
theorem one_anchor_plateau {q n : ℕ} [NeZero q] (hn : 0 < n) :
    ∃ f : ℝ → ℂ, FoldPairs.test f ∧ White f ∧
      R11.Sampling.UnitAt q 1 n ⟨1, one_pos, Nat.coprime_one_left _⟩ f ∧
      (∀ y, ‖f y‖ ≤ 1) ∧
      (∃ X : ℝ, 0 < X ∧ tsupport f ⊆ Ioo X (2 * X)) ∧
      (∀ᶠ y in 𝓝 (R11.Sampling.node q 1 n ⟨1, one_pos, Nat.coprime_one_left _⟩),
        f y = 1) := by
  have hq := NeZero.pos q
  let c : AdmC q := ⟨1, one_pos, Nat.coprime_one_left _⟩
  let x := 4 * Real.pi * Real.sqrt (((1 : ℕ) : ℝ) * n) / Real.sqrt q
  have hx : 0 < x := by unfold x; positivity
  have heq (d : AdmC q) : R11.Sampling.node q 1 n d = x / d.val := by
    unfold R11.Sampling.node x
    rw [div_div, mul_comm (Real.sqrt q)]
  have hc : R11.Sampling.node q 1 n c = x := by
    rw [heq]
    simp [c]
  let β : ContDiffBump x := ⟨x / 8, x / 4, by positivity, by linarith⟩
  let g := fun y => (β y : ℂ)
  have sub : tsupport g ⊆ Metric.closedBall x (x / 4) := by
    change tsupport g ⊆ Metric.closedBall x β.rOut
    rw [← β.tsupport_eq]
    apply closure_mono
    intro y
    simp [Function.mem_support, g]
  have band : tsupport g ⊆ Ioo (2 * x / 3) (2 * (2 * x / 3)) := by
    intro y hy
    have t := sub hy
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at t
    exact ⟨by linarith, by linarith⟩
  have tg : FoldPairs.test g := by
    refine ⟨R11.Sampling.real_smooth β.contDiff,
      (isCompact_closedBall x (x / 4)).of_isClosed_subset (isClosed_tsupport g) sub, ?_⟩
    intro y hy
    exact lt_trans (by positivity : (0 : ℝ) < 2 * x / 3) (band hy).1
  have flat : ∀ᶠ y in 𝓝 (R11.Sampling.node q 1 n c), g y = 1 := by
    rw [hc]
    filter_upwards [β.eventuallyEq_one] with y hy
    change β y = 1 at hy
    exact (congrArg Complex.ofReal hy).trans Complex.ofReal_one
  refine ⟨g, tg, fun y => ⟨β.nonneg, rfl⟩, ?_, ?_, ⟨2 * x / 3, by positivity, band⟩, flat⟩
  · intro d
    change g (R11.Sampling.node q 1 n d) = if d = c then 1 else 0
    by_cases e : d = c
    · rw [ite_eq_left e, e]
      exact flat.self_of_nhds
    · rw [ite_eq_right e, heq]
      have hn1 : d.val ≠ 1 := fun h1 => e (Subtype.ext h1)
      have dp := d.property.1
      have l : 2 ≤ (d.val : ℝ) := by exact_mod_cast (show 2 ≤ d.val by omega)
      have y : x / d.val ≤ x / 2 := div_le_div_of_nonneg_left hx.le (by norm_num) l
      have k : β.rOut ≤ dist (x / d.val) x := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        change x / 4 ≤ _
        linarith
      simp only [g, β.zero_of_le_dist k, Complex.ofReal_zero]
  · intro y
    exact (Complex.norm_of_nonneg (β.nonneg' y)).le.trans β.le_one

theorem one_anchor {q n : ℕ} [NeZero q] (hn : 0 < n) :
    ∃ f : ℝ → ℂ, FoldPairs.test f ∧ White f ∧
      R11.Sampling.UnitAt q 1 n ⟨1, one_pos, Nat.coprime_one_left _⟩ f ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ ∃ X : ℝ, 0 < X ∧ tsupport f ⊆ Ioo X (2 * X) := by
  obtain ⟨f, ht, hw, hu, hb, hs, _⟩ := one_anchor_plateau (q := q) hn
  exact ⟨f, ht, hw, hu, hb, hs⟩

#print axioms one_anchor_plateau
#print axioms one_anchor

end Lemma19
end R43
end GoldbachBelowTwo.Hydra051.Independent
