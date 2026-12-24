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
namespace Lemma01
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- A nonnegative smooth test equal to one near the selected node and zero
at every other admissible node. -/
theorem normalized_bump {q h n : ℕ} [NeZero q] (hh : 0 < h) (hn : 0 < n) (c : AdmC q) :
    ∃ f : ℝ → ℂ, FoldPairs.test f ∧ White f ∧ R11.Sampling.UnitAt q h n c f ∧
      (∀ x, (f x).re ≤ 1) ∧ (∀ᶠ x in 𝓝 (R11.Sampling.node q h n c), f x = 1) := by
  have hq := NeZero.pos q
  let A := 4 * Real.pi * Real.sqrt ((h : ℝ) * n) / Real.sqrt q
  have hA : 0 < A := by unfold A; positivity
  let x := R11.Sampling.node q h n c
  have hx : 0 < x := by
    have hc := c.property.1
    unfold x R11.Sampling.node
    positivity
  -- The reciprocal coordinate recovers the integer modulus at each node.
  have recover (d : AdmC q) : A / R11.Sampling.node q h n d = (d.val : ℝ) := by
    have eq : R11.Sampling.node q h n d = A / d.val := by
      unfold R11.Sampling.node A
      rw [div_div, mul_comm (Real.sqrt q)]
    rw [eq, div_div_cancel₀ hA.ne']
  let U := Ioi (0 : ℝ) ∩ (fun y : ℝ => A / y) ⁻¹' Ioo ((c.val : ℝ) - 1) (c.val + 1)
  have hU : U ∈ 𝓝 x := by
    have ht : ContinuousAt (fun y : ℝ => A / y) x :=
      continuousAt_const.div continuousAt_id hx.ne'
    refine inter_mem (Ioi_mem_nhds hx) (ht.preimage_mem_nhds ?_)
    change Ioo ((c.val : ℝ) - 1) (c.val + 1) ∈ 𝓝 (A / R11.Sampling.node q h n c)
    rw [recover]
    exact Ioo_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_one _)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let β : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let g := fun y => (β y : ℂ)
  have sub : tsupport g ⊆ Metric.closedBall x r := by
    change tsupport g ⊆ Metric.closedBall x β.rOut
    rw [← β.tsupport_eq]
    apply closure_mono
    intro y
    simp [Function.mem_support, g]
  have tg : FoldPairs.test g :=
    ⟨R11.Sampling.real_smooth β.contDiff,
      (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport g) sub,
      fun _ hy => (hsub (sub hy)).1⟩
  have plateau : ∀ᶠ y in 𝓝 x, g y = 1 := by
    filter_upwards [β.eventuallyEq_one] with y hy
    change β y = 1 at hy
    exact (congrArg Complex.ofReal hy).trans Complex.ofReal_one
  refine ⟨g, tg, fun _ => ⟨β.nonneg, rfl⟩, ?_, fun _ => β.le_one, plateau⟩
  intro d
  change g (R11.Sampling.node q h n d) = _
  by_cases e : d = c
  · rw [ite_eq_left e, e]
    exact plateau.self_of_nhds
  rw [ite_eq_right e]
  have hdist : β.rOut ≤ dist (R11.Sampling.node q h n d) x := by
    apply le_of_not_gt
    intro hlt
    have hm := (hsub (Metric.mem_closedBall.mpr hlt.le)).2
    change A / R11.Sampling.node q h n d ∈ Ioo ((c.val : ℝ) - 1) (c.val + 1) at hm
    rw [recover, mem_Ioo] at hm
    have h₁ : c.val < d.val + 1 := by exact_mod_cast (sub_lt_iff_lt_add.mp hm.1)
    have h₂ : d.val < c.val + 1 := by exact_mod_cast hm.2
    exact e (Subtype.ext (by omega))
  exact (congrArg Complex.ofReal (β.zero_of_le_dist hdist)).trans Complex.ofReal_zero

#print axioms normalized_bump

end Lemma01
end R43
end GoldbachBelowTwo.Hydra051.Independent
