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
namespace R18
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
namespace P17

variable {q n : ℕ} [NeZero q]

/-- The gap to the next integer denominator bounds the distance on either side,
even when that denominator is excluded by coprimality. -/
theorem node_gap (hn : 0 < n) {c d : AdmC q} (hne : d ≠ c) :
    node q 1 n c / ((c.val : ℝ) + 1) ≤ dist (node q 1 n d) (node q 1 n c) := by
  let A := 4 * Real.pi * Real.sqrt (((1 : ℕ) : ℝ) * n) / Real.sqrt q
  have hq := NeZero.pos q
  have hA : 0 < A := by unfold A; positivity
  have form (a : AdmC q) : node q 1 n a = A / a.val := by
    unfold node A
    rw [div_div, mul_comm (Real.sqrt q)]
  rw [form d, form c]
  have hc : 0 < (c.val : ℝ) := Nat.cast_pos.mpr c.property.1
  have hd : 0 < (d.val : ℝ) := Nat.cast_pos.mpr d.property.1
  let x := A / c.val
  let y := A / d.val
  have hy : 0 < y := div_pos hA hd
  have xc : x * c.val = A := div_mul_cancel₀ _ hc.ne'
  have yd : y * d.val = A := div_mul_cancel₀ _ hd.ne'
  have ne : d.val ≠ c.val := fun e => hne (Subtype.ext e)
  change x / ((c.val : ℝ) + 1) ≤ dist y x
  rw [Real.dist_eq, div_le_iff₀ (by positivity)]
  rcases lt_or_gt_of_ne ne with hdc | hcd
  · have hle : (d.val : ℝ) + 1 ≤ c.val := by exact_mod_cast Nat.succ_le_of_lt hdc
    have hxy : x ≤ y := div_le_div_of_nonneg_left hA.le hd (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith only [xc, yd, hxy, mul_le_mul_of_nonneg_left hle hy.le]
  · have hle : (c.val : ℝ) + 1 ≤ d.val := by exact_mod_cast Nat.succ_le_of_lt hcd
    have hyx : y ≤ x := div_le_div_of_nonneg_left hA.le hc (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
    linarith only [xc, yd, mul_le_mul_of_nonneg_left hle hy.le]

/-- One real nonnegative test works for both signs. Its support stays strictly
inside the isolation radius, and its value is one near the chosen node. -/
theorem exists_unitAt_plateau (hn : 0 < n) (c : AdmC q) {U : Set ℝ}
    (hU : U ∈ 𝓝 (node q 1 n c)) :
    ∃ f : ℝ → ℂ, FoldPairs.test f ∧ White f ∧ UnitAt q 1 n c f ∧
      tsupport f ⊆ U ∧ (∀ᶠ y in 𝓝 (node q 1 n c), f y = 1) ∧
      tsupport f ⊆ Metric.ball (node q 1 n c) (node q 1 n c / ((c.val : ℝ) + 1)) ∧
      ∀ b : Bool, R10.Kuz.geo q b 1 n f = R11.H10.geoWeight q b 1 n c := by
  let x := node q 1 n c
  have hq := NeZero.pos q
  have hc := c.property.1
  have hx : 0 < x := by unfold x node; positivity
  let δ := x / ((c.val : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδx : δ < x := div_lt_self hx (by exact_mod_cast Nat.lt_succ_of_le hc)
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let r := min ε (δ / 2)
  have hr : 0 < r := lt_min hε (half_pos hδ)
  have hrδ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  let β : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f := fun y => (β y : ℂ)
  have sub : tsupport f ⊆ Metric.closedBall x r := by
    change tsupport f ⊆ Metric.closedBall x β.rOut
    rw [← β.tsupport_eq]
    apply closure_mono
    intro y
    simp [Function.mem_support, f]
  have hf : FoldPairs.test f := by
    refine ⟨R11.Sampling.real_smooth β.contDiff,
      (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport f) sub, ?_⟩
    intro y hy
    have t := sub hy
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at t
    exact show 0 < y by linarith only [t.1, hrδ, hδx]
  have hu : UnitAt q 1 n c f := by
    intro d
    change (β (node q 1 n d) : ℂ) = _
    by_cases e : d = c
    · rw [ite_eq_left e, e]
      change (β x : ℂ) = 1
      rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le), Complex.ofReal_one]
    · have gap : β.rOut ≤ dist (node q 1 n d) x := hrδ.le.trans (node_gap hn e)
      rw [ite_eq_right e, β.zero_of_le_dist gap, Complex.ofReal_zero]
  refine ⟨f, hf, fun y => ⟨β.nonneg, rfl⟩, hu,
    sub.trans ((Metric.closedBall_subset_closedBall (min_le_left ε (δ / 2))).trans hsub),
    ?_, sub.trans (Metric.closedBall_subset_ball hrδ), fun b => R11.Sampling.unit_geo b hu⟩
  filter_upwards [Metric.closedBall_mem_nhds x β.rIn_pos] with y hy
  exact (congrArg Complex.ofReal (β.one_of_mem_closedBall hy)).trans Complex.ofReal_one

/-- Non-vacuity in any prescribed open neighborhood of any admissible sample. -/
theorem exists_unitAt_open (hn : 0 < n) (c : AdmC q) {U : Set ℝ}
    (hU : IsOpen U) (hx : node q 1 n c ∈ U) :
    ∃ f : ℝ → ℂ, FoldPairs.test f ∧ White f ∧ UnitAt q 1 n c f ∧ tsupport f ⊆ U := by
  obtain ⟨f, hf, hw, hu, hs, _⟩ := exists_unitAt_plateau hn c (hU.mem_nhds hx)
  exact ⟨f, hf, hw, hu, hs⟩

end P17
end R18
end GoldbachBelowTwo.Hydra051.Independent
