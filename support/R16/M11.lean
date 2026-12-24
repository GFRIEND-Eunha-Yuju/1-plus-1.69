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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace M11

/-- A bump isolating any prescribed positive multiple of q in the E11 chart. -/
theorem unit_at (q : ℕ) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) (c : R8.E11.Moduli q) :
    ∃ f : ℝ → ℂ, FoldPairs.test f ∧ R11.Sampling.White f ∧
      ∀ d : R8.E11.Moduli q, f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / d.val) =
        if d = c then 1 else 0 := by
  let A := 4 * Real.pi * Real.sqrt ((h : ℝ) * n)
  have hA : 0 < A := by unfold A; positivity
  have hc : 0 < (c.val : ℝ) := Nat.cast_pos.mpr c.property.1
  let x := A / c.val
  have hx : 0 < x := div_pos hA hc
  -- The gap from x to A / (c.val + 1) is a lower bound on both sides.
  let r := x / ((c.val : ℝ) + 1)
  have hr : 0 < r := by unfold r; positivity
  have hrx : r < x := div_lt_self hx (by linarith)
  let β : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩
  let g := fun y => (β y : ℂ)
  have sub : tsupport g ⊆ Metric.closedBall x r := by
    change tsupport g ⊆ Metric.closedBall x β.rOut
    rw [← β.tsupport_eq]
    apply closure_mono
    intro y
    simp [Function.mem_support, g]
  have tg : FoldPairs.test g := by
    refine ⟨R11.Sampling.real_smooth β.contDiff,
      (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport g) sub, ?_⟩
    intro y hy
    have t := sub hy
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at t
    exact show 0 < y by linarith
  refine ⟨g, tg, fun y => ⟨β.nonneg, rfl⟩, ?_⟩
  intro d
  by_cases e : d = c
  · rw [ite_eq_left e, e]
    change (β x : ℂ) = 1
    rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le), Complex.ofReal_one]
  · rw [ite_eq_right e]
    have hd : 0 < (d.val : ℝ) := Nat.cast_pos.mpr d.property.1
    let y := A / d.val
    have hy : 0 < y := div_pos hA hd
    have xc : x * c.val = A := div_mul_cancel₀ _ hc.ne'
    have yd : y * d.val = A := div_mul_cancel₀ _ hd.ne'
    have ne : d.val ≠ c.val := fun he => e (Subtype.ext he)
    have gap : β.rOut ≤ dist y x := by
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
    change (β y : ℂ) = 0
    rw [β.zero_of_le_dist gap, Complex.ofReal_zero]

theorem exists_unit (q : ℕ) [NeZero q] {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    ∃ (c : R8.E11.Moduli q) (f : ℝ → ℂ), FoldPairs.test f ∧ R11.Sampling.White f ∧
      ∀ d : R8.E11.Moduli q, f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / d.val) =
        if d = c then 1 else 0 := by
  exact ⟨⟨q, NeZero.pos q, dvd_refl q⟩, unit_at q hh hn _⟩

#print axioms unit_at
#print axioms exists_unit

end M11
end R16
end GoldbachBelowTwo.Hydra051.Independent
