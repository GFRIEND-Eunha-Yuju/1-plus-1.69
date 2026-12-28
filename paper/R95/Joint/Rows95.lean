import A95N03
import A95N09

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Rows95
open Finset Real Sift Charge55
open A94N09 (scale_ge)
open A95N09.Pool (uplift ledger)
variable {N : ℕ}
open Angle Tables Pricing
open Budget64 (rowFee edgeFee)
open A93N10 (defect hits)
open Rows94 (retained retained_nn gain)
theorem signed_full (hn : threshold ≤ N) (he : Even N) :
    66.841589428591575400 * H N + 66.841589428741624570 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N + uplift N < Budget64.S N := by
  have h := ledger hn he
  unfold A86N17.saved at h
  unfold A93N09.gain retained
  linarith only [h,A95N03.slack hn he,A93N03.pure_slack hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.841885791360575400 * H N < Budget64.S N := by
  have h := signed_full hn he
  unfold A94N09.Pool.gain uplift at h
  linarith only [h,scale_ge hn,(A95N09.diagonal_gain hn he).2,retained_nn hn,
    A78N17.plus_nonneg N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The threshold and predicates agree with Overlap93.fixed_rows. -/
theorem fixed_rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.528028526585 ∧
    Budget64.rowFee N < 1.528028526585 ∧
    66.841885791360575400 * H N < Budget64.S N := by
  rw [← Nero.e] at hn
  have hp := P13.hpos (above hn)
  have hf : Budget64.rowFee N < 1.528028526585 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hf.le,hf,positive hn he⟩

#print axioms signed_full
#print axioms fixed_rows
end Article169.Rows95
