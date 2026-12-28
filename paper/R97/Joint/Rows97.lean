import A97N03
import A97N09

/-! Allocate the finer diagonal variation to the signed row bound.
The unused half of the old credit is kept as a separate nonnegative term. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.Rows97
open Finset Real Sift Charge55 Angle Tables Pricing
open Rows94 (retained retained_nn)
open A94N09 (scale)
open A95N09.Pool (uplift)
variable {N : ℕ}

theorem shifted_full (hn : threshold ≤ N) (he : Even N) :
    66.842115437030198542 * H N + 66.842115437247089287 * (H N / log N) +
      11.6595771 * A78N17.plus00 N + retained N < Budget64.S N := by
  have h := A97N03.signed_full hn he
  have hd := A97N09.positive_variation hn he
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold A94N09.Pool.gain uplift A93N09.gain scale at h
  unfold scale at hd
  linarith only [h,hd,(A93N09.sandwich hn he).1,hw,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.842115437030198542 * H N < Budget64.S N := by
  linarith only [shifted_full hn he,retained_nn hn,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms shifted_full

/-- The threshold and predicates agree with Overlap93.fixed_rows. -/
theorem fixed_rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.528015768491689756 ∧
    Budget64.rowFee N < 1.528015768491689756 ∧
    66.842115437030198542 * H N < Budget64.S N := by
  rw [← Nero.e] at hn
  have hp := P13.hpos (above hn)
  have hf : Budget64.rowFee N < 1.528015768491689756 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hf.le,hf,positive hn he⟩

#print axioms A97N03.signed_full
#print axioms positive
#print axioms fixed_rows

end Article169.Rows97
