import Window78
import A78N06
import A78N12

/-! Effective cuts at the article threshold. Preserve the contribution
of the marked windows. The grid has only logarithmically many cells;
a bound on the sampled arithmetic errors is still required. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000
open scoped Classical
namespace Article169.Effective78
open Finset Sift Charge55 Filter
open B76N17 (singleErr)
open Next75A17 (pairErr)
variable {N : ℕ}

def returned (N : ℕ) :=
  5.3207547 * Third58.refund N + 23.3207546 * A78N17.plus00 N +
    28.8436751 * pairErr N + 25.6738637 * singleErr N +
    40.504052400000405040524 * A77N10.windowErr N

theorem returned_nn (N : ℕ) : 0 ≤ returned N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := A78N17.plus_nonneg N
  have ht := A77N10.window_nonneg N
  unfold returned
  positivity

theorem pooled (hn : threshold ≤ N) (he : Even N)
    (h : 18.00000000000018 * totalErr N + 22.504052400000405040524 * R70A12.markedErr N ≤
      1.317842114376846792 * H N + 65.06427 * (H N / Real.log N) + returned N) :
    Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := A78N17.sieve_signed hn he
  unfold Budget64.S at hs
  unfold R
  unfold returned at h
  have hp := P13.hpos (above hn)
  linarith only [hs,h,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem pooled_of_error (hn : threshold ≤ N) (he : Even N)
    (h : totalErr N ≤ 0.03253605593243869 * H N) : Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := A78N17.floor_bound hn he
  unfold Budget64.S at hs
  unfold R
  linarith only [hs,h,P13.hpos (above hn)]

theorem pooled_of_grid (hn : threshold ≤ N) (he : Even N)
    (h : A78N12.residual N ≤ 0.01804618493243869 * H N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hp := pooled_of_error hn he (by linarith only [A78N12.total hn he,h])
  exact ⟨hp,(Budget64.exact_rows hn _).mp hp⟩

theorem finite_support (hn : threshold ≤ N) (he : Even N) :
    0.07510365193186996 * H N + 5.53573939858681188 * (H N / Real.log N) +
      A78N09.credit N - A78N09.net N - 4.475 * totalErr N - Cover78.net N <
      ((Reduced77.other N).card:ℝ) := by
  linarith only [Cover78.other hn he,A78N09.optimized hn he,P13.hpos (above hn)]

theorem other_count (hn : threshold ≤ N) (he : Even N) :
    0.07510365193186996 * H N + 5.53573939858681188 * (H N / Real.log N) +
      A78N09.credit N - A78N09.net N - 4.475 * totalErr N - Cover78.net N < (D b170 N:ℝ) := by
  linarith only [finite_support hn he,Reduced77.split hn,Nat.cast_nonneg (α:=ℝ) (Band59.short N).card]

theorem eventual_other : ∀ᶠ N : ℕ in atTop, Even N →
    0.07510365193186996 * H N + 5.53573939858681188 * (H N / Real.log N) +
      A78N19.improvement N - Cover78.net N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A78N19.sharp]
    with N hn hb ho he
  linarith only [Cover78.other hn he,ho he,Band55.small_error hn hb,P13.hpos (above hn),
    Reduced77.split hn,Nat.cast_nonneg (α:=ℝ) (Band59.short N).card]

#print axioms pooled_of_grid
#print axioms other_count
end Article169.Effective78
