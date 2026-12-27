import Rank83
import Select83
import Range83

/-! Keep the negative constant in each error alternative. The rank
refund discards its old credit before taking the improved credit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Tight83
open Finset Real Sift Charge55 Window78
open private Article169.A77N16.shared Article169.A77N16.shared_nn from A77N16
variable {N : ℕ}

section Refund
open B81N14
theorem common (hn : threshold ≤ N) (he : Even N) :
    0.106 * Next75A15.singlePairs N + A81N20.recovered N ≤ B81N14.common N := by
  have hr := rent_nn N
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ A81N14.shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  unfold rent at hr
  unfold B81N14.common carry Window79.extra singles
  linarith only [A79N16.orient_nn N,A79N08.early_nn N,hb,hs,A78N03.credit_nonneg N 0.222,
    A79N08.choice_nonneg N,A79N13.returned_nonneg N,A79N13.anchorErr_nonneg N,
    A79N13.gain_nonneg N,hr,A79N04.Estimate.fee_nonneg N,A80N13.uplift_nonneg hn he,
    Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card,free_nn N]

theorem net_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ Rank83.net N := by
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  have hm : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (A81N13.extra_nonneg hn)
      (mul_nonneg (by norm_num) (A81N04.earlyRebate_nonneg N))))
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (A81N04.retainedRebate_nonneg N))) (le_max_left _ _)
  unfold Rank83.net kept refund
  linarith only [ht,common hn he,Article169.A77N16.shared_nn N,A79N16.fee_nn N 1,
    A81N18.Reserve.spare_nn N,A81N18.Reserve.third_nn N,hm,A81N19.retained_gain hn,B81N19.keeps N]
end Refund

theorem budgets (hn : threshold ≤ N) (herr : totalErr N ≤ 0.000186 * H N) :
    A81N16.pairErr N ≤ 0.00019982365080000930 * H N ∧
    A81N16.shortErr N ≤ 0.00016833308903000744 * H N := by
  have hp := P13.hpos (above hn)
  have hi : 0 ≤ A81N16.improvement N := by
    unfold A81N16.improvement
    exact (le_max_left _ _).trans (le_max_left _ _)
  constructor <;>
    simp only [A81N16.pairErr,A81N16.shortErr,
      A80N16.pairBill,A80N16.shortBill,A79N16.debit,add_max] <;>
    apply max_le <;>
    linarith only [herr,hi,hp,A79N16.split_marked N,
      R70A12.marked_le N,A79N16.fee_nn N 1,A79N16.fee_nn N 2,
      A79N16.fee_nn N 3,A79N16.fee_nn N 4]

theorem medium (hn : threshold ≤ N) (herr : totalErr N ≤ 0.000285 * H N) :
    A81N16.pairErr N ≤ 0.000595823650800015 * H N ∧
    A81N16.shortErr N ≤ 0.000564333089030012 * H N := by
  have hp := P13.hpos (above hn)
  have hi : 0 ≤ A81N16.improvement N := by
    unfold A81N16.improvement
    exact (le_max_left _ _).trans (le_max_left _ _)
  constructor <;>
    simp only [A81N16.pairErr,A81N16.shortErr,
      A80N16.pairBill,A80N16.shortBill,A79N16.debit,add_max] <;>
    apply max_le <;>
    linarith only [herr,hi,hp,A79N16.split_marked N,
      R70A12.marked_le N,A79N16.fee_nn N 1,A79N16.fee_nn N 2,
      A79N16.fee_nn N 3,A79N16.fee_nn N 4]

theorem row_margin (hn : threshold ≤ N) (he : Even N) :
    max (65.201091951056 * H N - 2 * (H N / 10^143))
      (66.58703872888374 * H N +
       66.587100635461 * (H N / Real.log N) +
       A81N17.returned N -
       18.00000000000018 * totalErr N) <
    Pool76.bill N - Ledger77.refund N +
      18 * ((D b170 N : ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hp := P13.hpos (above hn)
  have ha := Ledger77.account hn
  unfold A81N17.returned
  apply max_lt
  · linarith only [ha, Floor82.positive hn he, hp]
  · linarith only [ha, A81N17.sieve_signed hn he, hp,
      div_nonneg hp.le (Real.log_natCast_nonneg N)]
#print axioms net_nn
#print axioms budgets
#print axioms medium
#print axioms row_margin
