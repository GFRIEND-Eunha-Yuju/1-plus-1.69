import Cost86
import A86N11

/-! Rerun the corrected rank argument of A85N12 with the product
sieve instead of the single-coordinate estimate. Remove the earlier
rebate before booking this improvement. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.Rank86
open Real Finset Charge55 A85N12
open B81N14 (carry free singles excess third side fourth)
open A81N14 (shortfall)
open private Article169.B81N14.mixed_price from B81N14
open private Article169.A77N16.shared Article169.A77N16.exact0 Article169.A77N16.shared_nn from A77N16
variable {N : ℕ}

def kept (N : ℕ) := saved N - B81N19.combined N + A80N19.offGain80 N

theorem kept_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ kept N := by
  have hr := B81N14.rent_nn N
  unfold B81N14.rent at hr
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hj : 0 ≤ Next75A15.singlePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ho : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    have hm := le_max_left (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
      (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N)
    linarith only [hm,A81N13.extra_nonneg hn,A81N04.earlyRebate_nonneg N,
      A81N04.retainedRebate_nonneg N]
  unfold kept saved rankCredit B81N14.common carry Window79.extra singles
  linarith only [ht,hj,A79N16.orient_nn N,A79N08.early_nn N,hb,hs,
    A78N03.credit_nonneg N 0.222,A79N08.choice_nonneg N,A79N13.returned_nonneg N,
    A79N13.anchorErr_nonneg N,A79N13.gain_nonneg N,hr,A79N04.Estimate.fee_nonneg N,
    A80N13.uplift_nonneg hn he,Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card,
    B81N14.free_nn N,B81N14.excess_nn true hn,Article169.A77N16.shared_nn N,A81N18.Reserve.third_nn N,
    ho]

theorem bound (hn : threshold ≤ N) (he : Even N) :
    2.599328975459101343 * H N +
    6.188800375842063396 * (H N / Real.log N) -
    0.000558000066730 * H N -
    A81N14.residual N - A79N08.higher N + kept N + B81N20.margin N < (Article169.D b170 N : ℝ) := by
  obtain ⟨a⟩ := exists_account hn he
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have ha := B81N14.aggregate true hn
  norm_num [third, fourth, side] at ha
  unfold kept saved rankCredit B81N14.common A79N08.higher
  linarith only [hp,hh,ha,grouped a hn,before a hn he,
    balance a hn he,Product86.off_diagonal hn he,
    A79N04.book hn,Balance78.separate hn,
    Article169.B81N14.mixed_price hn he,Article169.A77N16.exact0 hn he,
    lower_error a hn he,quartic a hn he,A81N14.signed_eq N]


theorem margin (hn : threshold ≤ N) (he : Even N) :
    2.598981723483641005 * H N + 6.189014563191332844 * (H N / log N) + kept N <
      A81N14.residual N + A79N08.higher N +
      ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := bound hn he
  unfold B81N20.margin at h
  have hp := P13.hpos (above hn)
  linarith only [h,hp,div_nonneg hp.le (log_natCast_nonneg N)]

def openCost (N : ℕ) := A85N11.rest N - A85N11.returned N - 0.356 * A78N17.plus00 N

theorem joint (hn : threshold ≤ N) (he : Even N) :
    2.405619973719435 * H N + 6.189014563191332844 * (H N / log N) + kept N <
      A81N14.residual N + (500/89)*openCost N +
        ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := margin hn he
  unfold A79N08.higher at h
  unfold openCost
  linarith only [h,A86N11.budget hn he,P13.hpos (above hn)]

#print axioms kept_nn
#print axioms bound
#print axioms margin
#print axioms joint
end Article169.Rank86
