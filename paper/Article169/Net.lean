import Article169.Balance
import Article169.Late
import Article169.Level
import Article169.Z12
import Article169.Z20
import Article169.J19

/-! An unconditional approximation to the actual signed pooled sieve.
The remaining lower estimate concerns a finite signed statistic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.Net
open Finset Real Sift Joint Moment
variable {N : ℕ}

theorem main_bound (hn : threshold ≤ N) (he : Even N) :
    (19188047:ℝ)/100000 * H N < principal N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h₁ := mul_le_mul_of_nonneg_left (Dilate.density hn he)
    (show 0 ≤ (9383:ℝ)/10000 * N / log N by positivity)
  have h₂ := mul_lt_mul_of_pos_right (Z12.pool_lower hn) (positive_density he ordinary)
  have hid : (9383:ℝ)/10000 * N / log N * (11361/1000 * CN N / log N) =
      9383/10000 * (11361/1000 * H N) := by unfold H; ring
  unfold principal
  linarith only [h₁,h₂,hid,P13.hpos (above hn)]

theorem pooled_of_deficit (hn : threshold ≤ N) (he : Even N) {er : ℝ}
    (h : deficit N ≤ (9753407/100000 + 18*er)*H N) : Pooled N er := by
  apply (criterion N er).mpr
  have hr : R < (943464:ℝ)/10000 := by norm_num [R]
  linarith only [main_bound hn he, h, mul_lt_mul_of_pos_right hr (P13.hpos (above hn))]

def score (N : ℕ) := 18 * Late.estimate N - Credit.debit N

theorem split (N : ℕ) :
    score N = 18 * Late.estimate N - V20.singleCost N - Z20.pairCost N +
      ∑ p ∈ Z20.rest3 N, U04.correction N p := by
  rw [score,Z20.debit_split]
  ring

theorem exact (N : ℕ) :
    sumAP N (small N ordinary) (combined N) =
      18 * sumAP N (small N ordinary) (fun _ => 1) - Credit.debit N := by
  rw [Credit.debit_eq,sub_neg_eq_add]
  unfold Moment.marked
  simp only [expand _ _ _ (is_prime N ordinary),mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [U04.combined_eq]
  ring

theorem accuracy (hn : threshold ≤ N) (he : Even N) :
    |sumAP N (small N ordinary) (combined N) - score N| ≤ H N / 10^106 := by
  rw [score,exact,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<18)]
  linarith only [Late.approximation hn he,P13.hpos (above hn)]

theorem signed_accuracy (hn : threshold ≤ N) (he : Even N) :
    |Article169.signed N (Tables.W N) - score N| ≤ 2 * H N / 10^100 := by
  have h := abs_sub_le (Article169.signed N (Tables.W N))
    (sumAP N (small N ordinary) (combined N)) (score N)
  linarith only [h,Joint.joint_error hn,accuracy hn he,P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) {er : ℝ}
    (h : (R - 18*er)*H N ≤ score N) : Pooled N (er + 1/10^107) := by
  rw [criterion]
  have ha := (abs_le.mp (accuracy hn he)).1
  rw [split_sum] at ha
  linarith only [h,ha,P13.hpos (above hn)]

theorem of_pooled (hn : threshold ≤ N) (he : Even N) {er : ℝ}
    (h : Pooled N er) :
    (R - 18*(er + 1/10^107))*H N ≤ score N := by
  have ha := (abs_le.mp (accuracy hn he)).2
  rw [split_sum] at ha
  linarith only [ha,(criterion N er).mp h,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    (score N - Five.total N)/18 -
      (OffDiagonal.count N:ℝ) - 11*H N/10^100 < (D b170 N:ℝ) := by
  have h := finite_joint hn (depth N)
  rw [depth_eq] at h
  have ha := (abs_le.mp (accuracy hn he)).1
  rw [split_sum] at ha
  linarith only [h,ha,Five.total_bound hn,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) {er ea eb : ℝ}
    (hr : (R-18*er)*H N ≤ score N)
    (ha : Five.total N ≤ (P+A+18*ea)*H N) (hb : Pricing.Upper N eb)
    (hf : er+ea+eb+2/10^99 ≤ 1/25000) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [lower hn he,hr,ha,Pricing.to_upper hn hb,
    mul_le_mul_of_nonneg_right hf hp.le,mul_lt_mul_of_pos_right margin.1 hp,hp]

end Article169.Net
