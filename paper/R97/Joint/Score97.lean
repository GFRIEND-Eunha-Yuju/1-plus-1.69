import Mix97
import A97N06
import A97N09
import A97N15
import A97N16
import A97N20

/-! Integrate an exclusive two-anchor payment, substituting it for the old
cross credit before combining the sharpened bounds for columns 11 and 12. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Score97
open Finset Real Sift Charge55 Anchor57 GoldbachBelowTwo.Sieve
open A90N18 (Y marksAt wing)
open A92N06.Extra (more pairAt)
open A92N08 (liftUnits)
open Clip90 (saved)
open Tail90 (tailT)
open B90N08 (cross crossAt units)
open Union92 (extraAt liftAt liftSum crowded hit)
open BQ16 (countAt)
open private Article169.BQ04.low_floor from Route60.Q04
variable {N p : ℕ}

open private Article169.A96N06.broad Article169.A96N06.occupancy
  Article169.A96N06.split_band Article169.A96N06.counts from A96N06
local notation "broad" => Article169.A96N06.broad


open Full96 (enlarged)
open Mix97 (pay paid)
open A97N20 (refund11)
theorem multi_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    enlarged N p + (if p ∈ wing N Y then (1:ℝ) else 0) + pay N p ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) + hit N p := by
  by_cases ha : (start N p).card = 2
  · have ho := Article169.A96N06.occupancy hn hp
    rw [Article169.A96N06.split_band] at ho
    have hw : p ∉ wing N Y := by
      intro hw
      have hh : marksAt N p Y = 1 := (mem_filter.mp hw).2
      omega
    have hx : more N p + countAt N p 12 ≤ Anchor90.excess N p := by
      unfold Anchor90.excess
      omega
    have hr := (Nat.cast_le (α:=ℝ)).mpr hx
    rw [Nat.cast_add] at hr
    simp [enlarged,pairAt,hit,pay,ha,hw,show p ∉ tailT N from fun h ↦ hw (mem_filter.mp h).1]
    linarith only [hr,Nat.cast_nonneg (α:=ℝ) (countAt N p 12)]
  · rw [pay,ite_eq_right ha]
    exact (add_le_add le_rfl (show (0:ℝ) ≤ extraAt N p / 6 from
      div_nonneg (Nat.cast_nonneg _) (by norm_num))).trans (Full96.multi_row hn hp)

theorem combined (hn : threshold ≤ N) :
    (A90N08.pairs N + BQ16.cross N 0 11 + 1 * BQ16.cross N 0 12) +
      ((wing N Y).card:ℝ) + Mix97.paid N ≤ J12a.bandCount N 0 + 3 * saved N Y +
      7 * Quartic70.fourth N + ((tailT N).card:ℝ) + crowded N := by
  have h := sum_le_sum fun p hp ↦ multi_row hn hp
  unfold Anchor90.excess at h
  unfold saved Mix97.paid crowded
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',BM13.count] at h
  have heq : ∑ p ∈ V20.survivors N, pairAt N p = A90N08.pairs N + BQ16.cross N 0 11 := by
    rw [A90N08.pair_eq,BQ16.cross,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold pairAt more
    rw [sum_range_succ,Nat.cast_add,mul_add,← add_assoc]
    rfl
  have heq' : ∑ p ∈ V20.survivors N, enlarged N p =
      A90N08.pairs N + BQ16.cross N 0 11 + 1 * BQ16.cross N 0 12 := by
    rw [← heq]
    unfold enlarged
    simp only [sum_add_distrib,← mul_sum]
    rfl
  rw [heq'] at h
  exact h
#print axioms combined

open A92N18 (scored)
open Reverse92 (score)
open Best93 (anchorCredit reserve credit)
open B90N16 (spare)
open B90N07 (cleanTwo)
open A95N16 (earned)
open A95N17 (higher unusedPrice)
open A94N09 (scale scale_ge)

open B95N09 (extra recovered)


def raised (N : ℕ) := (Mix97.paid N - cross N / 6) / 6
def increment (N : ℕ) := BQ16.cross N 0 12 / 6 + raised N +
  (0.000001419254165516881536 * scale N + refund11 N) / 6

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76657999646470980 * H N + reserve N - liftSum N / 36 + earned N + extra N + increment N) +
      2 * H N / 10^107 < score N := by
  unfold increment raised score Best93.reserve Best92.reserve extra recovered A95N17.extra A95N20.gain
  have h := A97N20.anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hh : 0 ≤ higher N := by unfold higher; positivity
  linarith only [h,combined hn,A96N20.switch_total hn he,
    hp,div_nonneg hp.le hl,hh]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76657999646470980 * H N + credit N - liftSum N / 36 + earned N + extra N + increment N < (D12 N:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,hs,A92N11.chen_cut hn Y,Clip90.split N Y]

open A93N20 (wingGain tailGain)
open B90N16 (tailS)
open A92N08 (bill)
theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    3.4317376904e-7 * scale N / 3 + A78N17.plus00 N / 3 + (bill N - crowded N) / 6 < credit N - liftSum N / 36 := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ wingGain N := add_nonneg (A92N16.recovery_nn hn _ _) (A93N20.gain_nn _ _)
  have hx : 0 ≤ tailGain N := A93N20.gain_nn _ _
  unfold credit reserve Best93.anchorCredit Best92.reserve
  linarith only [hs,ht,hw,hx,Union92.lift_nn N,A92N16.recovery_nn hn (tailS N) (tailT N),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    A92N05.credit_nn hn (E90N02.S N),B90N05.paid_nn N Y,Nat.cast_nonneg (α:=ℝ) (spare N).card,
    (A93N09.sandwich hn he).1,A97N09.positive_variation hn he]


def savedCredit (N : ℕ) := Full96.savedCredit N + (bill N - crowded N) / 6 +
  raised N + refund11 N / 6 - 0.0000260477780373652722222 * H N

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ savedCredit N := by
  rw [savedCredit,raised,Full96.savedCredit,A96N15.remainder_eq]
  have hp := P13.hpos (above hn)
  have h11 : 0 ≤ refund11 N := A97N20.outside_nn _ _ _
  linarith only [A97N15.loss hn he,Mix97.lower_paid hn he,A95N17.extra_nn hn he,
    A95N20.gain_nn hn he,div_nonneg hp.le (log_natCast_nonneg N),A78N17.plus_nonneg N,hp,h11]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76685808835413648126939 * H N + savedCredit N < (D12 N:ℝ) := by
  have h := signed hn he
  unfold increment at h
  unfold savedCredit Full96.savedCredit A96N15.remainder
  linarith only [h,credit_floor hn he,A97N16.earned_floor hn he,
    A97N06.cross_lower hn he,scale_ge hn,P13.hpos (above hn)]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76685808835413648126939 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (saved_nn hn he)) (chen hn he)

#print axioms saved_nn
#print axioms chen
#print axioms d12
end Article169.Score97
