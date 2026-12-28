import A96N06
import A96N15
import A96N16
import A96N09
import Pair95

/-! Charge the full twelfth cross band by using its higher minimum cost.
The old lift is spent here and is subtracted from the lower-bound credit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Full96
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

private theorem weighted (s : List ℕ) (hi : ∀ i ∈ s, i < 16) :
    120 * s.length + 100 * s.count 12 ≤ (s.map X08.pr).sum + 20 * s.count 0 := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨hl,ht⟩ := List.forall_mem_cons.mp hi
    have h := ih ht
    have c : ∀ i ∈ range 16, 120 + (if i = 12 then 100 else 0) ≤
        X08.pr i + (if i = 0 then 20 else 0) := by decide +kernel
    have e := c i (mem_range.mpr hl)
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq]
    split_ifs at e ⊢ <;> omega

theorem budget (hp : p ∈ V20.survivors N) :
    100 * (start N p).card + 120 * broad N p + 100 * countAt N p 12 ≤ 1148 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨hm,pp⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hc := BD16.low_cost (Nat.sub_lt (pp.pos.trans (mem_range.mp hm)) pp.pos) hr
  have hf := weighted (V20.low N (N-p))
    (fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2)
  have hz : (V20.low N (N-p)).count 0 = (start N p).card :=
    (BN01.band_card hp (by decide : 0 < 16)).symm
  have he : broad N p = ∑ i ∈ range 12, (V20.low N (N-p)).count (i+1) := by
    refine sum_congr rfl fun i hi ↦ BN01.band_card hp ?_
    have := mem_range.mp hi
    omega
  have hl := Article169.A96N06.counts (V20.low N (N-p))
  have hh : (V20.low N (N-p)).count 12 = countAt N p 12 :=
    (BN01.band_card hp (by decide : 12 < 16)).symm
  omega

private theorem table :
    ∀ a ∈ range 12, ∀ b ∈ range 10, ∀ c ∈ range 10, 0 < a → 0 < c →
      100*a+120*(b+c)+100*c ≤ 1148 →
      12*(2*a.choose 2 + a*b) + 12*(a*c) + 2*units a b ≤
        12*(a + 3*(a+(b+c)-2) + 7*a.choose 4 + (if a = 4 ∧ 6 ≤ b then 1 else 0)) := by
  decide +kernel

def enlarged (N p : ℕ) : ℝ :=
  pairAt N p + 1 * (((start N p).card:ℝ) * (countAt N p 12:ℝ))

theorem multi_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    enlarged N p + (if p ∈ wing N Y then (1:ℝ) else 0) + extraAt N p / 6 ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) + hit N p := by

  have old := Union92.multi_row hn hp
  have hn0 : 0 ≤ liftAt N p := Nat.cast_nonneg _
  have weaker := (le_add_of_nonneg_right (div_nonneg hn0 (by norm_num : (0:ℝ) ≤ 6))).trans old
  by_cases ha : (start N p).card = 0
  · simpa only [enlarged,ha,Nat.cast_zero,zero_mul,mul_zero,add_zero] using weaker
  by_cases hc : countAt N p 12 = 0
  · simpa only [enlarged,hc,Nat.cast_zero,mul_zero,add_zero] using weaker
  have hb := budget hp
  have ho := Article169.A96N06.occupancy hn hp
  rw [Article169.A96N06.split_band] at hb ho
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) (countAt N p 12) (mem_range.mpr (by omega))
    (by omega) (by omega) hb
  have hw : p ∉ wing N Y := by
    intro hw
    have hh : marksAt N p Y = 1 := (mem_filter.mp hw).2
    omega
  have hx : (start N p).card + (more N p + countAt N p 12) - 2 ≤ Anchor90.excess N p :=
    Nat.sub_le_sub_right ho _
  have hr := (Nat.cast_le (α:=ℝ)).mpr ht
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] at hr
  unfold enlarged pairAt extraAt hit
  rw [ite_eq_right hw,ite_eq_right (show p ∉ tailT N from fun h ↦ hw (mem_filter.mp h).1)]
  linarith only [hr,Nat.cast_le (α:=ℝ) |>.mpr hx]

theorem combined (hn : threshold ≤ N) :
    (A90N08.pairs N + BQ16.cross N 0 11 + 1 * BQ16.cross N 0 12) +
      ((wing N Y).card:ℝ) + cross N / 6 ≤ J12a.bandCount N 0 + 3 * saved N Y +
      7 * Quartic70.fourth N + ((tailT N).card:ℝ) + crowded N := by
  have h := sum_le_sum fun p hp ↦ multi_row hn hp
  unfold Anchor90.excess at h
  unfold saved cross crowded
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',BM13.count] at h
  have hm : ∑ p ∈ V20.survivors N, B90N08.crossAt N p ≤
      ∑ p ∈ V20.survivors N, (units (start N p).card (more N p):ℝ) := by
    refine sum_le_sum fun p _ => Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 ?_))
    rw [more,sum_range_succ]
    exact Nat.le_add_right _ _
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
  unfold extraAt at h
  exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right hm (by norm_num))) h

#print axioms combined
open A92N18 (scored)
open Reverse92 (score)
open Best93 (anchorCredit reserve credit)
open B90N16 (spare)
open B90N07 (cleanTwo)
open A95N16 (earned)
open A95N17 (higher unusedPrice)
open A94N09 (scale scale_ge)

open B95N09 (extra recovered anchor)

def increment (N : ℕ) := BQ16.cross N 0 12 / 6

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76657999646470980 * H N + reserve N - liftSum N / 36 + earned N + extra N + increment N) +
      2 * H N / 10^107 < score N := by
  unfold increment score Best93.reserve Best92.reserve extra recovered A95N17.extra A95N20.gain
  have h := anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hh : 0 ≤ higher N := by unfold higher; positivity
  linarith only [h,combined hn,A95N20.switch_total hn he,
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
theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    3.308999e-7 * scale N / 3 + A78N17.plus00 N / 3 < credit N - liftSum N / 36 := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ wingGain N := add_nonneg (A92N16.recovery_nn hn _ _) (A93N20.gain_nn _ _)
  have hx : 0 ≤ tailGain N := A93N20.gain_nn _ _
  unfold credit reserve Best93.anchorCredit Best92.reserve
  linarith only [hs,ht,hw,hx,Union92.lift_nn N,A92N16.recovery_nn hn (tailS N) (tailT N),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),Union92.crowded_le hn,
    A92N05.credit_nn hn (E90N02.S N),B90N05.paid_nn N Y,Nat.cast_nonneg (α:=ℝ) (spare N).card,
    (A93N09.sandwich hn he).1,A96N09.positive_variation hn he]


def savedCredit (N : ℕ) := A96N15.remainder N + A78N17.plus00 N / 3

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ savedCredit N :=
  add_nonneg (A96N15.remainder_nn hn he) (div_nonneg (A78N17.plus_nonneg N) (by norm_num))

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76683163949538888086740 * H N + savedCredit N < (D12 N:ℝ) := by
  have h := signed hn he
  unfold increment at h
  unfold savedCredit A96N15.remainder
  linarith only [h,credit_floor hn he,A96N16.earned_floor hn he,
    A96N06.cross_lower hn he,scale_ge hn,P13.hpos (above hn)]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76683163949538888086740 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (saved_nn hn he)) (chen hn he)

theorem far_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      ((A95N02.far N).card + B95N09.refund N + savedCredit N -
        2.086594208447980416829120357660792 * H N) < (D b170 N:ℝ) := by
  have h := chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,B95N09.two_price hn he,P13.hpos (above hn)]

#print axioms chen
#print axioms d12
#print axioms far_margin
end Article169.Full96
