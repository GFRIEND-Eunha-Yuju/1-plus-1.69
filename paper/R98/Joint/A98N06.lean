import Score97

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.A98N06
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

open A76N15 (sideCount smallCount low_sub side_sub)
open A97N20 (refund11)
open private Article169.Mix97.localCount Article169.Mix97.local_eq Article169.Mix97.extra_ge from Mix97
open private Article169.A76N15.value Article169.A76N15.value_pos Article169.A76N15.local_eq
  Article169.A76N15.low_upper Article169.A76N15.scale_pos Article169.A76N15.scale from A76N15
open private Article169.A81N18.Reserve.narrow_lower from A81N18
open private Article169.A77N16.shared_nn Article169.A77N16.loss_nn from A77N16
local notation "smallX" => Article169.A76N15.scale
local notation "v011" => Article169.A76N15.value
def keep (N p : ℕ) := if smallCount N p = 2 then Mix97.pay N p else 0
def kept (N : ℕ) := ∑ p ∈ V20.survivors N, keep N p

open Mix97 (raw lower pay)
theorem kept_lower (hn : threshold ≤ N) (he : Even N) :
    0.00000113827 * H N < kept N := by
  have h : raw N = ∑ p ∈ V20.survivors N, (Article169.Mix97.localCount N p:ℝ) := by
    simp only [raw,Mix97.actual,← Prime55.count_eq,S14.count,Article169.Mix97.localCount,← sum_boole]
    rw [sum_comm]
  refine (lower hn he).trans_le ((sub_le_sub h.le (Article169.Mix97.extra_ge hn)).trans ?_)
  rw [← sum_sub_distrib,kept]
  refine sum_le_sum fun p _ ↦ ?_
  have sub : smallCount N p ≤ (start N p).card :=
    card_le_card (filter_subset_filter _ (low_sub hn))
  unfold keep
  by_cases ha : (start N p).card = 2
  · have hs : sideCount N p ≤ countAt N p 1 :=
      card_le_card (filter_subset_filter _ (side_sub hn))
    have hb : sideCount N p ≤ more N p :=
      hs.trans (single_le_sum (f:=fun i ↦ countAt N p (i+1)) (fun _ _ ↦ Nat.zero_le _)
        (show 0 ∈ range 11 by decide))
    have ht : Article169.Mix97.localCount N p ≤ more N p := by
      rw [Article169.Mix97.local_eq hn]
      apply le_trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (sub.trans_eq ha)))
      simpa using hb
    by_cases hw : smallCount N p = 2
    · simp [pay,ha,hw]
      exact ht
    have hs0 : smallCount N p < 2 := by omega
    simp [hw,Article169.Mix97.local_eq hn,Nat.choose_eq_zero_of_lt hs0]
  · simp only [pay,ite_eq_right ha,ite_self]
    by_cases hx : (start N p).card < 2
    · simp [Article169.Mix97.local_eq hn,Nat.choose_eq_zero_of_lt (sub.trans_lt hx)]
    have hh : (3:ℝ) ≤ (start N p).card := by exact_mod_cast (by omega : 3 ≤ (start N p).card)
    nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (Article169.Mix97.localCount N p))]

theorem balance_lower (hn : threshold ≤ N) (he : Even N) :
    0.00000078 * H N ≤ A76N15.balance N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hm := A76N15.mass_lower hn
  have hs := mul_le_mul (R71A08.base_tight hn he) hm (by norm_num)
    (Article169.A76N15.scale_pos hn he)
  change 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) * 0.0000016823 ≤
    smallX N * A76N15.mass3 N at hs
  have hq : Z10.mass (J12a.band N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hp := P13.hpos (above hn)
  have hk : 0 ≤ 3.32 * smallX N * A76N15.mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (Article169.A76N15.scale_pos hn he))
      (by linarith only [hm])
  have hu := A86N14.extra_upper a hn he (Subset.refl (J12a.band N 0))
  have hv := A86N14.extra_upper a hn he (low_sub hn)
  unfold A76N15.balance
  unfold A86N14.pad at hu hv
  have ht := A85N12.lower_error a hn he
  unfold A85N12.fee at ht
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [hs,Article169.A81N18.Reserve.narrow_lower hn he,hu,
    mul_le_mul_of_nonneg_left hq hk,hp,div_nonneg hp.le (log_natCast_nonneg N),
    hv,mul_le_mul_of_nonneg_left (Article169.A76N15.low_upper hn) hk,ht,Article169.A77N16.shared_nn N,
    Article169.A77N16.loss_nn N (Triple67.window N), A86N14.spare_le a,
    A85N12.split_net a,ha,hx 1,hx 2,hx 3,hx 4]


def bonus (N p : ℕ) := keep N p + v011 N p / 2
def total (N : ℕ) := ∑ p ∈ V20.survivors N, bonus N p

theorem total_lower (hn : threshold ≤ N) (he : Even N) :
    0.00000152827 * H N < total N := by
  unfold total bonus
  rw [sum_add_distrib,← sum_div,← A76N15.balance_eq hn]
  change _ < kept N + _
  linarith only [kept_lower hn he,balance_lower hn he]

theorem multi_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    enlarged N p + (if p ∈ wing N Y then (1:ℝ) else 0) + bonus N p ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) + hit N p := by

  by_cases hv : 0 < v011 N p
  · obtain ⟨⟨hs,ha,ht⟩,_⟩ := Article169.A76N15.value_pos hn hp hv
    have h1 : 1 ≤ (start N p).card := hs.ge.trans
      (card_le_card (filter_subset_filter _ (low_sub hn)))
    have hb : sideCount N p ≤ more N p := by
      have h : sideCount N p ≤ countAt N p 1 := card_le_card (filter_subset_filter _ (side_sub hn))
      exact h.trans (single_le_sum (f:=fun i ↦ countAt N p (i+1)) (fun _ _ ↦ Nat.zero_le _)
        (show 0 ∈ range 11 by decide))
    have h8 := A92N06.Extra.budget hp
    have hc : (sideCount N p).choose 2 + 4 ≤ 4 * more N p := by
      have htab : ∀ n ∈ Icc 2 8, n.choose 2 + 4 ≤ 4*n := by decide +kernel
      exact (htab _ (mem_Icc.mpr ⟨ht,by omega⟩)).trans (Nat.mul_le_mul_left _ hb)
    have hr := Nat.cast_le (α:=ℝ) |>.mpr hc
    push_cast at hr
    have ho := Article169.A96N06.occupancy hn hp
    rw [Article169.A96N06.split_band] at ho
    have hw : p ∉ wing N Y := by
      intro hh
      have : marksAt N p Y = 1 := (mem_filter.mp hh).2
      omega
    have hx : (start N p).card + more N p + countAt N p 12 ≤ Anchor90.excess N p + 2 := by
      unfold Anchor90.excess
      omega
    have he := Nat.cast_le (α:=ℝ) |>.mpr hx
    push_cast at he
    unfold bonus keep Article169.A76N15.value
    rw [Article169.A76N15.local_eq hn,hs]
    have ht0 : (start N p).card = 1 ∨ (start N p).card = 2 := by omega
    rcases ht0 with h|h <;>
      simp [enlarged,pairAt,hit,h,hw,show p ∉ tailT N from fun h ↦ hw (mem_filter.mp h).1,
        Nat.choose] at he ⊢ <;>
      linarith only [hr,he,Nat.cast_nonneg (α:=ℝ) (countAt N p 12)]
  have hk : keep N p ≤ Mix97.pay N p := by
    unfold keep Mix97.pay
    split_ifs <;> simp
  have hl : bonus N p ≤ Mix97.pay N p := by unfold bonus; linarith
  exact (add_le_add le_rfl hl).trans (Score97.multi_row hn hp)

theorem combined (hn : threshold ≤ N) :
    (A90N08.pairs N + BQ16.cross N 0 11 + 1 * BQ16.cross N 0 12) +
      ((wing N Y).card:ℝ) + total N ≤ J12a.bandCount N 0 + 3 * saved N Y +
      7 * Quartic70.fourth N + ((tailT N).card:ℝ) + crowded N := by
  have h := sum_le_sum fun p hp ↦ multi_row hn hp
  unfold Anchor90.excess at h
  unfold saved total crowded
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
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


def raised (N : ℕ) := (total N - cross N / 6) / 6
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

open Score97 (credit_floor)
open A92N08 (bill)
def savedCredit (N : ℕ) := Full96.savedCredit N + (bill N - crowded N) / 6 +
  raised N + refund11 N / 6 - 0.0000261127780373652722222 * H N

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ savedCredit N := by
  rw [savedCredit,raised,Full96.savedCredit,A96N15.remainder_eq]
  have hp := P13.hpos (above hn)
  have h11 : 0 ≤ refund11 N := A97N20.outside_nn _ _ _
  linarith only [A97N15.loss hn he,total_lower hn he,A95N17.extra_nn hn he,
    A95N20.gain_nn hn he,div_nonneg hp.le (log_natCast_nonneg N),A78N17.plus_nonneg N,hp,h11]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76685815335413648126939 * H N + savedCredit N < (D12 N:ℝ) := by
  have h := signed hn he
  unfold increment at h
  unfold savedCredit Full96.savedCredit A96N15.remainder
  linarith only [h,credit_floor hn he,A97N16.earned_floor hn he,
    A97N06.cross_lower hn he,scale_ge hn,P13.hpos (above hn)]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76685815335413648126939 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (saved_nn hn he)) (chen hn he)

#print axioms saved_nn

#print axioms total_lower
#print axioms d12
end Article169.A98N06
