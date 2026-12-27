import Projection91
import B90N12
import B90N14

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A92N12
open Finset Real Charge55
open A86N11 (countPairs)
open A88N14 (unusedError)
open Close86 (gap)
open A90N12 (bonus room)
open A90N14 (credit prefixCredit)
open B90N04 (discount slack)
open B90N14 (directExtra)
open Ledger90 (receipts)
variable {N : ℕ}

/-- Distinct moment savings, with the actual stage count unpriced. -/
theorem savings (hn : threshold ≤ N) (he : Even N) :
    0.00002281075585056 * H N +
      0.04 * (C86N08.stagePairs N - 0.18470488 * H N) ≤ slack N := by
  unfold slack
  linarith only [B89N20.singles hn he,B90N14.cube hn he,B90N14.incidence hn he,
    B89N08.collected_lower hn he,A90N04.Ordered.triple_excess hn he,A90N04.four_excess hn he]

/-- The two lower tests use the same left account. Only the increment
over its signed payment is added to the independent zero-sector discount. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    receipts N + discount N + directExtra N +
      0.04 * (C86N08.stagePairs N - 0.18470488 * H N) <
    0.50157993528109628925 * H N + 0.178 * gap N := by
  unfold receipts Tight89.credit
  linarith only [B90N04.common hn he,B90N04.zero hn he,B90N14.strongest hn he,savings hn he]

def base (N : ℕ) := Tight89.credit N + A90N04.gain N + unusedError N + discount N

theorem joint_bonus (hn : threshold ≤ N) (he : Even N) :
    base N + bonus N + 0.178 * countPairs N +
      0.04 * (C86N08.stagePairs N - 0.18470488 * H N) <
    0.58126240152979879584 * H N + 0.178 * gap N := by
  have h := joint hn he
  unfold receipts directExtra at h
  unfold base
  linarith only [h,le_max_right (0:ℝ)
    (bonus N + 0.178 * countPairs N - credit N - 0.07968246624870250659 * H N)]

theorem saturated (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N)
    (hl : Close87.left N ≤ 0.311 * H N + unusedError N) :
    0.327613585644622305 * H N < C86N08.stagePairs N ∧
    base N + bonus N < 0.492379240459271133350 * H N ∧
    receipts N + discount N + directExtra N < 0.49586358705531139705 * H N := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  have hp := (B90N12.pressure hn he hd hl).1
  have hs := B90N14.stage hn he
  refine ⟨by linarith only [hp,hs],?_,?_⟩
  · linarith only [hp,hs,hg,joint_bonus hn he]
  · linarith only [hp,hs,hg,joint hn he]

/-- The old credit forces a minimum for the bonus on the same data. -/
theorem coupling (hn : threshold ≤ N) (he : Even N) :
    0.0796824662449705039 * H N + credit N ≤ bonus N + 0.178 * countPairs N := by
  have hb : room N + (0.077794654450961752 * H N + B89N14.balanceReturn N -
      0.178 * countPairs N) ≤ bonus N := add_le_add le_rfl (le_max_right _ _)
  unfold room B89N12.medium at hb
  unfold credit A90N14.returned B89N14.rebate
  linarith only [hb,B89N20.pads hn he,A88N14.unused_nn N,A79N13.sideErr_nonneg N]

def coherent (s : B90N20.Data) (e : Projection91.Extra) : Prop :=
  0.0796824662449705039 * s.h + s.c14 ≤ e.bonus + 0.178 * s.pairs

theorem actual (hn : threshold ≤ N) (he : Even N) :
    coherent (B90N20.actual N) (Projection91.record N) := by
  change 0.0796824662449705039 * H N + credit N ≤
    bonus N + prefixCredit N + 0.178 * countPairs N
  linarith only [coupling hn he,A90N14.prefix_nn hn]

theorem excludes_sample : ¬ coherent B90N20.witness Projection91.exampleData := by
  norm_num [coherent,B90N20.witness,Projection91.exampleData]

#print axioms savings
#print axioms joint
#print axioms joint_bonus
#print axioms saturated
#print axioms coupling
#print axioms actual
#print axioms excludes_sample

section Anchors
open Sift Anchor57
open A90N18 (Y marksAt M core wing)
open A90N08 (pairAt more pair_eq)
open BQ16 (countAt)
open Clip90 (saved)
open Tail90 (tailT)
open private Article169.Anchor90.occupancy from Anchor90
variable {p : ℕ}

/-- Twelve times the retained incidence. The coefficients at one and
two anchors are determined separately by their feasible occupancies. -/
def units (a b : ℕ) : ℕ := (if a = 1 then 6 else if a = 2 then 4 else 0) * b.choose 2
def rewardAt (N p : ℕ) : ℝ := units (start N p).card (more N p)
def reward (N : ℕ) := ∑ p ∈ V20.survivors N, rewardAt N p

private theorem table : ∀ a ∈ range 12, ∀ b ∈ range 10, 100*a+120*b ≤ 1148 →
    12*(2*a.choose 2 + a*b + (if a+b = 1 ∧ a ≠ 0 then 1 else 0)) + units a b ≤
      12*(a + 3*(a+b-2) + 8*a.choose 4) := by decide +kernel

theorem row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) + rewardAt N p / 12 ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 8 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  obtain ⟨h1,h2⟩ := Article169.Anchor90.occupancy hn hp
  have hb := B90N08.budget hp
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) hb
  have hr : 12*(2*(start N p).card.choose 2 + (start N p).card * more N p +
      (if p ∈ wing N Y then 1 else 0)) + units (start N p).card (more N p) ≤
      12*((start N p).card + 3 * Anchor90.excess N p + 8 * (start N p).card.choose 4 +
      (if p ∈ tailT N then 1 else 0)) := by
    have hi : p ∈ tailT N ↔ p ∈ wing N Y ∧ (start N p).card = 0 := mem_filter
    have hx : p ∈ wing N Y → marksAt N p Y = 1 := fun h ↦ (mem_filter.mp h).2
    unfold Anchor90.excess
    by_cases hT : p ∈ wing N Y
    · have hm := hx hT
      by_cases hz : (start N p).card = 0
      · rw [ite_eq_left hT,ite_eq_left (hi.mpr ⟨hT,hz⟩)]
        split_ifs at ht <;> omega
      · rw [ite_eq_left hT,ite_eq_right (fun h ↦ hz (hi.mp h).2)]
        split_ifs at ht <;> omega
    · rw [ite_eq_right hT,ite_eq_right (fun h ↦ hT (hi.mp h).1)]
      split_ifs at ht <;> omega
  unfold pairAt rewardAt
  have hr' := (Nat.cast_le (α:=ℝ)).mpr hr
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] at hr'
  linarith only [hr']

theorem combined (hn : threshold ≤ N) :
    A90N08.pairs N + ((wing N Y).card:ℝ) + reward N / 12 ≤ J12a.bandCount N 0 + 3 * saved N Y +
      8 * Quartic70.fourth N + ((tailT N).card:ℝ) := by
  have h := sum_le_sum fun p hp ↦ row hn hp
  unfold Anchor90.excess at h
  unfold saved reward
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',← pair_eq,BM13.count] at h
  exact h

theorem weighted (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card:ℝ) - M N Y + (A90N08.pairs N - J12a.bandCount N 0)/3 +
      reward N / 36 ≤ 2 * (D12 N:ℝ) + (2 * ((wing N Y).card:ℝ) + (tailT N).card)/3 +
      2 * ((core N Y).card:ℝ) + 8/3 * Quartic70.fourth N + 2 * H N / 10^107 := by
  linarith only [Clip90.chen_cut hn Y,Clip90.split N Y,combined hn]


open private Article169.A81N18.Reserve.narrow_lower from A81N18
open private Article169.A76N15.scale_pos Article169.A76N15.scale
  Article169.A76N15.localCount Article169.A76N15.extra_eq Article169.A76N15.local_eq
  Article169.A76N15.low_upper from A76N15
open private Article169.B76N15.low_le Article169.B76N15.side_le_one from B76N15
open private Article169.A77N16.shared_nn Article169.A77N16.loss_nn from A77N16
local notation "smallX" => Article169.A76N15.scale
local notation "lc" => Article169.A76N15.localCount

/-- Second anchors cost three units, and only a second anchor in the
narrow strip costs the fourth unit. -/
private theorem tariff {a k b m : ℕ} (hk : k ≤ a) (hm : m ≤ b) :
    (10 - 3 * (a:ℝ) - (k:ℝ)) * ((k:ℝ) * (m.choose 2:ℝ)) ≤ (units a b:ℝ) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Nat.choose_le_choose 2 hm)
  have h0 := Nat.cast_nonneg (α:=ℝ) (m.choose 2)
  by_cases ha : a ≤ 2
  · interval_cases a <;> interval_cases k <;> norm_num [units] <;> first | exact Nat.choose_le_choose 2 hm | linarith only [h,h0]
  by_cases hz : k = 0
  · subst k
    simp
  have hp : 3 ≤ (a:ℝ) := by exact_mod_cast (show 3 ≤ a by omega)
  have hq : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hp,hq])
    (mul_nonneg (Nat.cast_nonneg _) h0)).trans (Nat.cast_nonneg _)

theorem incidence (hn : threshold ≤ N) :
    6 * A76N15.raw N - 3 * A76N15.extra N (J12a.band N 0) -
      A76N15.extra N (A76N15.low N) ≤ reward N := by
  have ha : A76N15.raw N = ∑ p ∈ V20.survivors N, (lc N p:ℝ) := by
    simp only [A76N15.raw,A76N15.actual,← Prime55.count_eq,S14.count,
      Article169.A76N15.localCount,← sum_boole]
    rw [sum_comm]
  rw [ha,Article169.A76N15.extra_eq hn (A76N15.low_sub hn) (Subset.refl _),
    Article169.A76N15.extra_eq hn (Subset.refl _) (A76N15.low_sub hn),
    mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,reward]
  refine sum_le_sum fun p _ ↦ ?_
  have hm : countAt N p 1 ≤ more N p :=
    single_le_sum (f:=fun i ↦ countAt N p (i+1)) (fun _ _ ↦ Nat.zero_le _)
      (by decide : 0 ∈ range 10)
  have h := tariff (Article169.B76N15.low_le hn p)
    ((Article169.B76N15.side_le_one hn p).trans hm)
  change 6 * (lc N p:ℝ) - 3 * ((((start N p).card:ℝ) - 1) * lc N p) -
    (((A76N15.smallCount N p:ℝ) - 1) * lc N p) ≤ _
  rw [Article169.A76N15.local_eq hn,Nat.cast_mul]
  unfold rewardAt
  linarith only [h]

theorem reward_lower (hn : threshold ≤ N) (he : Even N) :
    0.000007176 * H N ≤ reward N := by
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
  have hv := A86N14.extra_upper a hn he (A76N15.low_sub hn)
  unfold A86N14.pad at hu hv
  have ht := A85N12.lower_error a hn he
  unfold A85N12.fee at ht
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [hs,Article169.A81N18.Reserve.narrow_lower hn he,hu,hv,
    mul_le_mul_of_nonneg_left (Article169.A76N15.low_upper hn) hk,
    mul_le_mul_of_nonneg_left hq hk,hp,div_nonneg hp.le (log_natCast_nonneg N),
    incidence hn,ht,Article169.A77N16.shared_nn N,
    Article169.A77N16.loss_nn N (Triple67.window N), A86N14.spare_le a,
    A85N12.split_net a,ha,hx 1,hx 2,hx 3,hx 4]


theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76429132514 * H N + 2/3 * A78N17.plus00 N < (D12 N:ℝ) := by
  linarith only [B90N06.joint_lower hn he,weighted hn,reward_lower hn he,B90N06.net hn he,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,Best91.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76429132514 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,A78N17.plus_nonneg N]

theorem log_cut :
    log ((1-0.47613415301961291655)/0.47613415301961291655) ≤ 0.095535985731564446 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.47613415301961291655) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000343928748 * H N < (D 0.90888565415 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.90888565415, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.90888565415) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',A90N09.refund_nn hn 0.47613415301961291655,P13.hpos (above hn)]

theorem one_plus_1p90888565415 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90888565415 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms weighted
#print axioms incidence
#print axioms reward_lower
#print axioms signed
#print axioms count
#print axioms one_plus_1p90888565415
end Anchors

open private Article169.Side75A17.side_explicit_local from Side75A17
open private Article169.R70A16.loss from R70A16

theorem side_upper (hn : threshold ≤ N) (he : Even N) :
    BQ14.sideTriples N ≤ 0.13961570 * H N := by
  have hl : Article169.R70A16.loss N (fun k => 4 ≤ k ∧ k ≤ 6) ≤ Next75A17.tripleErr N := by
    unfold Article169.R70A16.loss Next75A17.tripleErr
    refine sum_le_sum fun t _ => ?_
    split
    · exact le_rfl
    exact abs_nonneg _
  linarith only [hl,Article169.Side75A17.side_explicit_local hn he,
    R71A10.scale_sharp hn he,(B90N14.errors hn he).2,P13.hpos (above hn)]

#print axioms side_upper

section Distribution
open Anchor57
open A90N08 (more)
open BQ16 (countAt)
open A90N09.Coupled (pairWave)
open C86N08 (stagePairs)
open Base60 (b)
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.R70A15.budget from R70A15

private theorem anchor_price {a m k : ℕ} (hm : m ≤ k) :
    9 * (m.choose 2:ℝ) ≤ 9 * (if a = 0 then (m.choose 2:ℝ) else 0) +
      3 * ((a:ℝ) * (m.choose 2:ℝ)) + (units a k:ℝ) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Nat.choose_le_choose 2 hm)
  have h0 := Nat.cast_nonneg (α:=ℝ) (m.choose 2)
  by_cases ha : a ≤ 2
  · interval_cases a <;> norm_num [units] <;> linarith only [h,h0]
  have hp : 3 ≤ (a:ℝ) := by exact_mod_cast (show 3 ≤ a by omega)
  rw [ite_eq_right (show a ≠ 0 by omega)]
  linarith only [mul_le_mul_of_nonneg_right hp h0,Nat.cast_nonneg (α:=ℝ) (units a k)]

/-- The pairs missing from the stage carry either an extra anchor or a
positive one- or two-anchor return in the Chen count. -/
theorem transport (N : ℕ) :
    9 * countPairs N ≤ 9 * stagePairs N + 3 * BQ14.sideTriples N + reward N := by
  rw [A86N11.pair_count,stagePairs,A81N07.stage,sum_filter]
  simp only [BQ14.sideTriples,Base60.a,reward,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h : b N p ≤ more N p := by
    rw [Article169.BQ16.side_eq hp]
    have hs : range 2 ⊆ range 10 := range_mono (by decide)
    have hu := sum_le_sum_of_subset_of_nonneg (f:=fun i => countAt N p (i+1))
      hs (fun _ _ _ => Nat.zero_le _)
    simpa only [more,sum_range_succ,sum_range_zero,zero_add,show 0+1=1 by rfl,
      show 1+1=2 by rfl] using hu
  exact anchor_price (a:=(start N p).card) h

theorem signed_pairs (hn : threshold ≤ N) (he : Even N) :
    0.758473904647559225 * H N + 2/3 * A78N17.plus00 N +
      (countPairs N - stagePairs N)/8 < (D12 N:ℝ) := by
  linarith only [B90N06.joint_lower hn he,weighted hn,transport N,side_upper hn he,
    B90N06.net hn he,Fine91.wing_cap hn he,Fine91.core_cap hn he,Best91.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem failed (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.360918905745735192 * H N + 16/3 * A78N17.plus00 N +
      countPairs N < pairWave N 4 + stagePairs N := by
  have h := signed_pairs hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,hd,Ledger90.wave hn he,P13.hpos (above hn)]

def two (N : ℕ) := (A81N07.stage N).filter fun p => b N p = 2

private theorem two_table : ∀ k ∈ range 10,
    k.choose 2 ≤ (if k = 2 then 1 else 0) + 3 * k.choose 3 := by decide +kernel

theorem two_bound (hn : threshold ≤ N) (he : Even N) :
    stagePairs N ≤ ((two N).card:ℝ) + 0.2154573 * H N := by
  have hc : (∑ p ∈ A81N07.stage N, ((b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have h : stagePairs N ≤ ((two N).card:ℝ) +
      3 * ∑ p ∈ A81N07.stage N, ((b N p).choose 3:ℝ) := by
    rw [show ((two N).card:ℝ) = ∑ _p ∈ two N, (1:ℝ) by simp,two,sum_filter,mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hb := Article169.R70A15.budget (mem_filter.mp hp).1
    have ht := Nat.cast_le (α:=ℝ) |>.mpr (two_table (b N p) (mem_range.mpr (by omega)))
    simpa only [Nat.cast_add,Nat.cast_mul,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,
      Nat.cast_ofNat] using ht
  linarith only [hc,h,B90N14.cube hn he]

/-- A small wave and a saturated left account force many distinct
stage rows with exactly two side factors, even after all cubes are spent. -/
theorem distribution (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N)
    (hl : Close87.left N ≤ 0.311 * H N + unusedError N) :
    0.41 * H N + 16/3 * A78N17.plus00 N < pairWave N 4 ∨
      (0.418148191390357497 * H N < stagePairs N ∧
       0.202690891390357497 * H N < ((two N).card:ℝ) ∧
       receipts N + discount N + directExtra N < 0.492242202825481990 * H N) := by
  rcases lt_or_ge (0.41 * H N + 16/3 * A78N17.plus00 N) (pairWave N 4) with h|h
  · exact .inl h
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  have hp : 0.418148191390357497 * H N < stagePairs N := by
    linarith only [failed hn he hd,h,(B90N12.pressure hn he hd hl).1]
  exact .inr ⟨hp,by linarith only [hp,two_bound hn he],
    by linarith only [hp,hg,joint hn he,P13.hpos (above hn)]⟩

#print axioms transport
#print axioms signed_pairs
#print axioms failed
#print axioms two_bound
#print axioms distribution
end Distribution

open private Article169.A78N13.debit Article169.A78N13.same Article169.A78N13.mixed
  Article169.A78N13.nn Article169.A78N13.sieve from A78N13
open private Article169.A79N13.local_debits Article169.A79N13.side_le from A79N13
open private Article169.BQ16.diag_eq Article169.BQ16.cross_eq from Route60.Q16
open private Article169.A88N12.layer_two from A88N12

def distance (N : ℕ) :=
  |BQ16.diag N 1 - 0.12229558493764149 * H N| +
  |BQ16.cross N 1 2 - 0.234711285534009131 * H N| +
  |BQ16.diag N 2 - 0.113659859950814815 * H N|

private theorem deviation {x y z d : ℝ} (h : x ≤ y + d) (hy : y ≤ z) (hd : 0 ≤ d) :
    |x - z| ≤ z - x + 2*d := abs_le.mpr ⟨by linarith,by linarith⟩

theorem stability (hn : threshold ≤ N) (he : Even N) :
    distance N + countPairs N ≤ 0.47066673043453 * H N ∧
    countPairs N ≤ 0.470666730428498 * H N := by
  have hd (i : ℕ) (hi : i < 3) : BQ16.diag N i ≤
      (∑ t ∈ Article169.A78N13.same N i, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.same N i) := by
    rw [Article169.BQ16.diag_eq N hi]
    exact Article169.A78N13.sieve hn he _
  have h2 : BQ16.cross N 1 2 ≤ (∑ t ∈ Article169.A78N13.mixed N, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.mixed N) := by
    rw [Article169.BQ16.cross_eq (by decide : 1 < 3) (by decide : 2 < 3) (by decide)]
    exact Article169.A78N13.sieve hn he _
  have h1 := hd 1 (by decide)
  have h3 := hd 2 (by decide)
  obtain ⟨u,v,w⟩ := A81N13.values hn he

  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hb := (Article169.A79N13.side_le N).trans (A86N14.debit_upper a hn he)
  unfold A86N14.pad at hb
  have hc : A79N13.sideErr N ≤ 0.0000000000060321 * H N := by
    linarith only [hb,Article169.A88N12.layer_two a ha,P13.hpos (above hn)]
  unfold distance countPairs
  constructor
  · linarith only [deviation h1 u (Article169.A78N13.nn N _),
      deviation h2 v (Article169.A78N13.nn N _),deviation h3 w (Article169.A78N13.nn N _),
      Article169.A79N13.local_debits N,hc,P13.hpos (above hn)]
  · linarith only [h1,h2,h3,u,v,w,Article169.A79N13.local_debits N,hc,P13.hpos (above hn)]

theorem rigidity (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N)
    (hl : Close87.left N ≤ 0.31054 * H N + unusedError N) :
    0.470662121465517828 * H N < countPairs N ∧ distance N < 0.000004608969013 * H N := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  have hp : 0.470662121465517828 * H N < countPairs N := by
    linarith only [hg,hl,A90N12.sharp hn he,(B90N12.cross hn he).2,P13.hpos (above hn)]
  exact ⟨hp,by linarith only [hp,(stability hn he).1,P13.hpos (above hn)]⟩

#print axioms stability
#print axioms rigidity
end Article169.A92N12
