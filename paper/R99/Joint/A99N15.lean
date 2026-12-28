import Score98
import A98N15
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A99N15
open Finset Real Sift Charge55 Anchor57
open A90N18 (Y wing core marksAt M)
open A98N15 (lone exceptions)
open A92N06.Extra (more)
open A98N20 (gain)
open BQ16 (countAt)
open Tail90 (tailT)
open private Article169.A96N06.occupancy Article169.A96N06.split_band from A96N06
variable {N p : ℕ}

/-- Wing outside the zero-anchor tail and the exceptional rows compete
for one singleton. Count both, excluding multi-anchor rows by Bonferroni. -/
theorem singleton (hn : threshold ≤ N) :
    exceptions N + ((wing N Y).card:ℝ) + 2 * BQ16.diag N 0 ≤
      J12a.bandCount N 0 + 3 * Base58.triples N + ((tailT N).card:ℝ) := by
  have point (p : ℕ) (hp : p ∈ V20.survivors N) :
      lone N p + (if p ∈ wing N Y then (1:ℝ) else 0) + 2*((start N p).card.choose 2:ℝ) ≤
        ((start N p).card:ℝ) + 3*((start N p).card.choose 3:ℝ) +
        (if p ∈ tailT N then (1:ℝ) else 0) := by
    have ht : ∀ a ∈ range 12, (if a = 1 then 1 else 0) + 2*a.choose 2 ≤
        a + 3*a.choose 3 := by decide +kernel
    have hb := Full96.budget hp
    have ha := Nat.cast_le (α:=ℝ) |>.mpr (ht (start N p).card (mem_range.mpr (by omega)))
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
      Nat.cast_one,Nat.cast_zero] at ha
    have h : lone N p + (if p ∈ wing N Y then (1:ℝ) else 0) ≤
        (if (start N p).card = 1 then (1:ℝ) else 0) + (if p ∈ tailT N then (1:ℝ) else 0) := by
      unfold lone
      by_cases hw : p ∈ wing N Y
      · have hm := (mem_filter.mp hw).2
        have ho := Article169.A96N06.occupancy hn hp
        rw [ite_eq_right (by omega : ¬ ((start N p).card = 1 ∧ marksAt N p Y = 2 ∧
          more N p + countAt N p 12 = 1)),ite_eq_left hw]
        by_cases h0 : (start N p).card = 0
        · rw [ite_eq_left (show p ∈ tailT N from mem_filter.mpr ⟨hw,h0⟩)]
          split <;> norm_num
        rw [ite_eq_left (by omega : (start N p).card = 1)]
        split <;> norm_num
      · rw [ite_eq_right hw,ite_eq_right (show p ∉ tailT N from
          fun h ↦ hw (mem_filter.mp h).1)]
        split_ifs <;> norm_num
        omega
    linarith only [ha,h]
  have h := sum_le_sum point
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',BM13.count] at h
  exact h

theorem upper (hn : threshold ≤ N) (he : Even N) :
    exceptions N + ((wing N Y).card:ℝ) - (tailT N).card ≤ 2.06861946829691 * H N := by
  have ht := (le_max_right _ _).trans ((Next75A17.pure_bounds hn he).1.trans
    (Next75A17.pure_bounds hn he).2)
  have h1 := A95N17.first hn he
  have h2 := (A93N09.sandwich hn he).1
  have h3 := A97N09.positive_variation hn he
  have h4 := A94N09.scale_ge hn
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold BE11.base at h1
  unfold Next75A17.cap at ht
  unfold A93N09.excess A93N09.benchmark at h2
  linarith only [singleton hn,ht,h1,h2,h3,h4,hs,hw,A93N09.fee_le N,A78N17.plus_nonneg N,
    B90N06.corrected hn he,Triples74.scale hn he,P13.hpos (above hn)]

theorem plain (hn : threshold ≤ N) (he : Even N) :
    exceptions N ≤ 2.06861946829691 * H N := by
  have h : tailT N ⊆ wing N Y := filter_subset _ _
  linarith only [upper hn he,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h)]

#print axioms upper
#print axioms plain

def exactThree (N p : ℕ) : ℝ := if (start N p).card = 3 then 1 else 0
def triples (N : ℕ) := ∑ p ∈ V20.survivors N, exactThree N p

theorem effective (hn : threshold ≤ N) (he : Even N) :
    exceptions N + ((wing N Y).card:ℝ) - (tailT N).card - 3 * triples N ≤
      2.027731392468487 * H N := by
  have ht : 3 * Base58.triples N ≤ 3 * triples N + 12 * Quartic70.fourth N := by
    unfold Base58.triples triples Quartic70.fourth
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    have hb := Full96.budget hp
    have hi : (start N p).card ≤ 11 := by omega
    unfold exactThree
    generalize (start N p).card = a at hi ⊢
    interval_cases a <;> norm_num [Nat.choose]
  have h1 := A95N17.first hn he
  have h2 := (A93N09.sandwich hn he).1
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hw : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold BE11.base at h1
  unfold A93N09.excess A93N09.benchmark at h2
  linarith only [singleton hn,ht,h1,h2,A97N09.positive_variation hn he,A94N09.scale_ge hn,
    hs,hw,A93N09.fee_le N,A78N17.plus_nonneg N,B90N06.corrected hn he,Triples74.scale hn he,
    A97N15.fourth hn he,P13.hpos (above hn)]

#print axioms effective

theorem row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    ((start N p).card:ℝ) * ((more N p:ℝ) + countAt N p 12) + Mix97.pay N p + A98N20.residual N p / 2 +
      3 * exactThree N p ≤
      3 * Anchor90.excess N p + ((start N p).card.choose 4:ℝ)/5 + lone N p := by
  have h := A98N15.free_row hn hp
  by_cases ht : (start N p).card = 3
  · have ho := Article169.A96N06.occupancy hn hp
    rw [Article169.A96N06.split_band] at ho
    have hx : more N p + countAt N p 12 + 1 ≤ Anchor90.excess N p := by
      unfold Anchor90.excess
      omega
    have h1 := Nat.cast_le (α:=ℝ) |>.mpr hx
    push_cast at h1
    have h2 : 0 ≤ lone N p := by unfold lone; split <;> norm_num
    norm_num [Mix97.pay,A98N20.residual,exactThree,ht,Nat.choose]
    linarith only [h1,h2]
  rw [exactThree,ite_eq_right ht,mul_zero,add_zero]
  by_cases ha : (start N p).card = 1
  · by_cases hb : 2 ≤ more N p + countAt N p 12
    · have ho := Article169.A96N06.occupancy hn hp
      rw [Article169.A96N06.split_band] at ho
      have hx : more N p + countAt N p 12 ≤ Anchor90.excess N p + 1 := by
        unfold Anchor90.excess
        omega
      have h1 := Nat.cast_le (α:=ℝ) |>.mpr hx
      have h2 := Nat.cast_le (α:=ℝ) |>.mpr hb
      push_cast at h1 h2
      have h3 : 0 ≤ lone N p := by unfold lone; split <;> norm_num
      norm_num [Mix97.pay,A98N20.residual,ha,Nat.choose,Nat.cast_sub (by omega : 1 ≤ more N p + countAt N p 12)]
      linarith only [h1,h2,h3]
    · simpa [A98N20.residual,ha,show more N p + countAt N p 12 - 1 = 0 by omega] using h
  · simpa [A98N20.residual,ha] using h

theorem free (hn : threshold ≤ N) :
    (∑ i ∈ range 12, BQ16.cross N 0 (i+1)) + Mix97.paid N + gain N / 2 + 3 * triples N ≤
      3 * Clip90.saved N Y + Quartic70.fourth N / 5 + exceptions N := by
  have h := sum_le_sum fun p hp ↦ row hn hp
  simp only [sum_add_distrib,← sum_div,← mul_sum] at h
  unfold Mix97.paid gain triples Clip90.saved Quartic70.fourth exceptions BQ16.cross
  rw [sum_comm (s:=range 12)]
  refine le_trans (le_of_eq ?_) h
  congr 1
  congr 1
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← mul_sum,← Nat.cast_sum,← Nat.cast_add,← Article169.A96N06.split_band]
  rfl

#print axioms free

open A94N09 (scale scale_ge)
open A94N20 (densitySave)
open A93N20 (wingGain)
open A97N20 (refund11)

theorem anchorless (hn : threshold ≤ N) (he : Even N) :
    6.76311457246237559 * H N <
      2 * ((V20.survivors N).card:ℝ) - M N Y := by
  have hb : 12.902338932367021202558811075889 * scale N < BE11.base N :=
    A93N16.base_two hn he
  have hp := P13.hpos (above hn)
  have hx : 0 ≤ BE11.base N := by linarith only [hp,scale_ge hn,hb]
  linarith only [A95N17.joint_cut hn he,
    mul_le_mul_of_nonneg_right (A95N17.grid hn) hx,hb,scale_ge hn,hp]

theorem cross (hn : threshold ≤ N) (he : Even N) :
    1.297976151270592996 * H N + refund11 N <
      ∑ i ∈ range 12, BQ16.cross N 0 (i+1) := by
  have hb : 12.902338932367021202558811075889 * scale N < BE11.base N :=
    A93N16.base_two hn he
  rw [sum_range_succ,sum_range_succ]
  norm_num only [Nat.reduceAdd]
  linarith only [A97N16.ten hn he,A97N20.mix011 hn he,A97N06.cross_lower hn he,
    hb,scale_ge hn,P13.hpos (above hn)]

def savings (N : ℕ) := refund11 N + 3 * B90N05.paid N Y + 6 * ((B90N16.spare N).card:ℝ) +
  3 * A93N20.wingGain N + 6 * A92N05.credit N (E90N02.S N) + 6 * A94N20.coreGain N +
  (3 * A95N20.wingVol + 6 * A94N20.coreVol) * densitySave N

theorem savings_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ savings N := by
  have h1 : 0 ≤ refund11 N := A97N20.outside_nn _ _ _
  have h2 := B90N05.paid_nn N Y
  have h3 : 0 ≤ wingGain N := add_nonneg (A92N16.recovery_nn hn _ _) (A93N20.gain_nn _ _)
  have h4 := A92N05.credit_nn hn (E90N02.S N)
  have h5 := A94N20.coreGain_nn hn
  have h6 := A94N20.densitySave_nn hn he
  unfold savings A95N20.wingVol A94N20.coreVol
  positivity

theorem threshold_bound (hn : threshold ≤ N) (he : Even N) :
    5.64327539205105 * H N + savings N + 3 * triples N < 6 * (D12 N:ℝ) + exceptions N := by
  have hx := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at hx
  change ((B90N16.spare N).card:ℝ) + ((B90N07.cleanTwo N).card:ℝ) = _ at hx
  have hw := A95N20.wing_signed hn he
  have hc := A94N20.core_credit hn he
  have hw' := A94N20.saved_lower hn he (A95N20.wing_grid hn)
  have hc' := A94N20.saved_lower hn he (A94N20.core_grid hn)
  unfold savings
  unfold A94N20.coeff A94N20.massCap A94N20.excCap at hw hc
  unfold A95N20.wingVol at hw hw' ⊢
  unfold A94N20.coreVol at hc hc' ⊢
  linarith only [hx,hw,hc,hw',hc',anchorless hn he,cross hn he,free hn,
    Mix97.lower_paid hn he,A98N20.joint hn he,A97N15.fourth hn he,
    A92N11.chen_cut hn Y,Clip90.split N Y,P13.hpos (above hn)]

theorem improvement (hn : threshold ≤ N) (he : Even N) :
    0.76685815418746981460272 * H N +
      (1.04212646692623111238368 * H N + savings N + 3 * triples N - exceptions N)/6 <
      (D12 N:ℝ) := by
  linarith only [threshold_bound hn he]

#print axioms improvement

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (6 * ((A95N02.far N).card + B95N09.refund N) + savings N + 3 * triples N - exceptions N -
        11.477279695609165786179122145964752 * H N)/6 < (D b170 N:ℝ) := by
  have h := threshold_bound hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,B95N09.two_price hn he]

#print axioms savings_nn
#print axioms threshold_bound
#print axioms margin
end Article169.A99N15
