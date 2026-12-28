import Square94

/-! Reprice the complete R94 off-diagonal grid before any progression loss.
Keep the ten fine ideal sums, then use the wider radius on the same moduli.
The diagonal and the triangular eleventh cell are separate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A95N16
open Finset Real Sift Charge55
open A94N09 (old scale scale_ge extra cross_gain)
open A90N18 (Y Y_lt joint_product)
open A92N18 (scored)
open Reverse92 (score)
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)
open Best93 (anchorCredit reserve credit)
open Best94 (gain gain_nn)
variable {N j : ℕ}
open private Article169.BQ16.keys Article169.BQ16.inject from Route60.Q16
open private Article169.R66A14.edge Article169.R66A14.x0 from R66A14
open private Article169.Next75A17.base Article169.Next75A17.base_id
  Article169.Next75A17.base_pos Article169.Next75A17.fee from Next75A17
open private Article169.A81N17.coeff Article169.A81N17.pair from A81N17
open private Article169.A94N06.Rect.rate Article169.A94N06.Rect.quick
  Article169.A94N06.Rect.quick_eq Article169.A94N06.Rect.rectangle
  Article169.A94N06.Rect.pairMass Article169.A94N06.Rect.bands
  Article169.A94N06.Rect.num1 Article169.A94N06.Rect.num2 Article169.A94N06.Rect.num3
  Article169.A94N06.Rect.num4 Article169.A94N06.Rect.num5 Article169.A94N06.Rect.num6
  Article169.A94N06.Rect.num7 Article169.A94N06.Rect.num8 Article169.A94N06.Rect.num9
  Article169.A94N06.Rect.num10 from A94N06
local notation "keys" => Article169.BQ16.keys
local notation "ed" => Article169.R66A14.edge

private def price (j : ℕ) : ℚ :=
  ([0,0.2846435649881378,0.2500682390988121,0.1207746712670080,0.1193346753963998,
    0.1717374139555935,0.1550556371244370,0.0812656494548649,0.0174165178354164,
    0.0176954583509666,0.0666650215861833] : List ℚ).getD j 0

private theorem priced (hj : j ∈ Ico 1 11) : price j ≤ Article169.A94N06.Rect.rate j := by
  obtain ⟨l,r⟩ := mem_Ico.mp hj
  interval_cases j
  · exact Article169.A94N06.Rect.num1
  · exact Article169.A94N06.Rect.num2
  · exact Article169.A94N06.Rect.num3
  · exact Article169.A94N06.Rect.num4
  · exact Article169.A94N06.Rect.num5
  · exact Article169.A94N06.Rect.num6
  · exact Article169.A94N06.Rect.num7
  · exact Article169.A94N06.Rect.num8
  · exact Article169.A94N06.Rect.num9
  · exact Article169.A94N06.Rect.num10

private theorem ideal (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11) :
    (price j:ℝ) * Article169.Next75A17.base N ≤ ∑ t ∈ keys N 0 j, old N t := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hj
  have hne : 0 ≠ j := by omega
  have hu := (show ∀ k ∈ Ico 1 11, ed 1 + ed (k+1) ≤ 0.325 by decide +kernel) j hj
  have h := (Rat.cast_le (K:=ℝ)).mpr (priced hj)
  unfold Article169.A94N06.Rect.rate at h
  rw [show Article169.A94N06.Rect.quick = Article169.A81N17.coeff from
    funext fun a ↦ funext (Article169.A94N06.Rect.quick_eq a)] at h
  rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
  refine (mul_le_mul_of_nonneg_right h (Article169.Next75A17.base_pos N he)).trans ?_
  rw [mul_right_comm,Article169.Next75A17.base_id,Article169.BQ16.keys,
    sum_image (Article169.BQ16.inject hne N),sum_product]
  refine (mul_le_mul_of_nonneg_left (Article169.A94N06.Rect.rectangle hn
    (by decide : 0 ∈ Article169.A94N06.Rect.bands) (mem_range.mpr hr) hu)
    (Article169.R66A14.x0 he)).trans ?_
  unfold Article169.A94N06.Rect.pairMass
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun q hq ↦ Article169.A81N17.pair hn he (by decide : 0 < 11) hr hu hne hp hq

private theorem total_price : (∑ i ∈ range 10, price (i+1)) = 1.2846568490578194 := by
  decide +kernel
private theorem total_extra : 0.000000575072 ≤ (∑ i ∈ range 10, extra (i+1)) := by
  decide +kernel

theorem ten (hn : threshold ≤ N) (he : Even N) :
    0.0995677503878459151917 * BE11.base N + 0.00000741972483451416 * scale N <
      ∑ i ∈ range 10, BQ16.cross N 0 (i+1) := by
  have h : (∑ i ∈ range 10, ((price (i+1):ℝ) * Article169.Next75A17.base N +
      (extra (i+1):ℝ) * BE11.base N)) ≤
      ∑ i ∈ range 10, (BQ16.cross N 0 (i+1) + 4.902e-12 * H N) := by
    refine sum_le_sum fun i hi ↦ ?_
    have hj : i+1 ∈ Ico 1 11 := mem_Ico.mpr ⟨by omega,by have := mem_range.mp hi; omega⟩
    exact (add_le_add (ideal hn he hj) le_rfl).trans (cross_gain hn he hj)
  rw [sum_add_distrib,← sum_mul,← sum_mul,← Rat.cast_sum,← Rat.cast_sum,total_price,
    show ((1.2846568490578194:ℚ):ℝ) = 1.2846568490578194 by norm_num,
    sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at h
  have hb : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hc := (Rat.cast_le (K:=ℝ)).mpr total_extra
  rw [show ((0.000000575072:ℚ):ℝ) = 0.000000575072 by norm_num] at hc
  have hd : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hx : 12.9023388 * Article169.Next75A17.base N = BE11.base N := Article169.Next75A17.base_id N
  linarith only [h,hx,mul_le_mul_of_nonneg_right hc hb,hb,hd,scale_ge hn,P13.hpos (above hn)]

#print axioms ideal
#print axioms ten

/-- Measured surplus of the ten pairs over their old ideal-price floor.
Its divisor accounts for the factor one third in scored and one half in clean.
It includes the wide-radius increment, so the latter is never added twice. -/
def earned (N : ℕ) :=
  ((∑ i ∈ range 10, BQ16.cross N 0 (i+1)) - 0.0995677503878459151917 * BE11.base N) / 6

theorem earned_floor (hn : threshold ≤ N) (he : Even N) :
    0.00000123662080575236 * scale N < earned N := by
  unfold earned
  linarith only [ten hn he]

theorem pairs_joint (hn : threshold ≤ N) (he : Even N) :
    0.1335089132475097201217 * BE11.base N + 4 * A78N17.plus00 N + 2 * A93N09.excess N -
      3 * A80N17.wideErr N + 6 * earned N ≤ A90N08.pairs N + BQ16.cross N 0 11 := by
  have h00 : 0.01651472386280223624 * BE11.base N +
      2 * A78N17.plus00 N + A93N09.excess N - Article169.Next75A17.fee N 0 = BQ16.diag N 0 := by
    unfold A93N09.excess A93N09.benchmark BE11.base
    ring
  unfold A90N08.pairs earned
  linarith only [A93N06.mix011 hn he,A92N06.cell_le (N:=N) 11 (by decide),
    h00,A93N09.fee_le N]

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.52647340831898598807 * H N + 6.52647340832438998907 * (H N / log N) +
      4/3 * A78N17.plus00 N + anchorCredit N + 2 * earned N <
      scored N + BQ16.cross N 0 11 / 3 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hp := P13.hpos (above hn)
  unfold scored Best93.anchorCredit
  linarith only [joint_product hn he Y_lt.le,mul_le_mul_of_nonneg_right (A94N17.grid hn) hb,
    A94N17.first hn he,pairs_joint hn he,B90N06.corrected hn he,
    A93N16.base_two hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76656314048237271509 * H N + reserve N + gain N + earned N) +
      2 * H N / 10^107 < score N := by
  unfold score Best93.reserve Best92.reserve Best94.gain
  have h := anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  linarith only [h,Union92.combined hn,A94N15.short_bound hn he,B90N08.cross_lower hn he,
    A94N20.switch_total hn he,Quartic93.fourth hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.76656314048237271509 * H N + reserve N + gain N + earned N + paid N Y / 2 <
      ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76656314048237271509 * H N + credit N + gain N + earned N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,clean hn he]

theorem net (hn : threshold ≤ N) (he : Even N) :
    0.76656437710317846745 * H N + credit N + gain N < (D12 N:ℝ) := by
  linarith only [signed hn he,earned_floor hn he,scale_ge hn]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76656445549484513411 * H N < (D12 N:ℝ) := by
  linarith only [net hn he,gain_nn hn he,A94N09.credit_floor hn,
    (A94N09.diagonal_gain hn he).1,scale_ge hn,P13.hpos (above hn)]

#print axioms earned_floor
#print axioms pairs_joint
#print axioms signed
#print axioms net
#print axioms chen

/- The two estimates for the box overlap. Enlarge each by the same
amount before taking the maximum. The fourth-wave test is separate. -/
open A90N09.Coupled (pairWave)
open B90N09 (box)
open Close86 (gap)

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Best94.limit N + 2 * earned N - A90N09.Joint.mass N * (box N).card) / 2 <
      (D b170 N:ℝ) := by
  unfold Best94.limit Best94.increase Overlap93.limit
  linarith only [A94N08.bound hn he,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem euler (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Focus94.balance N + 2 * earned N - A90N09.Joint.mass N * (box N).card) / 2 <
      (D b170 N:ℝ) := by
  unfold Focus94.balance
  rcases le_total (A94N19.limit N + 2 * Best94.increase N) (Best94.limit N) with h|h
  · rw [max_eq_left h]
    exact margin hn he
  rw [max_eq_right h]
  have hb := (A94N19.angular_segment hn he).2
  unfold A94N19.baseB A94N19.model at hb
  have hs := signed hn he
  rw [P01.split b170,Nat.cast_add] at hs
  unfold A94N19.limit Best94.increase
  linarith only [hb,hs,P13.hpos (above hn)]

theorem wave (hn : threshold ≤ N) (he : Even N) :
    Best94.waveLimit N + 8 * earned N < pairWave N 4 + 8 * gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold Best94.waveLimit Best94.increase Close93.fourth Close86.gap
  linarith only [hr,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.mass_bound hn he,A94N08.bonus_le hn he,P13.hpos (above hn)]

/-- Any failure at the printed threshold must violate both enlarged tests. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
      (Focus94.balance N + 0.00000247324161150472 * scale N <
         A90N09.Joint.mass N * (box N).card ∧
       Best94.waveLimit N + 0.00000989296644601888 * scale N < pairWave N 4) := by
  by_cases h : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ)
  · exact .inl h
  have hg : gap N ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
  exact .inr ⟨by linarith only [euler hn he,earned_floor hn he,le_of_not_gt h],
    by linarith only [wave hn he,earned_floor hn he,hg]⟩

#print axioms euler
#print axioms wave
#print axioms obstruction

/-- Auxiliary exponent for the same positive count. The original b170
is still the parameter of the preceding inequalities. -/
theorem log_cut :
    log ((1-0.4760632800170061552831783)/0.4760632800170061552831783) ≤
      0.095820127029605641149665 := by
  have h := Real.sum_range_sub_log_div_le
    (x:=1-2*0.4760632800170061552831783) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    (0.000003439258 + 3.379e-18) * H N +
      A90N09.refund N 0.4760632800170061552831783 / 2 < (D 0.908627438887006077 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.908627438887006077,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.908627438887006077)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,hu,P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.908627438887006077 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn),
    A90N09.refund_nn hn 0.4760632800170061552831783]

theorem count_pos (hn : threshold ≤ N) (he : Even N) :
    4.221e-18 * H N < (D 0.908627048261566517 N:ℝ) := by
  have hx : log ((1-0.4760631727865172384491228)/0.4760631727865172384491228) ≤
      0.095820556936855641044477 := by
    have h := Real.sum_range_sub_log_div_le
      (x:=1-2*0.4760631727865172384491228) (by norm_num) 12
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have h := chen hn he
  rw [P01.split 0.908627048261566517,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.908627048261566517)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
  linarith only [h,hu,P13.hpos (above hn),A90N09.refund_nn hn 0.4760631727865172384491228]

#print axioms explicit_count
#print axioms count_pos
end Article169.A95N16
