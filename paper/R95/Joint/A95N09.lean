import Square94
import Focus94

/-! Use the R94 grid at the ideal-price stage and widen the radius
on the same moduli. Pay the wide discrepancy once per rectangle. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 70000000
open scoped Classical
namespace Article169.A95N09
open Finset Real Sift Charge55
open A94N09 (old scale scale_ge extra cross_gain)
variable {N j : ℕ}

open private Article169.R66A14.edge Article169.R66A14.x0 from R66A14
open private Article169.A81N17.coeff Article169.A81N17.pair from A81N17
open private Article169.BQ16.keys Article169.BQ16.inject from Route60.Q16
open private Article169.Next75A17.base Article169.Next75A17.base_id
  Article169.Next75A17.base_pos Article169.Next75A17.fee from Next75A17
open private Article169.A94N06.Rect.bands Article169.A94N06.Rect.rate
  Article169.A94N06.Rect.quick Article169.A94N06.Rect.quick_eq
  Article169.A94N06.Rect.pairMass Article169.A94N06.Rect.rectangle
  Article169.A94N06.Rect.num1
  Article169.A94N06.Rect.num2
  Article169.A94N06.Rect.num3
  Article169.A94N06.Rect.num4
  Article169.A94N06.Rect.num5
  Article169.A94N06.Rect.num6
  Article169.A94N06.Rect.num7
  Article169.A94N06.Rect.num8
  Article169.A94N06.Rect.num9
  Article169.A94N06.Rect.num10
  from A94N06
local notation "keys" => Article169.BQ16.keys
local notation "ed" => Article169.R66A14.edge
private def price (j : ℕ) : ℚ :=
  ([0,0.2846435649881378,0.2500682390988121,0.1207746712670080,0.1193346753963998,0.1717374139555935,
    0.1550556371244370,0.0812656494548649,0.0174165178354164,0.0176954583509666,0.0666650215861833] : List ℚ).getD j 0

private theorem grid (hj : j ∈ Ico 1 11) : price j ≤ Article169.A94N06.Rect.rate j := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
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

/-- Reuse the certified rectangle before applying the old-radius test. -/
private theorem price_le (hn : threshold ≤ N) (he : Even N) (h : j ∈ Ico 1 11) :
    (price j:ℝ) * Article169.Next75A17.base N ≤ ∑ t ∈ keys N 0 j, old N t := by
  have hB := grid h
  have hu := (show ∀ i ∈ Ico 1 11, ed 1 + ed (i+1) ≤ 0.325 by decide +kernel) j h
  have hj' := (mem_Ico.mp h).2
  have hj : j ∈ Article169.A94N06.Rect.bands := mem_range.mpr hj'
  have hne : 0 ≠ j := by have := (mem_Ico.mp h).1; omega
  unfold old
  have h := (Rat.cast_le (K:=ℝ)).mpr hB
  unfold Article169.A94N06.Rect.rate at h
  rw [show Article169.A94N06.Rect.quick = Article169.A81N17.coeff from funext fun a ↦ funext (Article169.A94N06.Rect.quick_eq a)] at h
  rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
  refine (mul_le_mul_of_nonneg_right h (Article169.Next75A17.base_pos N he)).trans ?_
  rw [mul_right_comm,Article169.Next75A17.base_id,Article169.BQ16.keys,
    sum_image (Article169.BQ16.inject hne N),sum_product]
  refine (mul_le_mul_of_nonneg_left (Article169.A94N06.Rect.rectangle hn (by decide : 0 ∈ Article169.A94N06.Rect.bands) hj hu)
    (Article169.R66A14.x0 he)).trans ?_
  unfold Article169.A94N06.Rect.pairMass
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun q hq ↦ Article169.A81N17.pair hn he (by decide : 0 < 11) hj' hu hne hp hq

private theorem price_total : (∑ i ∈ range 10, price (i+1)) = 1.2846568490578194 := by decide +kernel
open private Article169.A94N09.extra_total from A94N09
/-- The old ten ideal prices are all retained. The increase is net of
ten full transfer charges, so disjointness of the new tests is unnecessary. -/
theorem ten (hn : threshold ≤ N) (he : Even N) :
    0.0995677503878459151917 * BE11.base N + 0.00000741972 * scale N <
      ∑ i ∈ range 10, BQ16.cross N 0 (i+1) := by
  have h : (∑ i ∈ range 10, ((price (i+1):ℝ) * Article169.Next75A17.base N +
      (extra (i+1):ℝ) * BE11.base N)) ≤
      ∑ i ∈ range 10, (BQ16.cross N 0 (i+1) + 4.902e-12 * H N) := by
    refine sum_le_sum fun i hi => ?_
    have hj : i+1 ∈ Ico 1 11 := mem_Ico.mpr ⟨by omega,by have := mem_range.mp hi; omega⟩
    exact (add_le_add (price_le hn he hj) le_rfl).trans (cross_gain hn he hj)
  rw [sum_add_distrib,← sum_mul,← sum_mul,← Rat.cast_sum,← Rat.cast_sum,price_total,
    show ((1.2846568490578194:ℚ):ℝ) = 1.2846568490578194 by norm_num,
    sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at h
  have hb : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hc := (Rat.cast_le (K:=ℝ)).mpr Article169.A94N09.extra_total
  rw [show ((0.000000575072:ℚ):ℝ) = 0.000000575072 by norm_num] at hc
  have hd : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hx : 12.9023388 * Article169.Next75A17.base N = BE11.base N := Article169.Next75A17.base_id N
  linarith only [h,hx,mul_le_mul_of_nonneg_right hc hb,hb,hd,scale_ge hn,P13.hpos (above hn)]


#print axioms price_le
#print axioms ten

/- Stratify the diagonal by the smaller of its two log-prime sizes.
The nested cuts are differenced before the transfer, so each pair occurs once. -/
section Diagonal
open A94N09 (diagonal actual rho step envelope Admissible)
open private Article169.R66A14.ps from R66A14
open private Article169.BM17.in_early from Route57.M17
open private Article169.BQ16.diag_eq from Route60.Q16
variable {a b u k m : ℝ}
private def tailBand (N : ℕ) (a : ℝ) :=
  (primes (Cut.z N 0.105) \ primes (Cut.z N a)).filter fun p => ¬p ∣ N
private def slice (N : ℕ) (a : ℝ) := (tailBand N a).powersetCard 2
private def weight (N : ℕ) (a : ℝ) := BE11.base N * ∑ t ∈ slice N a, rho t
private def diff (N : ℕ) (a : ℝ) :=
  (∑ t ∈ slice N a, actual N t) - ∑ t ∈ slice N a, old N t

private theorem band_eq (hn : threshold ≤ N) :
    tailBand N ordinary = J12a.band N 0 := by
  rw [BD11.band_eq hn (by decide : 0 < 16),
    show Range52.edge 0 = ordinary by norm_num [Range52.edge,Tables.edges,List.getD,ordinary],
    show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]]
  rfl

private theorem sub (hn : threshold ≤ N) (hab : a ≤ b) :
    tailBand N b ⊆ tailBand N a := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have h : primes (Cut.z N a) ⊆ primes (Cut.z N b) :=
    Nat.primesBelow_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hab))
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hm
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,fun hx => hl (h hx)⟩,hd⟩

private theorem in_band (hn : threshold ≤ N) (ha : ordinary ≤ a) :
    tailBand N a ⊆ J12a.band N 0 := (sub hn ha).trans (band_eq hn).subset

private theorem admissible (hn : threshold ≤ N) (ha : ordinary ≤ a)
    (hu : (0.499899 - 2*a)*11.49 + step ≤ u) :
    ∀ t ∈ slice N a, Admissible N u t := by
  intro t ht
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have lo (p : ℕ) (hp : p ∈ tailBand N a) : a ≤ V04.size N p := by
    have hh := (mem_sdiff.mp (mem_filter.mp hp).1).2
    have pr := (Prime55.facts hn (mem_filter.mp (in_band hn ha hp)).1).1
    have hz : Cut.z N a ≤ p := le_of_not_gt fun h => hh (mem_filter.mpr ⟨mem_range.mpr h,pr⟩)
    rw [V04.size,le_div_iff₀ (log_pos hN),← log_rpow h0]
    exact log_le_log (by positivity) (Nat.ceil_le.mp hz)
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  have h := hs.trans (in_band hn ha)
  have hd : t ∈ Duo55.duo N := mem_powersetCard.mpr
    ⟨fun _ hx => Article169.BM17.in_early (h hx),hc⟩
  refine ⟨hc,BD08.fits_some hn hd,?_⟩
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  have hp := h (mem_insert_self _ _)
  have hq := h (mem_insert_of_mem (mem_singleton_self _))
  refine ⟨V04.size N p + V04.size N q,?_,?_,?_⟩
  · rw [rpow_add h0,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,
      modulus,prod_pair hpq,Nat.cast_mul]
  · linarith only [(BM19.band_size hp).2,(BM19.band_size hq).2]
  linarith only [lo p (hs (mem_insert_self _ _)),
    lo q (hs (mem_insert_of_mem (mem_singleton_self _))),hu]

private theorem lower_mass (hn : threshold ≤ N) (he : Even N)
    (ha : ordinary ≤ a) (hb : a ≤ 0.105) (hm : 1/10^20 ≤ m)
    (hx : exp (m + 2/10^12) ≤ 0.105 / a) :
    (m * (m - 1/10^20) / 2) * BE11.base N ≤ weight N a := by
  have ha' : 0.01 ≤ a := by unfold ordinary at ha; linarith only [ha]
  have hl : m ≤ Z10.mass (tailBand N a) := by
    refine le_trans ?_ (BD11.interval_lower hn ha' hb (by norm_num))
    rw [le_sub_iff_add_le,le_log_iff_exp_le (div_pos (by norm_num) (by linarith only [ha']))]
    exact hx
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  unfold weight
  rw [mul_comm (BE11.base N)]
  exact mul_le_mul_of_nonneg_right (BD11.pair_lower hn
    ((in_band hn ha).trans (filter_subset _ _)) hm hl) hp

private theorem shell (hn : threshold ≤ N) (he : Even N)
    (ha : ordinary ≤ a) (hab : a ≤ b) (hv : (0.499899-2*a)*11.49 + step ≤ u)
    (hu : u ≤ 3.75) (hk : 0 ≤ k)
    (hc : k*u ≤ 3.5621448359457 * (step/(u-1)-envelope u*step)) :
    k * (weight N a - weight N b) ≤ diff N a - diff N b + 4.902e-12 * H N := by
  have sub' : slice N b ⊆ slice N a := by
    intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨hs.trans (sub hn hab),hc⟩
  have h := A94N09.lift (S:=slice N a \ slice N b) hn he
    (fun t ht => admissible hn ha hv t (mem_sdiff.mp ht).1) hu hk hc
  rw [eq_sub_of_add_eq (sum_sdiff (f:=old N) sub'),
    eq_sub_of_add_eq (sum_sdiff (f:=actual N) sub'),eq_sub_of_add_eq (sum_sdiff (f:=rho) sub')] at h
  unfold weight diff
  linarith only [h]

theorem diag_lift (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ diagonal N, old N t) + 2.9086e-7 * scale N < BQ16.diag N 0 := by
  have hbase : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hm0 : 0.01761229716056047 * BE11.base N ≤ weight N ordinary := by
    unfold weight slice
    rw [band_eq hn,mul_comm (BE11.base N)]
    exact mul_le_mul_of_nonneg_right (R66A08.pair_mass hn) hp
  have hm1 := lower_mass (a:=0.089) (m:=0.1653) hn he (by norm_num [ordinary])
    (by norm_num) (by norm_num) (by
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=7) (by decide)).trans ?_
      norm_num [sum_range_succ,Nat.factorial])
  have hm2 := lower_mass (a:=0.091) (m:=0.1431) hn he (by norm_num [ordinary])
    (by norm_num) (by norm_num) (by
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=7) (by decide)).trans ?_
      norm_num [sum_range_succ,Nat.factorial])
  have hm3 := lower_mass (a:=0.093) (m:=0.1213) hn he (by norm_num [ordinary])
    (by norm_num) (by norm_num) (by
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=7) (by decide)).trans ?_
      norm_num [sum_range_succ,Nat.factorial])
  have hm4 := lower_mass (a:=0.095) (m:=0.1000) hn he (by norm_num [ordinary])
    (by norm_num) (by norm_num) (by
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=7) (by decide)).trans ?_
      norm_num [sum_range_succ,Nat.factorial])
  have hm5 := lower_mass (a:=0.097) (m:=0.0792) hn he (by norm_num [ordinary])
    (by norm_num) (by norm_num) (by
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=7) (by decide)).trans ?_
      norm_num [sum_range_succ,Nat.factorial])
  have hm6 := lower_mass (a:=0.099) (m:=0.0588) hn he (by norm_num [ordinary])
    (by norm_num) (by norm_num) (by
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=7) (by decide)).trans ?_
      norm_num [sum_range_succ,Nat.factorial])
  have hm7 := lower_mass (a:=0.101) (m:=0.0388) hn he (by norm_num [ordinary])
    (by norm_num) (by norm_num) (by
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=7) (by decide)).trans ?_
      norm_num [sum_range_succ,Nat.factorial])
  have hm8 := lower_mass (a:=0.103) (m:=0.0192) hn he (by norm_num [ordinary])
    (by norm_num) (by norm_num) (by
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=7) (by decide)).trans ?_
      norm_num [sum_range_succ,Nat.factorial])
  have h0 := shell (a:=ordinary) (b:=0.089) (u:=3.744) (k:=1035e-9) hn he
    (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num [step,ordinary])
    (by norm_num) (by norm_num) (by norm_num [step,envelope,min_def])
  have h1 := shell (a:=0.089) (b:=0.091) (u:=3.6987) (k:=1128e-9) hn he
    (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num [step,ordinary])
    (by norm_num) (by norm_num) (by norm_num [step,envelope,min_def])
  have h2 := shell (a:=0.091) (b:=0.093) (u:=3.6527) (k:=1228e-9) hn he
    (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num [step,ordinary])
    (by norm_num) (by norm_num) (by norm_num [step,envelope,min_def])
  have h3 := shell (a:=0.093) (b:=0.095) (u:=3.6068) (k:=1332e-9) hn he
    (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num [step,ordinary])
    (by norm_num) (by norm_num) (by norm_num [step,envelope,min_def])
  have h4 := shell (a:=0.095) (b:=0.097) (u:=3.5608) (k:=1443e-9) hn he
    (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num [step,ordinary])
    (by norm_num) (by norm_num) (by norm_num [step,envelope,min_def])
  have h5 := shell (a:=0.097) (b:=0.099) (u:=3.5148) (k:=1560e-9) hn he
    (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num [step,ordinary])
    (by norm_num) (by norm_num) (by norm_num [step,envelope,min_def])
  have h6 := shell (a:=0.099) (b:=0.101) (u:=3.4689) (k:=1684e-9) hn he
    (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num [step,ordinary])
    (by norm_num) (by norm_num) (by norm_num [step,envelope,min_def])
  have h7 := shell (a:=0.101) (b:=0.103) (u:=3.4229) (k:=1815e-9) hn he
    (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num [step,ordinary])
    (by norm_num) (by norm_num) (by norm_num [step,envelope,min_def])
  have h8 : 1953e-9 * weight N 0.103 ≤ diff N 0.103 + 4.902e-12 * H N := by
    have h := A94N09.lift (k:=1953e-9) hn he
      (admissible (a:=0.103) (u:=3.377) hn (by norm_num [ordinary]) (by norm_num [step]))
      (by norm_num) (by norm_num) (by norm_num [step,envelope,min_def])
    unfold weight diff
    linarith only [h]
  have hd : 2.9086e-7 * scale N < diff N ordinary := by
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,hm0,hm1,hm2,hm3,hm4,hm5,hm6,hm7,hm8,
      hbase,scale_ge hn,P13.hpos (above hn)]
  unfold diff slice at hd
  rw [band_eq hn] at hd
  have hx : (∑ t ∈ diagonal N, actual N t) = BQ16.diag N 0 :=
    (Article169.BQ16.diag_eq N (by decide : 0 < 3)).symm
  rw [← hx,add_comm]
  exact lt_sub_iff_add_lt.mp hd
#print axioms diag_lift

open A93N09 (actualPlus variation)
theorem positive_variation (hn : threshold ≤ N) (he : Even N) :
    2.9086e-7 * scale N < actualPlus N ∧ actualPlus N ≤ variation N := by
  have hx : (∑ t ∈ diagonal N, actual N t) = BQ16.diag N 0 :=
    (Article169.BQ16.diag_eq N (by decide : 0 < 3)).symm
  have hv : BQ16.diag N 0 - (∑ t ∈ diagonal N, old N t) ≤ actualPlus N := by
    rw [← hx,← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_right _ _
  exact ⟨by linarith only [hv,diag_lift hn he],
    sum_le_sum fun _ _ => max_le (abs_nonneg _) (le_abs_self _)⟩

theorem diagonal_gain (hn : threshold ≤ N) (he : Even N) :
    2.90855e-7 * scale N < A93N09.excess N ∧
      3.3911e-6 * scale N < A93N09.gain N := by
  have h := A93N09.sandwich hn he
  have hp := P13.hpos (above hn)
  have hx : 2.90855e-7 * scale N < A93N09.excess N := by
    linarith only [h.1,(le_min_iff.mp h.2).2,(positive_variation hn he).1,scale_ge hn,hp]
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold A93N09.gain
  exact ⟨hx,by linarith only [hx,hw,scale_ge hn,hp]⟩

#print axioms positive_variation
#print axioms diagonal_gain
end Diagonal

/- Keep the entire signed diagonal in Best94. The added term here
comes only from wide transfers on rectangles 01 through 0,10. -/
open A94N09 (bonus)
theorem pairs_joint (hn : threshold ≤ N) (he : Even N) :
    0.1335089132475097201217 * BE11.base N + 4 * A78N17.plus00 N + 2 * A93N09.excess N -
      3 * A80N17.wideErr N + 6 * bonus N <
      A90N08.pairs N + BQ16.cross N 0 11 := by
  have h00 : 0.01651472386280223624 * BE11.base N +
      2 * A78N17.plus00 N + A93N09.excess N - Article169.Next75A17.fee N 0 = BQ16.diag N 0 := by
    unfold A93N09.excess A93N09.benchmark BE11.base
    ring
  unfold A90N08.pairs bonus
  linarith only [ten hn he,A93N06.mix011 hn he,A92N06.cell_le (N:=N) 11 (by decide),
    h00,A93N09.fee_le N]

#print axioms pairs_joint

/- Propagate through the Best94 switching bound before spending the 00 credit. -/
section Count
open Best94 (gain gain_nn limit waveLimit increase)
open A90N18 (Y Y_lt joint_product)
open A92N18 (scored)
open Reverse92 (score)
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)
open Best93 (anchorCredit reserve credit)
theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.52647340831898598807 * H N + 6.52647340832438998907 * (H N / log N) +
      4/3 * A78N17.plus00 N + anchorCredit N + 2 * bonus N < scored N + BQ16.cross N 0 11 / 3 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hp := P13.hpos (above hn)
  unfold scored Best93.anchorCredit
  linarith only [joint_product hn he Y_lt.le,mul_le_mul_of_nonneg_right (A94N17.grid hn) hb,
    A94N17.first hn he,pairs_joint hn he,B90N06.corrected hn he,
    A93N16.base_two hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]
theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76656314048237271509 * H N + reserve N + gain N + bonus N) + 2 * H N / 10^107 < score N := by
  unfold score Best93.reserve Best92.reserve gain
  have h := anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  linarith only [h,Union92.combined hn,A94N15.short_bound hn he,B90N08.cross_lower hn he,
    A94N20.switch_total hn he,Quartic93.fourth hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.76656314048237271509 * H N + reserve N + gain N + bonus N + paid N Y / 2 < ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76656314048237271509 * H N + credit N + gain N + bonus N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,clean hn he]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76656447405403938175 * H N < (D12 N:ℝ) := by
  have h := signed hn he
  unfold bonus at h
  linarith only [h,gain_nn hn he,A94N09.credit_floor hn,
    (diagonal_gain hn he).1,A94N09.scale_ge hn,P13.hpos (above hn)]
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (limit N + 2 * bonus N - A90N09.Joint.mass N * (B90N09.box N).card) / 2 < (D b170 N:ℝ) := by
  unfold limit increase Overlap93.limit
  linarith only [A94N08.bound hn he,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem wave (hn : threshold ≤ N) (he : Even N) :
    waveLimit N + 8 * bonus N < A90N09.Coupled.pairWave N 4 + 8 * Close86.gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold waveLimit increase Close93.fourth Close86.gap
  linarith only [hr,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.mass_bound hn he,A94N08.bonus_le hn he,P13.hpos (above hn)]

#print axioms signed
#print axioms chen
#print axioms margin
#print axioms wave

end Count

namespace Pool
/- For the pooled branch use the new prices with the exact A86N17
coefficients. The pre-existing R94 wide-radius allowance remains separate.
The third cell has no coefficient in this ledger. -/
private def unit (j : ℕ) : ℚ :=
  (([0,470657,564877,382057,459427,837158,1130895,976289,298698,344360,1955301] :
    List ℕ).getD j 0 : ℚ) / 10^12

private theorem units : ∀ j ∈ Ico 1 11, 0 ≤ extra j ∧
    unit j + 4.902e-12 ≤ extra j * 12.902338932367021202558811075889 := by decide +kernel

private theorem cell (hn : threshold ≤ N) (he : Even N) (j : ℕ) (hj : j ∈ Ico 1 11) :
    (price j:ℝ) * Article169.Next75A17.base N + (unit j:ℝ) * scale N ≤ BQ16.cross N 0 j := by
  obtain ⟨hx,hy⟩ := units j hj
  have h := (Rat.cast_le (K:=ℝ)).mpr hy
  rw [Rat.cast_add,Rat.cast_mul,show ((4.902e-12:ℚ):ℝ) = 4.902e-12 by norm_num,
    show ((12.902338932367021202558811075889:ℚ):ℝ) = 12.902338932367021202558811075889
      by norm_num] at h
  have hb : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hp := (P13.hpos (above hn)).le.trans (scale_ge hn)
  linarith only [price_le hn he hj,cross_gain hn he hj,mul_le_mul_of_nonneg_right h hp,
    mul_le_mul_of_nonneg_left hb.le (Rat.cast_nonneg (K:=ℝ) |>.mpr hx),scale_ge hn]

open private Article169.A81N17.mix17 Article169.A81N17.mix26 Article169.A81N17.mix08 Article169.A81N17.mix18 Article169.A81N17.mix13 Article169.A81N17.mix23 Article169.A81N17.mix09 Article169.A81N17.mix19 Article169.A81N17.mix010 Article169.A81N17.cells_le Article169.A81N17.cell_nn from A81N17
open private Article169.A80N17.cellErr Article169.A80N17.mix14 Article169.A80N17.mix15
  Article169.A80N17.mix16 Article169.A80N17.mix24 Article169.A80N17.mix25 from A80N17
local notation "cellErr" => Article169.A80N17.cellErr
private theorem fee_nn (N i : ℕ) : 0 ≤ Article169.Next75A17.fee N i :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem reserve_price (hn : threshold ≤ N) (he : Even N) :
    0.0002491855145 * Article169.Next75A17.base N + 0.000024654940 * scale N + 4.114341569402919058249 * Article169.Next75A17.base N -
      (1.5609229 * Article169.Next75A17.fee N 14 +
       2.9750086 * Article169.Next75A17.fee N 15 +
       5.0943396 * Article169.Next75A17.fee N 16 +
       4.8490566 * Article169.Next75A17.fee N 17 +
       1.3895848 * cellErr N 1 4 +
       4.3663348 * cellErr N 1 5 +
       3.9708548 * cellErr N 1 6 +
       2.0632148 * cellErr N 2 4 +
       3.6584648 * cellErr N 2 5 +
       4.4536701 * cellErr N 1 7 +
       3.4953048 * cellErr N 2 6 +
       4.449647 * cellErr N 0 8 +
       4.2512648 * cellErr N 1 8 +
       0.2912108 * cellErr N 1 3 +
       0.7495548 * cellErr N 2 3 +
       4.2441534 * cellErr N 0 9 +
       4.5622648 * cellErr N 1 9 +
       4.1739848 * cellErr N 0 10) ≤ A86N17.reserve N := by
  unfold A86N17.reserve
  have h4 := cell hn he 4 (by decide)
  have h5 := cell hn he 5 (by decide)
  have h6 := cell hn he 6 (by decide)
  have h7 := cell hn he 7 (by decide)
  have h8 := cell hn he 8 (by decide)
  have h9 := cell hn he 9 (by decide)
  have h10 := cell hn he 10 (by decide)
  norm_num [unit,price,List.getD] at h4 h5 h6 h7 h8 h9 h10
  have hf := Article169.A81N17.cell_nn N
  linarith only [Article169.Next75A17.base_pos N he,h4,h5,h6,h7,h8,h9,h10,hf 0 8,hf 0 9,hf 0 10,
    fee_nn N 14,fee_nn N 15,fee_nn N 16,fee_nn N 17,scale_ge hn,P13.hpos (above hn),
    Article169.A80N17.mix14 hn he,Article169.A80N17.mix15 hn he,
    Article169.A80N17.mix16 hn he,Article169.A80N17.mix24 hn he,Article169.A80N17.mix25 hn he,
    Article169.A81N17.mix17 hn he,Article169.A81N17.mix26 hn he,
    Article169.A81N17.mix18 hn he,Article169.A81N17.mix13 hn he,
    Article169.A81N17.mix23 hn he,Article169.A81N17.mix19 hn he]

#print axioms reserve_price

def uplift (N : ℕ) := 0.000257510263 * scale N

private theorem base_floor (hn : threshold ≤ N) (he : Even N) :
    scale N ≤ Article169.Next75A17.base N := by
  have h : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  unfold BE11.base at h
  linarith only [h,Article169.Next75A17.base_id N,scale_ge hn,P13.hpos (above hn)]

/- This is the Rows94 ledger with the above seven reserve coefficients
and the two direct terms changed. The original triple and error terms stay. -/
open A94N03 (singleton_price)
open private Article169.A94N03.side_explicit_local from A94N03
open private Article169.A94N03.tri01_local from A94N03
open private Article169.A94N03.tri10_local from A94N03
open private Article169.A94N03.cube1_local from A94N03
open private Article169.A94N03.tri12_local from A94N03
open private Article169.A94N03.tri20_local from A94N03
open private Article169.A94N03.tri21_local from A94N03
open A85N12 (Account)
open B90N11 (root joint_error)
open A93N09 (benchmark)
open A86N17 (rest pairCredit splitSaving saved)
open A78N17 (price00 plus00 plus_nonneg)
open private Article169.Next75A17.fee from Next75A17

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open A79N17 (singleCredit singleCredit_nonneg single_price)
open A80N17 (wideErr)
local notation "fee0" => Article169.Next75A17.fee
private theorem biasedCore (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    12.758180248258189173989400000 * Article169.Next75A17.base N +
      (12.575244644392431390981935312 / 3 + 0.000002913868158317131) * (T09.X N * Q11.density (small N ordinary)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + A94N09.Pool.gain N + uplift N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N + A93N09.excess N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    by change _ ≤ BQ16.diag N 0; unfold A93N09.excess benchmark; exact le_of_eq (by ring)
  have h1 := cell hn he 1 (by decide)
  have h2 := cell hn he 2 (by decide)
  norm_num [unit,price,List.getD] at h1 h2
  unfold A94N09.Pool.gain uplift
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack rest
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [reserve_price hn he,h00,h1,h2,
    fee_nn N 1, fee_nn N 4,base_floor hn he,scale_ge hn,P13.hpos (above hn),
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.A94N03.side_explicit_local hn he, Article169.A94N03.tri01_local hn he, Article169.A94N03.tri10_local hn he,
    Article169.A94N03.cube1_local hn he, Article169.A94N03.tri12_local hn he, Article169.A94N03.tri20_local hn he, Article169.A94N03.tri21_local hn he,
    root a hn he, singleton_price hn he, Article169.Next75A17.full hn he,
    (Next75A17.pure_bounds hn he).2,
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem biased (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.841574161322297239 * (H N + 0.999999999999 * (H N / log N)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + A94N09.Pool.gain N + uplift N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h := biasedCore a hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, D89N01.Density.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


theorem settled (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.841574161322297239 * (H N + 0.999999999999 * (H N / log N)) + saved N + 11.6595771 * A93N09.excess N + A94N09.Pool.gain N + uplift N -
      1.050416636802e-10 * H N - 18.00000000000018 * A85N12.full a -
      3.432700200000214327002 * A85N12.hard a ≤ Budget64.S N := by
  unfold saved splitSaving
  linarith only [biased a hn he,joint_error a hn he,P13.hpos (above hn)]

theorem ledger (hn : threshold ≤ N) (he : Even N) :
    66.841574161210469575 * H N + 66.841574161255455664 * (H N / log N) +
      saved N + 11.6595771 * A93N09.excess N + A94N09.Pool.gain N + uplift N < Budget64.S N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have ht := settled a hn he
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  unfold A85N12.full at ht
  have hp := P13.hpos (above hn)
  linarith only [ht,ha,hm,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms ledger
open Angle Tables Pricing
open Budget64 (rowFee edgeFee)
open A93N10 (defect hits)
open Rows94 (retained retained_nn gain)
theorem signed_full (hn : threshold ≤ N) (he : Even N) :
    66.841587364814522018 * H N + 66.841587364964571190 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N + uplift N < Budget64.S N := by
  have h := ledger hn he
  unfold A86N17.saved at h
  unfold A93N09.gain retained
  linarith only [h,A93N03.slack hn he,A93N03.pure_slack hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    (R - 18 * Rows93.fee N) * H N + gain N + uplift N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have h : (R - 18 * Rows93.fee N) * H N =
      (R - 18 * 1.528047395792079529) * H N + Pooled92.saved N + Rows93.gain N := by
    unfold Rows93.fee Pooled92.fee
    field_simp [hp.ne']
    ring
  rw [h]
  unfold R Pooled92.saved Rows93.gain A93N03.gain Rows94.gain A94N03.gain
  linarith only [signed_full hn he,hp]


theorem rows (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (Rows94.fee N - uplift N / H N / 18) ∧
      rowFee N < Rows94.fee N - uplift N / H N / 18 := by
  have hp := P13.hpos (above hn)
  have h : R - 18 * Rows93.fee N < (Budget64.S N - gain N - uplift N) / H N := by
    rw [lt_div_iff₀ hp]
    linarith only [lower hn he]
  rw [sub_div,sub_div] at h
  have hs : rowFee N < Rows94.fee N - uplift N / H N / 18 := by
    unfold rowFee Rows94.fee
    linarith only [h]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.841883727583522018 * H N < Budget64.S N := by
  have h := signed_full hn he
  unfold A94N09.Pool.gain uplift at h
  linarith only [h,scale_ge hn,(diagonal_gain hn he).2,retained_nn hn,
    A78N17.plus_nonneg N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The threshold and predicates agree with Overlap93.fixed_rows. -/
theorem fixed_rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.528028641239 ∧
    Budget64.rowFee N < 1.528028641239 ∧
    66.841883727583522018 * H N < Budget64.S N := by
  rw [← Nero.e] at hn
  have hp := P13.hpos (above hn)
  have hf : Budget64.rowFee N < 1.528028641239 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hf.le,hf,positive hn he⟩

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Rows93.cap N + gain N + uplift N - Top.total N) / 18 < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht := Ledger65.invariant N false
  unfold Sharp54.bill at ht
  have hu := Pricing.to_upper hn ((Budget64.exact_edge hn _).mpr (le_refl (edgeFee N)))
  have heq : edgeFee N * H N = Pooled92.estimate N * H N + defect N - (hits N).card := by
    rw [A93N10.edge_exact hn,add_mul,div_mul_cancel₀ _ hp.ne',add_sub_assoc]
  have hx := lower hn he
  unfold Rows93.fee at hx
  have hyd : (R - 18 * (Pooled92.fee N - Rows93.gain N / H N / 18)) * H N =
      (R - 18 * Pooled92.fee N) * H N + Rows93.gain N := by
    field_simp [hp.ne']
    ring
  rw [hyd] at hx
  unfold Rows93.cap Pooled92.cap Pooled92.room
  linarith only [ht,hx,hu,heq,Ledger65.balance hn false,hp]

theorem ranked (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Rows93.limit N + gain N + uplift N - Rows93.ranks N) / 18 < (D b170 N:ℝ) := by
  unfold Rows93.limit Rows93.ranks
  linarith only [margin hn he,A93N02.total_upper hn he]

#print axioms signed_full
#print axioms rows
#print axioms fixed_rows
#print axioms margin
#print axioms ranked
end Pool

end Article169.A95N09
