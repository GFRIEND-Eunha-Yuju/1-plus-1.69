import B95N09
import Count95

/-! Keep the original three switches and the full loss account.
Separate the common density saving inside the old extra term.  Refine
the mixed contribution by restricting the first prime before evaluating
the change of sieve radius. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.A96N20
open Finset Real Sift Charge55 Duo55 GoldbachBelowTwo.Sieve
open B90N16 (tailS)
open Tail90 (tailT)
open A90N18 (Y wing core)
open A92N16 (recovery)
open A93N20 (tailGain wingGain)
open A94N20 (coeff massCap excCap saved coreVol coreGain densitySave)
open A95N20 (wingVol tailVol)
variable {N j : ℕ}

def volume : ℝ := (tailVol + 2 * wingVol + 6 * coreVol) / 6

theorem switch_total (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) + tailGain N +
      2 * (((wing N Y).card:ℝ) + wingGain N) +
      6 * (((core N Y).card:ℝ) + A92N05.credit N (E90N02.S N)) + 6 * A95N20.extra N <
      14.967339125098769810271632808581445142724 * H N := by
  have hw := A95N20.wing_signed hn he
  have hc := A94N20.core_credit hn he
  have ht := A95N20.tail_bound hn he
  unfold A95N20.extra
  unfold coeff massCap excCap wingVol coreVol tailVol at *
  linarith only [hw,hc,ht,P13.hpos (above hn)]

theorem switch_floor (hn : threshold ≤ N) (he : Even N) :
    volume * densitySave N + coreGain N ≤ A95N20.extra N := by
  have h1 := A94N20.saved_lower hn he (A95N20.tail_grid hn)
  have h2 := A94N20.saved_lower hn he (A95N20.wing_grid hn)
  have h3 := A94N20.saved_lower hn he (A94N20.core_grid hn)
  unfold A95N20.extra volume
  linarith only [h1,h2,h3]

theorem switch_density (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) + tailGain N +
      2 * (((wing N Y).card:ℝ) + wingGain N) +
      6 * (((core N Y).card:ℝ) + A92N05.credit N (E90N02.S N) + coreGain N) +
      1.87091739063734622620911740544718678443733 * densitySave N <
      14.967339125098769810271632808581445142724 * H N := by
  have h := switch_floor hn he
  unfold volume tailVol wingVol coreVol at h
  linarith only [switch_total hn he,h]

#print axioms switch_total
#print axioms switch_density

section Mixed
open A94N09 (old actual scale scale_ge rho step envelope envelopeQ Admissible wt delta)
open private Article169.BQ16.keys Article169.BQ16.inject Article169.BQ16.apart from Route60.Q16
open private Article169.B76N06.cross_eq from B76N06
open private Article169.A81N17.upper from A81N17
open private Article169.R66A14.edge Article169.R66A14.ps from R66A14
open private Article169.A94N09.cross_mem Article169.A94N09.checked from A94N09
open private Article169.A95N09.tailBand Article169.A95N09.in_band
  Article169.A95N09.sub Article169.A95N09.band_eq from A95N09
open private Article169.A95N16.price Article169.A95N16.ideal
  Article169.A95N16.total_price from A95N16
open private Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17
local notation "keys" => Article169.BQ16.keys
local notation "ed" => Article169.R66A14.edge
local notation "band" => Article169.A95N09.tailBand
local notation "baseline" => Article169.Next75A17.base
variable {a b : ℝ} {t : Finset ℕ}

def box (N j : ℕ) (a : ℝ) :=
  ((band N a) ×ˢ (J12a.band N j)).image (fun x => ({x.1,x.2} : Finset ℕ))

theorem box_sub (hn : threshold ≤ N) (hab : a ≤ b) : box N j b ⊆ box N j a :=
  image_mono _ (product_subset_product (Article169.A95N09.sub hn hab) (Subset.refl _))

theorem box_zero (hn : threshold ≤ N) : box N j ordinary = keys N 0 j := by
  rw [box,Article169.A95N09.band_eq hn]
  rfl

theorem box_keys (hn : threshold ≤ N) (ha : ordinary ≤ a) : box N j a ⊆ keys N 0 j :=
  (box_sub hn ha).trans (box_zero hn).subset

theorem box_mass (hn : threshold ≤ N) (hj : j ∈ Ico 1 11) (ha : ordinary ≤ a) :
    Z10.mass (band N a) * (wt j:ℝ) ≤ ∑ t ∈ box N j a, rho t := by
  have hz : 0 ≠ j := by have := (mem_Ico.mp hj).1; omega
  have hu : j < 16 := (mem_Ico.mp hj).2.trans (by decide)
  have hw : (wt j:ℝ) ≤ ∑ p ∈ J12a.band N j, Z13.a p := by
    unfold wt
    push_cast
    exact BD11.band_numeric hn hu
  have hs := Article169.A95N09.in_band hn ha
  have hpos : 0 ≤ Z10.mass (band N a) := by
    refine sum_nonneg fun p hp => div_nonneg zero_le_one (sub_nonneg.mpr ?_)
    exact_mod_cast (Prime55.facts hn (mem_filter.mp (hs hp)).1).1.one_le
  refine (mul_le_mul_of_nonneg_left hw hpos).trans_eq ?_
  have hi := (Article169.BQ16.inject hz N).mono
    (show (↑((band N a) ×ˢ J12a.band N j) : Set (ℕ × ℕ)) ⊆
      ↑((J12a.band N 0) ×ˢ J12a.band N j) from product_subset_product hs (Subset.refl _))
  rw [box,sum_image hi,sum_product,Z10.mass,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hpq := Article169.BQ16.apart hz (hs hp) hq
  have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
    simp [(Prime55.facts hn (mem_filter.mp (hs hp)).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
  change _ = 1 / ((modulus {p,q}).totient:ℝ)
  rw [← Z13.rho_eq ht',Y05.rho,prod_pair hpq]
  rfl

/- Lower endpoints for the first prime, leaving the second band intact. -/
def cut (i : ℕ) : ℚ := 100/1149 + (0.105 - 100/1149)*(i:ℚ)/16
def edge (j i : ℕ) : ℚ := (0.499899999999 - (cut i + ed j)) * 11.49
def k (j i : ℕ) : ℚ := 3.5621448359457 * (0.00001148998851 / (edge j i - 1) -
  envelopeQ (edge j i) * 0.00001148998851) / edge j i
def inc (j i : ℕ) : ℚ := k j i - if i = 0 then 0 else k j (i-1)

private theorem grid : ∀ j ∈ Ico 1 11, ∀ i ∈ range 16,
    0 ≤ inc j i ∧ 0 ≤ k j i ∧ edge j i ≤ 3.75 ∧
    k j i * edge j i ≤ 3.5621448359457 *
      (0.00001148998851 / (edge j i-1) - envelopeQ (edge j i) * 0.00001148998851) := by
  decide +kernel

theorem starts (i : ℕ) : ordinary ≤ (cut i:ℝ) := by
  unfold ordinary cut
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) i]

theorem next_cut (i : ℕ) : (cut i:ℝ) ≤ cut (i+1) := by
  unfold cut
  push_cast
  linarith only

theorem fits (hn : threshold ≤ N) (hj : j ∈ Ico 1 11) {i : ℕ}
    (ht : t ∈ box N j (cut i)) : Admissible N (edge j i) t := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  obtain ⟨hc,hel,_⟩ := Article169.A94N09.cross_mem hn hj (box_keys hn (starts i) ht)
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  have hp₀ := Article169.A95N09.in_band hn (starts i) hp
  have hpq := Article169.BQ16.apart (by omega : 0 ≠ j) hp₀ hq
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  have hp' : (cut i:ℝ) ≤ V04.size N p := by
    have hh := (mem_sdiff.mp (mem_filter.mp hp).1).2
    have pr := (Prime55.facts hn (mem_filter.mp hp₀).1).1
    have hz : Cut.z N (cut i) ≤ p := le_of_not_gt fun h =>
      hh (mem_filter.mpr ⟨mem_range.mpr h,pr⟩)
    rw [V04.size,le_div_iff₀ (log_pos hN),← log_rpow h0]
    exact log_le_log (by positivity) (Nat.ceil_le.mp hz)
  refine ⟨hc,hel,V04.size N p + V04.size N q,?_,?_,?_⟩
  · change (N:ℝ) ^ _ = (modulus {p,q}:ℝ)
    rw [rpow_add h0,Article169.R66A14.ps hn hp₀,Article169.R66A14.ps hn hq,
      modulus,prod_pair hpq,Nat.cast_mul]
  · have h := (Rat.cast_le (K:=ℝ)).mpr (Article169.A94N09.checked j hj).1
    norm_num only [Rat.cast_add,Rat.cast_ofScientific] at h
    linarith only [h,(BM19.band_size hp₀).2,Article169.A81N17.upper hu hq]
  · have hq' : (ed j:ℝ) ≤ V04.size N q :=
      (V18.le_level_iff hl (by omega)).mp (mem_filter.mp hq).2.ge
    unfold edge step
    push_cast
    linarith only [hp',hq']

def revised (N : ℕ) (t : Finset ℕ) :=
  Ideal53.price false N (modulus t) ordinary (A92N11.rad N t) (T09.X N)

theorem local_gain (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11)
    {i : ℕ} (hi : i ∈ range 16) (ht : t ∈ box N j (cut i)) :
    (k j i:ℝ) * (BE11.base N * rho t) ≤ revised N t - old N t := by
  obtain ⟨_,ha,hu,hc⟩ := grid j hj i hi
  obtain ⟨_,_,v,hm,hv,hb⟩ := fits hn hj ht
  have hc' := (Rat.cast_le (K:=ℝ)).mpr hc
  have hu' := (Rat.cast_le (K:=ℝ)).mpr hu
  have eq : (envelopeQ (edge j i):ℝ) = envelope (edge j i) := by
    unfold envelopeQ envelope
    simp only [Rat.cast_min]
    push_cast
    norm_num
  rw [Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_mul,eq] at hc'
  push_cast at hc' hu'
  have h := A94N09.increment hn hm hv hb (by linarith only [hu']) (Rat.cast_nonneg.mpr ha)
    (by unfold step; linarith only [hc'])
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hp)
    (show 0 ≤ rho t by unfold rho; positivity)
  rw [le_sub_iff_add_le']
  unfold old revised Ideal53.price BE11.base rho
  unfold BE11.base rho at hd
  convert hd using 1 <;> ring

#print axioms local_gain

def slopeArg (i : ℕ) : ℚ := (0.105 - cut i)/(0.105 + cut i)
def lowerLog (x : ℚ) : ℚ :=
  2 * (x + x^3/3 + x^5/5 + x^7/7 + x^9/9 - x^11/(1-x^2))
def weightFloor (i : ℕ) : ℚ := lowerLog (slopeArg i) - 2/10^12
def row (j : ℕ) : ℚ := ∑ i ∈ range 16, inc j i * (weightFloor i * wt j)

private theorem log_grid : ∀ i ∈ range 16,
    cut i ≤ 0.105 ∧ 0 ≤ slopeArg i ∧ slopeArg i < 1 := by decide +kernel

theorem log_mass (hn : threshold ≤ N) {i : ℕ} (hi : i ∈ range 16) :
    (weightFloor i:ℝ) ≤ Z10.mass (band N (cut i)) := by
  obtain ⟨hu,hl,ht⟩ := log_grid i hi
  have ha : 0.01 ≤ (cut i:ℝ) := (by norm_num [ordinary] : 0.01 ≤ ordinary).trans (starts i)
  have hb : (cut i:ℝ) ≤ 0.105 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hu
    push_cast at h
    exact h
  refine le_trans ?_ (BD11.interval_lower hn ha hb (by norm_num))
  have hx := Rat.cast_nonneg (K:=ℝ) |>.mpr hl
  have hy : (slopeArg i:ℝ) < 1 := by exact_mod_cast ht
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le (x:=(slopeArg i:ℝ))
    (by rwa [abs_of_nonneg hx]) 5)).1
  have he : (1+(slopeArg i:ℝ))/(1-(slopeArg i:ℝ)) = 0.105/(cut i:ℝ) := by
    have hc : 0 < (cut i:ℝ) := by linarith
    rw [div_eq_div_iff (by linarith : 1-(slopeArg i:ℝ) ≠ 0) hc.ne']
    unfold slopeArg
    push_cast
    field_simp
    ring
  rw [he,abs_of_nonneg hx] at h
  norm_num [sum_range_succ] at h
  unfold weightFloor lowerLog
  push_cast
  linarith only [h]

def value (N j i : ℕ) := ∑ t ∈ box N j (cut i), (revised N t - old N t)
def mass (N j i : ℕ) := BE11.base N * ∑ t ∈ box N j (cut i), rho t

theorem mass_lower (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11)
    {i : ℕ} (hi : i ∈ range 16) :
    ((weightFloor i * wt j:ℚ):ℝ) * BE11.base N ≤ mass N j i := by
  have h := Rat.cast_nonneg (K:=ℝ) |>.mpr (Article169.A94N09.checked j hj).2.2.2.1
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Rat.cast_mul,mul_comm _ (BE11.base N)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (log_mass hn hi) h).trans (box_mass hn hj (starts i))) hp

theorem band_diff (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11)
    {i : ℕ} (hi : i ∈ range 16) :
    (k j i:ℝ) * (mass N j i - mass N j (i+1)) ≤ value N j i - value N j (i+1) := by
  have hs : box N j (cut (i+1)) ⊆ box N j (cut i) := box_sub hn (next_cut i)
  have h := sum_le_sum (s:=box N j (cut i) \ box N j (cut (i+1))) fun t ht =>
    local_gain hn he hj hi (mem_sdiff.mp ht).1
  rw [← mul_sum,← mul_sum,eq_sub_of_add_eq (sum_sdiff (f:=rho) hs),
    eq_sub_of_add_eq (sum_sdiff (f:=fun t => revised N t - old N t) hs)] at h
  unfold mass value
  rw [← mul_sub]
  exact h

theorem partial_price (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11)
    (i : ℕ) (hi : i < 16) :
    ((∑ r ∈ range (i+1), inc j r * (weightFloor r * wt j) : ℚ):ℝ) * BE11.base N ≤
      value N j 0 - value N j i + (k j i:ℝ) * mass N j i := by
  have hr := mem_range.mpr hi
  have h := mul_le_mul_of_nonneg_left (mass_lower hn he hj hr)
    (Rat.cast_nonneg (K:=ℝ) |>.mpr (grid j hj i hr).1)
  induction i with
  | zero =>
    rw [sum_range_one,Rat.cast_mul,mul_assoc,sub_self,zero_add]
    simpa only [inc,ite_true,sub_zero] using h
  | succ i ih =>
    have hp : i < 16 := by omega
    have ha := ih hp (mem_range.mpr hp)
      (mul_le_mul_of_nonneg_left (mass_lower hn he hj (mem_range.mpr hp))
        (Rat.cast_nonneg (K:=ℝ) |>.mpr (grid j hj i (mem_range.mpr hp)).1))
    rw [sum_range_succ,Rat.cast_add,Rat.cast_mul]
    simp only [inc, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,Rat.cast_sub] at h ha ⊢
    linarith only [ha,h,band_diff hn he hj (mem_range.mpr hp)]

theorem block (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11) :
    (row j:ℝ) * BE11.base N ≤ ∑ t ∈ keys N 0 j, (revised N t - old N t) := by
  have h := partial_price hn he hj 15 (by decide)
  have ht := sum_le_sum (s:=box N j (cut 15)) fun _ ht =>
    local_gain hn he hj (by decide : 15 ∈ range 16) ht
  rw [← mul_sum,← mul_sum] at ht
  change (k j 15:ℝ) * mass N j 15 ≤ value N j 15 at ht
  have hz : box N j (cut 0) = keys N 0 j := by
    rw [show (cut 0:ℝ) = ordinary by norm_num [cut,ordinary],box_zero hn]
  change (row j:ℝ) * BE11.base N ≤ _
  rw [← hz]
  change _ ≤ value N j 0
  change (row j:ℝ) * BE11.base N ≤ _ at h
  linarith only [h,ht]

#print axioms block
private theorem total : 0.00000067442 ≤ ∑ i ∈ range 10, row (i+1) := by decide +kernel
#print axioms total

/-- All sixteen slices of one column are transferred together. -/
theorem column (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11) :
    (Article169.A95N16.price j:ℝ) * baseline N + (row j:ℝ) * BE11.base N ≤
      BQ16.cross N 0 j + 4.902e-12 * H N := by
  have hv := block hn he hj
  rw [sum_sub_distrib] at hv
  have h := A94N09.transfer hn he (fun _ ht => Article169.A94N09.cross_mem hn hj ht)
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  rw [Article169.B76N06.cross_eq (by decide : 0 < 12) (by omega : j < 12) (by omega)]
  have hm : ∑ t ∈ keys N 0 j, revised N t ≤
      ∑ t ∈ keys N 0 j, (actual N t + BG08.loss N (A92N11.rad N) t) := by
    refine sum_le_sum fun t _ => ?_
    refine le_trans ?_ (add_le_add
      (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (A92N11.rad N t)).1 le_rfl)
    rw [BG08.loss,← sub_le_iff_le_add',abs_sub_comm]
    exact le_abs_self _
  rw [sum_add_distrib] at hm
  change _ ≤ (∑ t ∈ keys N 0 j, actual N t) + 4.902e-12 * H N
  linarith only [h,hm,hv,Article169.A95N16.ideal hn he hj]

theorem earned_floor (hn : threshold ≤ N) (he : Even N) :
    0.0000014502577337944944 * scale N < A95N16.earned N := by
  have h := sum_le_sum (s:=range 10) fun i hi =>
    column hn he (j:=i+1) (mem_Ico.mpr ⟨by omega,by have := mem_range.mp hi; omega⟩)
  rw [sum_add_distrib,← sum_mul,← sum_mul,← Rat.cast_sum,← Rat.cast_sum,
    Article169.A95N16.total_price,
    show ((1.2846568490578194:ℚ):ℝ) = 1.2846568490578194 by norm_num,
    sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at h
  have hb : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hc := (Rat.cast_le (K:=ℝ)).mpr total
  rw [show ((0.00000067442:ℚ):ℝ) = 0.00000067442 by norm_num] at hc
  have hd : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hx : 12.9023388 * baseline N = BE11.base N := Article169.Next75A17.base_id N
  unfold A95N16.earned
  linarith only [h,hx,mul_le_mul_of_nonneg_right hc hb,hb,hd,scale_ge hn,P13.hpos (above hn)]
#print axioms column
#print axioms earned_floor
end Mixed

open A94N09 (scale scale_ge)
open A95N16 (earned)
open Best93 (credit reserve)
open B95N09 (extra)
open Reverse92 (score)
open A95N17 (higher)

/-- The mixed counts enter with the opposite sign, with coefficient
six in these units. No other deduction is taken from their old price. -/
theorem net_switch (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) + tailGain N +
      2 * (((wing N Y).card:ℝ) + wingGain N) +
      6 * (((core N Y).card:ℝ) + A92N05.credit N (E90N02.S N)) +
      6 * (A95N20.extra N - earned N) +
      0.0000087015464027669664 * (H N / log N) <
      14.967330423552367043306 * H N := by
  have h := earned_floor hn he
  unfold scale at h
  linarith only [h,switch_total hn he,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76658144672244359449 * H N + reserve N + extra N +
      0.0000014502577337944944 * (H N / log N)) + 2 * H N / 10^107 < score N := by
  unfold score Best93.reserve Best92.reserve B95N09.extra B95N09.recovered A95N17.extra A95N20.gain
  have h := B95N09.anchor hn he
  unfold A92N18.scored at h
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hh : 0 ≤ higher N := by unfold higher; positivity
  linarith only [h,Union92.combined hn,net_switch hn he,hp,div_nonneg hp.le hl,hh]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76658144672244359449 * H N + credit N + extra N +
      0.0000014502577337944944 * (H N / log N) < (D12 N:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((B90N16.spare N).card:ℝ) + ((B90N07.cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,hs,A92N11.chen_cut hn Y,Clip90.split N Y]

/-- Contributions that the constant-only bound can discard. The counted
complements and failed sieve payments are recovered at their own weights. -/
def retained (N : ℕ) :=
  A78N17.plus00 N / 3 + Union92.liftSum N / 36 +
    (recovery N (tailS N) (tailT N) + tailGain N + 2 * wingGain N) / 6 +
    A92N05.credit N (E90N02.S N) + B90N05.paid N Y / 2 + ((B90N16.spare N).card:ℝ)

theorem retained_nn (hn : threshold ≤ N) : 0 ≤ retained N := by
  have hw : 0 ≤ wingGain N := add_nonneg (A92N16.recovery_nn hn _ _) (A93N20.gain_nn _ _)
  have hx : 0 ≤ tailGain N := A93N20.gain_nn _ _
  unfold retained
  linarith only [hw,hx,A78N17.plus_nonneg N,Union92.lift_nn N,A92N16.recovery_nn hn (tailS N) (tailT N),
    A92N05.credit_nn hn (E90N02.S N),B90N05.paid_nn N Y,Nat.cast_nonneg (α:=ℝ) (B90N16.spare N).card]

theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    2.9086e-7 * scale N / 3 + 3.2632265649542584466275 * (H N / log N) +
      retained N < credit N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold retained credit reserve Best93.anchorCredit Best92.reserve
  linarith only [hs,ht,Union92.crowded_le hn,(A93N09.sandwich hn he).1,
    (A95N09.positive_variation hn he).1]

theorem chen_full (hn : threshold ≤ N) (he : Even N) :
    0.76658154367577692782 * H N + extra N + retained N +
      3.26322811216532557445 * (H N / log N) < (D12 N:ℝ) := by
  have h := credit_floor hn he
  unfold scale at h
  linarith only [h,signed hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76658154367577692782 * H N + extra N < (D12 N:ℝ) := by
  linarith only [chen_full hn he,retained_nn hn,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms net_switch
#print axioms signed
#print axioms credit_floor
#print axioms chen_full
#print axioms chen

/- Re-evaluate the two primitive differences at order 72, using the R95
logarithm bounds. Subtract the volume change from the old extra term. -/
namespace Fine
open A88N05 (region partners)
open Move90 (high)
open private Article169.A94N20.eps Article169.A94N20.zeta Article169.A94N20.li
  Article169.A94N20.c Article169.A94N20.primitive Article169.A94N20.volume from A94N20
open private Article169.E90N01.reduction Article169.E90N01.count from E90N01
open private Article169.A95N20.log_two Article169.A95N20.log_top Article169.A95N20.log_c
  Article169.A95N20.wing_lo Article169.A95N20.wing_ratio Article169.A95N20.tail_lo
  Article169.A95N20.tail_ratio from A95N20
private theorem wing_volume :
    (1.00000000000000000000000000000000001:ℝ) *
      (Article169.A94N20.primitive 72 (371/1149) - Article169.A94N20.primitive 72 (100/1149) + 20 * Article169.A94N20.eps) ≤ 0.65989965101282753735682077319391587 := by
  have hd : log (Article169.A94N20.zeta (371/1149)) - log (Article169.A94N20.zeta (100/1149)) ≤ 2 * 0.69314718055994530941723212145817657 + 0.22360359971735872520141465005627047 := by
    rw [← log_div (by norm_num [Article169.A94N20.zeta]) (by norm_num [Article169.A94N20.zeta]),
      show Article169.A94N20.zeta (371/1149) / Article169.A94N20.zeta (100/1149) = 2^2 * (389179/311200) by norm_num [Article169.A94N20.zeta],
      log_mul (by norm_num) (by norm_num),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Article169.A95N20.log_two,Article169.A95N20.wing_ratio]
  have hc : 0 ≤ Article169.A94N20.c := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num [Article169.A94N20.eps])
  have hm := (mul_le_mul_of_nonneg_left hd hc).trans (mul_le_mul_of_nonneg_right
    (show Article169.A94N20.c ≤ 0.74052446157095646301603047261811172 + Article169.A94N20.eps*10 from add_le_add_left Article169.A95N20.log_c _) (by norm_num))
  have ha : log (1-(100/1149))^2 ≤ (-0.09105466945245850630040749911553223:ℝ)^2 := by
    rw [show (1-(100/1149):ℝ) = 1049/1149 by norm_num]
    have hl := Real.log_nonpos (by norm_num : (0:ℝ) ≤ 1049/1149) (by norm_num)
    linarith only [mul_nonneg (sub_nonneg.mpr Article169.A95N20.wing_lo)
      (show 0 ≤ -(-0.09105466945245850630040749911553223:ℝ) - log (1049/1149) by linarith only [hl])]
  have hb : (-0.38992075367036407912244741898464673:ℝ)^2 ≤ log (1-371/1149)^2 := by
    rw [show (1-371/1149:ℝ) = 778/1149 by norm_num]
    linarith only [mul_nonneg (sub_nonneg.mpr Article169.A95N20.log_top)
      (show 0 ≤ -(-0.38992075367036407912244741898464673:ℝ) - log (778/1149) by linarith only [Article169.A95N20.log_top])]
  have hv : Article169.A94N20.li 72 (371/1149) + Article169.A94N20.li 72 (Article169.A94N20.zeta (371/1149)) -
      Article169.A94N20.li 72 (100/1149) - Article169.A94N20.li 72 (Article169.A94N20.zeta (100/1149)) ≥ 0.460395548963473156283814931241501016 := by
    norm_num [Article169.A94N20.li,Article169.A94N20.zeta,sum_range_succ]
  unfold Article169.A94N20.primitive Article169.A94N20.eps
  unfold Article169.A94N20.eps at hm
  linarith only [ha,hb,hm,hv]

private theorem tail_volume :
    (1.00000000000000000000000000000000001:ℝ) *
      (Article169.A94N20.primitive 72 (371/1149) - Article169.A94N20.primitive 72 (21/200) + 20 * Article169.A94N20.eps) ≤ 0.53785587424571003771450465905371016 := by
  have hd : log (Article169.A94N20.zeta (371/1149)) - log (Article169.A94N20.zeta (21/200)) ≤ 2 * 0.69314718055994530941723212145817657 + 0.01604454542648491782671173412123189 := by
    rw [← log_div (by norm_num [Article169.A94N20.zeta]) (by norm_num [Article169.A94N20.zeta]),
      show Article169.A94N20.zeta (371/1149) / Article169.A94N20.zeta (21/200) = 2^2 * (9487/9336) by norm_num [Article169.A94N20.zeta],
      log_mul (by norm_num) (by norm_num),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Article169.A95N20.log_two,Article169.A95N20.tail_ratio]
  have hc : 0 ≤ Article169.A94N20.c := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num [Article169.A94N20.eps])
  have hm := (mul_le_mul_of_nonneg_left hd hc).trans (mul_le_mul_of_nonneg_right
    (show Article169.A94N20.c ≤ 0.74052446157095646301603047261811172 + Article169.A94N20.eps*10 from add_le_add_left Article169.A95N20.log_c _) (by norm_num))
  have ha : log (1-(21/200))^2 ≤ (-0.11093156070728168127541060080550281:ℝ)^2 := by
    rw [show (1-(21/200):ℝ) = 179/200 by norm_num]
    have hl := Real.log_nonpos (by norm_num : (0:ℝ) ≤ 179/200) (by norm_num)
    linarith only [mul_nonneg (sub_nonneg.mpr Article169.A95N20.tail_lo)
      (show 0 ≤ -(-0.11093156070728168127541060080550281:ℝ) - log (179/200) by linarith only [hl])]
  have hb : (-0.38992075367036407912244741898464673:ℝ)^2 ≤ log (1-371/1149)^2 := by
    rw [show (1-371/1149:ℝ) = 778/1149 by norm_num]
    linarith only [mul_nonneg (sub_nonneg.mpr Article169.A95N20.log_top)
      (show 0 ≤ -(-0.38992075367036407912244741898464673:ℝ) - log (778/1149) by linarith only [Article169.A95N20.log_top])]
  have hv : Article169.A94N20.li 72 (371/1149) + Article169.A94N20.li 72 (Article169.A94N20.zeta (371/1149)) -
      Article169.A94N20.li 72 (21/200) - Article169.A94N20.li 72 (Article169.A94N20.zeta (21/200)) ≥ 0.430744197973592829379742198112226163 := by
    norm_num [Article169.A94N20.li,Article169.A94N20.zeta,sum_range_succ]
  unfold Article169.A94N20.primitive Article169.A94N20.eps
  unfold Article169.A94N20.eps at hm
  linarith only [ha,hb,hm,hv]

#print axioms wing_volume
#print axioms tail_volume

def wingPrice : ℝ := 0.65989965101282753735682077319391587
def tailPrice : ℝ := 0.53785587424571003771450465905371016

theorem wing_grid (hn : threshold ≤ N) :
    ((region (E90N01.S N) (high N) N).card:ℝ) ≤ wingPrice * ((N:ℝ)/log N) :=
  (Article169.E90N01.reduction N).trans
    (Article169.A94N20.volume hn (by norm_num) (by norm_num) 72 wingPrice wing_volume)

theorem tail_grid (hn : threshold ≤ N) :
    ((region (tailS N) (high N) N).card:ℝ) ≤ tailPrice * ((N:ℝ)/log N) := by
  have heq : (region (tailS N) (high N) N).card =
      ∑ m ∈ tailS N, (partners (high N) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ tailS N, Article169.E90N01.count N m) ≤ _
  refine (sum_image_le_of_nonneg (f := Article169.E90N01.count N)
    (fun _ _ ↦ Nat.cast_nonneg _)).trans ?_
  rw [sum_sigma]
  have h := Article169.A94N20.volume hn (a:=21/200) (by norm_num) (by norm_num) 72 tailPrice tail_volume
  rw [show (21:ℝ)/200 = 0.105 by norm_num] at h
  exact h

#print axioms wing_grid
#print axioms tail_grid


def cost (N : ℕ) :=
  (saved N (tailS N) tailPrice + 2 * saved N (E90N01.S N) wingPrice) / 6 +
    saved N (E90N02.S N) coreVol + coreGain N

theorem reprice (N : ℕ) :
    A95N20.extra N = cost N + ((tailVol-tailPrice + 2*(wingVol-wingPrice))/6) * coeff * H N := by
  unfold A95N20.extra cost saved
  ring

theorem cost_floor (hn : threshold ≤ N) (he : Even N) :
    0.31181956510622437103485290090786144740622 * densitySave N + coreGain N ≤ cost N := by
  have h1 := A94N20.saved_lower hn he (tail_grid hn)
  have h2 := A94N20.saved_lower hn he (wing_grid hn)
  have h3 := A94N20.saved_lower hn he (A94N20.core_grid hn)
  unfold cost
  unfold wingPrice tailPrice coreVol at *
  linarith only [h1,h2,h3,A94N20.densitySave_nn hn he]

theorem switch_total (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) + tailGain N +
      2 * (((wing N Y).card:ℝ) + wingGain N) +
      6 * (((core N Y).card:ℝ) + A92N05.credit N (E90N02.S N)) + 6 * cost N <
      14.967339125098769810271632808581300342724 * H N := by
  have h := A96N20.switch_total hn he
  rw [reprice] at h
  unfold tailVol tailPrice wingVol wingPrice coeff massCap excCap at h
  linarith only [h,P13.hpos (above hn)]

theorem switch_density (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) + tailGain N +
      2 * (((wing N Y).card:ℝ) + wingGain N) +
      6 * (((core N Y).card:ℝ) + A92N05.credit N (E90N02.S N) + coreGain N) +
      1.87091739063734622620911740544716868443732 * densitySave N <
      14.967339125098769810271632808581300342724 * H N := by
  linarith only [switch_total hn he,cost_floor hn he]

#print axioms reprice
#print axioms cost_floor
#print axioms switch_total
#print axioms switch_density
end Fine

theorem chen_density (hn : threshold ≤ N) (he : Even N) :
    0.76658154367577692782 * H N + A95N17.extra N + B95N09.recovered N +
      retained N + 3.2632459481882621223575 * (H N / log N) +
      0.31181956510622437103485290090786144740622 * densitySave N + coreGain N <
      (D12 N:ℝ) := by
  have h := chen_full hn he
  rw [extra,A95N20.gain,Fine.reprice] at h
  unfold tailVol Fine.tailPrice wingVol Fine.wingPrice coeff massCap excCap at h
  linarith only [h,Fine.cost_floor hn he,P13.hpos (above hn)]

open B95N09 (badCredit stripBonus)
theorem far_margin (hn : threshold ≤ N) (he : Even N) :
    ((A95N02.far N).card:ℝ) + B95N09.refund N + extra N <
      2.086840865009592369877 * H N + (D b170 N:ℝ) := by
  have hc := chen hn he
  rw [P01.split b170,Nat.cast_add] at hc
  linarith only [hc,B95N09.two_price hn he,P13.hpos (above hn)]

theorem bad_split (hn : threshold ≤ N) (he : Even N) :
    ((A95N07.bad N).card:ℝ) + badCredit N + stripBonus N / 2 + retained N +
      3.26322811216532557445 * (H N / log N) <
      2.086840865009592369877 * H N + (D b170 N:ℝ) := by
  have hc := chen_full hn he
  rw [P01.split b170,Nat.cast_add] at hc
  unfold badCredit A95N07.reserve B95N09.residual
  linarith only [hc,B95N09.exchange hn,A95N07.tiny_loss hn,A95N02.account hn,
    A93N10.bad_exact hn,(A93N10.defect_bounds hn).2,B95N09.mass_split hn he,P13.hpos (above hn)]

#print axioms chen_density
#print axioms far_margin
#print axioms bad_split

theorem log_cut :
    log ((1-0.4760627472352488158733041)/0.4760627472352488158733041) ≤
      0.0958222630522221156498607 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*0.4760627472352488158733041) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem log_pos_cut :
    log ((1-0.4760626400047708644733916)/0.4760626400047708644733916) ≤
      0.0958226929594721154151793 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*0.4760626400047708644733916) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    (0.000003439258 + 1.087e-18) * H N + extra N +
      A90N09.refund N 0.4760627472352488158733041 / 2 < (D 0.908625498040319512 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.908625498040319512,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.908625498040319512)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,hu,P13.hpos (above hn)]

theorem count_pos (hn : threshold ≤ N) (he : Even N) :
    2.965e-18 * H N < (D 0.908625107415714336 N:ℝ) := by
  have h : 0.76658154367577692782 * H N < (D12 N:ℝ) := by
    linarith only [chen hn he,B95N09.extra_nn hn he]
  rw [P01.split 0.908625107415714336,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.908625107415714336)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_pos_cut
  linarith only [h,hu,P13.hpos (above hn),A90N09.refund_nn hn 0.4760626400047708644733916]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.908625498040319512 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,B95N09.extra_nn hn he,P13.hpos (above hn),
    A90N09.refund_nn hn 0.4760627472352488158733041]

theorem integer_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (Integer91.count 908625498040319512 1000000000000000000 N:ℝ) := by
  rw [← Integer91.count_eq (by decide : 0 < 1000000000000000000),
    show ((908625498040319512:ℕ):ℝ)/((1000000000000000000:ℕ):ℝ) = 0.908625498040319512 by norm_num]
  exact explicit_count N he hn

theorem one_plus_1p908625498040319512 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.908625498040319512 N := by
  have h := explicit_count N he hn
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h] at h
  exact Chen89.standard hn (by norm_num) h

theorem one_plus_1p908625107415714336 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.908625107415714336 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count_pos hn he)

#print axioms explicit_count
#print axioms integer_count
#print axioms one_plus_1p908625498040319512
#print axioms one_plus_1p908625107415714336
end Article169.A96N20
