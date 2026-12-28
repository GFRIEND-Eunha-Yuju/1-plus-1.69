import Square94

/-! Tighter outward rounding for the two dilogarithm switches.
The volume saving is extracted from A94N20.extra, not added to it.
The complementary Euler factor is kept in the box and shell transfers. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
open scoped Classical
namespace Article169.A95N20
open Finset Real
open A88N05 (region partners)
open Move90 (high)
open B90N16 (tailS)
open Tail90 (tailT)
open A90N18 (Y wing core)
open A92N16 (recovery)
open A93N20 (tailGain wingGain)
open A94N20 (coeff massCap excCap saved coreVol coreGain densitySave)
open private Article169.A94N20.eps Article169.A94N20.zeta Article169.A94N20.li
  Article169.A94N20.c Article169.A94N20.primitive Article169.A94N20.volume from A94N20
open private Article169.E90N01.reduction Article169.E90N01.count from E90N01
variable {N : ℕ}

private lemma log_two : log (2/1) ≤ 0.69314718055994530941723212145817657 := by
  have h := Real.sum_range_sub_log_div_le (x := 1/3) (by norm_num) 44
  rw [show (1+(1/3:ℝ))/(1-(1/3:ℝ)) = 2/1 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).2]

private lemma log_top : log (778/1149) ≤ -0.38992075367036407912244741898464673 := by
  have h := Real.sum_range_sub_log_div_le (x := -371/1927) (by norm_num) 34
  rw [show (1+(-371/1927:ℝ))/(1-(-371/1927:ℝ)) = 778/1149 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).2]

private lemma log_c : log (778/371) ≤ 0.74052446157095646301603047261811172 := by
  have h := Real.sum_range_sub_log_div_le (x := 407/1149) (by norm_num) 46
  rw [show (1+(407/1149:ℝ))/(1-(407/1149:ℝ)) = 778/371 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).2]

private lemma wing_lo : -0.09105466945245850630040749911553223 ≤ log (1049/1149) := by
  have h := Real.sum_range_sub_log_div_le (x := -50/1099) (by norm_num) 25
  rw [show (1+(-50/1099:ℝ))/(1-(-50/1099:ℝ)) = 1049/1149 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).1]

private lemma wing_ratio : log (389179/311200) ≤ 0.22360359971735872520141465005627047 := by
  have h := Real.sum_range_sub_log_div_le (x := 77979/700379) (by norm_num) 29
  rw [show (1+(77979/700379:ℝ))/(1-(77979/700379:ℝ)) = 389179/311200 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).2]

private theorem wing_volume :
    (1.00000000000000000000000000000000001:ℝ) *
      (Article169.A94N20.primitive 60 (371/1149) - Article169.A94N20.primitive 60 (100/1149) + 20 * Article169.A94N20.eps) ≤ 0.65989965101282753735682077319392 := by
  have hd : log (Article169.A94N20.zeta (371/1149)) - log (Article169.A94N20.zeta (100/1149)) ≤ 2 * 0.69314718055994530941723212145817657 + 0.22360359971735872520141465005627047 := by
    rw [← log_div (by norm_num [Article169.A94N20.zeta]) (by norm_num [Article169.A94N20.zeta]),
      show Article169.A94N20.zeta (371/1149) / Article169.A94N20.zeta (100/1149) = 2^2 * (389179/311200) by norm_num [Article169.A94N20.zeta],
      log_mul (by norm_num) (by norm_num),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two,wing_ratio]
  have hc : 0 ≤ Article169.A94N20.c := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num [Article169.A94N20.eps])
  have hm := (mul_le_mul_of_nonneg_left hd hc).trans (mul_le_mul_of_nonneg_right
    (show Article169.A94N20.c ≤ 0.74052446157095646301603047261811172 + Article169.A94N20.eps*10 from add_le_add_left log_c _) (by norm_num))
  have ha : log (1-(100/1149))^2 ≤ (-0.09105466945245850630040749911553223:ℝ)^2 := by
    rw [show (1-(100/1149):ℝ) = 1049/1149 by norm_num]
    have hl := Real.log_nonpos (by norm_num : (0:ℝ) ≤ 1049/1149) (by norm_num)
    linarith only [mul_nonneg (sub_nonneg.mpr wing_lo)
      (show 0 ≤ -(-0.09105466945245850630040749911553223:ℝ) - log (1049/1149) by linarith only [hl])]
  have hb : (-0.38992075367036407912244741898464673:ℝ)^2 ≤ log (1-371/1149)^2 := by
    rw [show (1-371/1149:ℝ) = 778/1149 by norm_num]
    linarith only [mul_nonneg (sub_nonneg.mpr log_top)
      (show 0 ≤ -(-0.38992075367036407912244741898464673:ℝ) - log (778/1149) by linarith only [log_top])]
  have hv : Article169.A94N20.li 60 (371/1149) + Article169.A94N20.li 60 (Article169.A94N20.zeta (371/1149)) -
      Article169.A94N20.li 60 (100/1149) - Article169.A94N20.li 60 (Article169.A94N20.zeta (100/1149)) ≥ 0.46039554896347315628381493124150057 := by
    norm_num [Article169.A94N20.li,Article169.A94N20.zeta,sum_range_succ]
  unfold Article169.A94N20.primitive Article169.A94N20.eps
  unfold Article169.A94N20.eps at hm
  linarith only [ha,hb,hm,hv]

private lemma tail_lo : -0.11093156070728168127541060080550281 ≤ log (179/200) := by
  have h := Real.sum_range_sub_log_div_le (x := -21/379) (by norm_num) 25
  rw [show (1+(-21/379:ℝ))/(1-(-21/379:ℝ)) = 179/200 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).1]

private lemma tail_ratio : log (9487/9336) ≤ 0.01604454542648491782671173412123189 := by
  have h := Real.sum_range_sub_log_div_le (x := 151/18823) (by norm_num) 24
  rw [show (1+(151/18823:ℝ))/(1-(151/18823:ℝ)) = 9487/9336 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).2]

private theorem tail_volume :
    (1.00000000000000000000000000000000001:ℝ) *
      (Article169.A94N20.primitive 60 (371/1149) - Article169.A94N20.primitive 60 (21/200) + 20 * Article169.A94N20.eps) ≤ 0.53785587424571003771450465905372 := by
  have hd : log (Article169.A94N20.zeta (371/1149)) - log (Article169.A94N20.zeta (21/200)) ≤ 2 * 0.69314718055994530941723212145817657 + 0.01604454542648491782671173412123189 := by
    rw [← log_div (by norm_num [Article169.A94N20.zeta]) (by norm_num [Article169.A94N20.zeta]),
      show Article169.A94N20.zeta (371/1149) / Article169.A94N20.zeta (21/200) = 2^2 * (9487/9336) by norm_num [Article169.A94N20.zeta],
      log_mul (by norm_num) (by norm_num),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two,tail_ratio]
  have hc : 0 ≤ Article169.A94N20.c := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num [Article169.A94N20.eps])
  have hm := (mul_le_mul_of_nonneg_left hd hc).trans (mul_le_mul_of_nonneg_right
    (show Article169.A94N20.c ≤ 0.74052446157095646301603047261811172 + Article169.A94N20.eps*10 from add_le_add_left log_c _) (by norm_num))
  have ha : log (1-(21/200))^2 ≤ (-0.11093156070728168127541060080550281:ℝ)^2 := by
    rw [show (1-(21/200):ℝ) = 179/200 by norm_num]
    have hl := Real.log_nonpos (by norm_num : (0:ℝ) ≤ 179/200) (by norm_num)
    linarith only [mul_nonneg (sub_nonneg.mpr tail_lo)
      (show 0 ≤ -(-0.11093156070728168127541060080550281:ℝ) - log (179/200) by linarith only [hl])]
  have hb : (-0.38992075367036407912244741898464673:ℝ)^2 ≤ log (1-371/1149)^2 := by
    rw [show (1-371/1149:ℝ) = 778/1149 by norm_num]
    linarith only [mul_nonneg (sub_nonneg.mpr log_top)
      (show 0 ≤ -(-0.38992075367036407912244741898464673:ℝ) - log (778/1149) by linarith only [log_top])]
  have hv : Article169.A94N20.li 60 (371/1149) + Article169.A94N20.li 60 (Article169.A94N20.zeta (371/1149)) -
      Article169.A94N20.li 60 (21/200) - Article169.A94N20.li 60 (Article169.A94N20.zeta (21/200)) ≥ 0.43074419797359282937974219811222572 := by
    norm_num [Article169.A94N20.li,Article169.A94N20.zeta,sum_range_succ]
  unfold Article169.A94N20.primitive Article169.A94N20.eps
  unfold Article169.A94N20.eps at hm
  linarith only [ha,hb,hm,hv]

#print axioms wing_volume
#print axioms tail_volume

def wingVol : ℝ := 0.65989965101282753735682077319392
def tailVol : ℝ := 0.53785587424571003771450465905372

theorem wing_grid (hn : threshold ≤ N) :
    ((region (E90N01.S N) (high N) N).card:ℝ) ≤ wingVol * ((N:ℝ)/log N) :=
  (Article169.E90N01.reduction N).trans
    (Article169.A94N20.volume hn (by norm_num) (by norm_num) 60 wingVol wing_volume)

theorem tail_grid (hn : threshold ≤ N) :
    ((region (tailS N) (high N) N).card:ℝ) ≤ tailVol * ((N:ℝ)/log N) := by
  have heq : (region (tailS N) (high N) N).card =
      ∑ m ∈ tailS N, (partners (high N) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ tailS N, Article169.E90N01.count N m) ≤ _
  refine (sum_image_le_of_nonneg (f := Article169.E90N01.count N)
    (fun _ _ ↦ Nat.cast_nonneg _)).trans ?_
  rw [sum_sigma]
  have h := Article169.A94N20.volume hn (a:=21/200) (by norm_num) (by norm_num) 60 tailVol tail_volume
  rw [show (21:ℝ)/200 = 0.105 by norm_num] at h
  exact h

#print axioms wing_grid
#print axioms tail_grid


/-- The R94 compensation depends on the old volume. Re-evaluate
it at the smaller volumes before using the new constant. -/
def extra (N : ℕ) :=
  (saved N (tailS N) tailVol + 2 * saved N (E90N01.S N) wingVol) / 6 +
    saved N (E90N02.S N) coreVol + coreGain N

theorem reprice (N : ℕ) :
    A94N20.extra N = extra N + ((A94N20.tailVol - tailVol + 2 * (A94N20.wingVol - wingVol)) / 6) * coeff * H N := by
  unfold A94N20.extra extra saved A94N20.tailVol tailVol A94N20.wingVol wingVol
  ring

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N := by
  have h1 := A94N20.saved_lower hn he (tail_grid hn)
  have h2 := A94N20.saved_lower hn he (wing_grid hn)
  have h3 := A94N20.saved_lower hn he (A94N20.core_grid hn)
  unfold extra
  unfold wingVol tailVol coreVol at *
  linarith only [h1,h2,h3,A94N20.coreGain_nn hn,A94N20.densitySave_nn hn he]

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) + tailGain N +
      saved N (tailS N) tailVol ≤ (coeff * tailVol + 5/10^100) * H N :=
  A94N20.paid_cap hn he (Best91.tail_embedding hn)

theorem wing_signed (hn : threshold ≤ N) (he : Even N) :
    ((wing N Y).card:ℝ) + wingGain N + saved N (E90N01.S N) wingVol ≤
      (coeff * wingVol + 5/10^100) * H N := by
  rw [A93N20.wingGain,← add_assoc]
  exact A94N20.paid_cap hn he (A92N05.wing_sub hn)

theorem switch_total (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) + tailGain N +
      2 * (((wing N Y).card:ℝ) + wingGain N) +
      6 * (((core N Y).card:ℝ) + A92N05.credit N (E90N02.S N)) + 6 * extra N <
      14.967339125098769810271632808581445143 * H N := by
  have hw := wing_signed hn he
  have hc := A94N20.core_credit hn he
  have ht := tail_bound hn he
  unfold extra
  unfold coeff massCap excCap wingVol coreVol tailVol at *
  linarith only [hw,hc,ht,P13.hpos (above hn)]

#print axioms switch_total

open Reverse92 (score)
open B90N05 (paid)
open B90N07 (cleanTwo)


open Best93 (reserve credit)
open B90N16 (spare)

def gain (N : ℕ) := 0.0000101392079365479075 * (H N / log N) + extra N

theorem gain_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ gain N :=
  add_nonneg (mul_nonneg (by norm_num)
    (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N))) (extra_nn hn he)

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.7665631404823727151008389763475369206 * H N + reserve N + gain N) + 2 * H N / 10^107 < score N := by
  unfold score Best93.reserve Best92.reserve gain
  have h := Best94.anchor hn he
  unfold A92N18.scored at h
  have hp := P13.hpos (above hn)
  linarith only [h,Union92.combined hn,A94N15.short_bound hn he,B90N08.cross_lower hn he,
    switch_total hn he,Quartic93.fourth hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.7665631404823727151008389763475369206 * H N + reserve N + gain N + paid N Y / 2 < ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.7665631404823727151008389763475369206 * H N + credit N + gain N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,clean hn he]


/- Extract the diagonal once from the existing credit. The term plus00
is in Best92.reserve and offsets the loss in the sandwich. -/
section Diagonal
open Sift Charge55 Duo55 GoldbachBelowTwo.Sieve
open A94N09 (diagonal scale actual old lift step envelope rho scale_ge)
open private Article169.A94N09.diag_mem from A94N09
open private Article169.BQ16.diag_eq from Route60.Q16
theorem diag_lift (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ diagonal N, old N t) + 2.35258529993635e-7 * scale N < BQ16.diag N 0 := by
  have hp := P13.hpos (above hn)
  have hb := A93N16.base_two hn he
  change 12.902338932367021202558811075889 * scale N < BE11.base N at hb
  have ht := lift (k:=1.0353089717781035e-6) hn he (fun _ ht => Article169.A94N09.diag_mem hn ht)
    (by norm_num) (by norm_num) (by norm_num [step,envelope,min_def])
  have hm : 0.01761229716056047 ≤ ∑ t ∈ diagonal N, rho t := R66A08.pair_mass hn
  have hc : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hx : (∑ t ∈ diagonal N, actual N t) = BQ16.diag N 0 :=
    (Article169.BQ16.diag_eq N (by decide : 0 < 3)).symm
  linarith only [ht,mul_le_mul_of_nonneg_left hm hc,hx,hb,hp,scale_ge hn]

theorem positive_variation (hn : threshold ≤ N) (he : Even N) :
    2.35258529993635e-7 * scale N < A93N09.actualPlus N := by
  have hx : (∑ t ∈ diagonal N, actual N t) = BQ16.diag N 0 :=
    (Article169.BQ16.diag_eq N (by decide : 0 < 3)).symm
  have hv : BQ16.diag N 0 - (∑ t ∈ diagonal N, old N t) ≤ A93N09.actualPlus N := by
    rw [← hx,← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_right _ _
  linarith only [hv,diag_lift hn he]

theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    2.35258529993635e-7 * scale N / 3 + A78N17.plus00 N / 3 < credit N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ wingGain N := add_nonneg (A92N16.recovery_nn hn _ _) (A93N20.gain_nn _ _)
  have hx : 0 ≤ tailGain N := A93N20.gain_nn _ _
  unfold credit reserve Best93.anchorCredit Best92.reserve
  linarith only [hs,ht,hw,hx,Union92.lift_nn N,A92N16.recovery_nn hn (tailS N) (tailT N),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),Union92.crowded_le hn,
    A92N05.credit_nn hn (E90N02.S N),B90N05.paid_nn N Y,Nat.cast_nonneg (α:=ℝ) (spare N).card,
    (A93N09.sandwich hn he).1,positive_variation hn he]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.7665632189018827129791723 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,gain_nn hn he,credit_floor hn he,
    scale_ge hn,A78N17.plus_nonneg N,P13.hpos (above hn)]
end Diagonal

#print axioms reprice
#print axioms extra_nn
#print axioms lower
#print axioms signed
#print axioms credit_floor
#print axioms chen

/-- Repricing has removed precisely the old area allowance. The remaining
increase in the signed bound can be compared with Best94 directly. -/
theorem signed94 (hn : threshold ≤ N) (he : Even N) :
    0.7665631404823727151008379 * H N + credit N + Best94.gain N +
      9.365479075e-13 * (H N / log N) < (D12 N:ℝ) := by
  have h := signed hn he
  unfold gain at h
  rw [Best94.gain,reprice]
  unfold coeff massCap excCap A94N20.tailVol A94N20.wingVol tailVol wingVol
  linarith only [h,P13.hpos (above hn)]

open Close86 (gap)
open A90N09.Coupled (pairWave)

theorem wave (hn : threshold ≤ N) (he : Even N) :
    Best94.waveLimit N + 8.67e-20 * H N + 7.49238326e-12 * (H N / log N) +
      A94N20.boxVol * densitySave N < pairWave N 4 + 8 * gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  have hb := A94N20.box_price hn he
  unfold Best94.waveLimit Best94.increase Close93.fourth gap
  unfold massCap A94N20.boxVol at *
  linarith only [hr,signed94 hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.unused_le hn,A94N08.bonus_le hn he,
    (abs_le.mp (A93N19.exact_total hn he)).2,hb,P13.hpos (above hn)]

#print axioms signed94
#print axioms wave

/- On the b170 side the wide rectangle is ordered. The shell is counted
in both orientations, and only its ratio-compatible part is needed. -/
namespace High
open Annulus94 (pay support small tall outer_sub upper_approx test_bounds epsilon)
open A93N11 (outer mid strip shell nested)
open A94N19 (tight screened)
open A90N09.Joint (mass)
open C86N05 (rem)
open Composite94 (wide)
open Ceiling94 (short gross refund)
open Distinct94 (composites)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

def shellGross (N : ℕ) := ∑ x ∈ shell N, pay N true x
def shellRefund (N : ℕ) := shellGross N - ((short N).card:ℝ)

theorem shellRefund_floor (hn : threshold ≤ N) :
    ((tight N \ short N).card:ℝ) ≤ shellRefund N := by
  have hs : short N ⊆ tight N := filter_subset _ _
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),shellRefund]
  refine sub_le_sub ?_ le_rfl
  unfold shellGross tight
  rw [← sum_boole]
  refine sum_le_sum fun x hx ↦ le_trans ?_ (test_bounds hn (mem_sdiff.mp hx).1).2
  by_cases h : screened N x
  · rw [ite_eq_left h]
    exact le_of_eq (by symm; simp [B90N03.test,siftInd]; exact h.2.2)
  rw [ite_eq_right h]
  exact B90N03.test_nn N x

theorem doubled (N : ℕ) :
    2 * ((short N).image (rem N)).card ≤ (short N).card := by
  let f (x : ℕ × ℕ) := (rem N x,decide (x.1 < x.2))
  have hs : ((short N).image (rem N)) ×ˢ (univ : Finset Bool) ⊆ (short N).image f := by
    rintro ⟨m,b⟩ h
    obtain ⟨x,hx,e⟩ := mem_image.mp (mem_product.mp h).1
    change rem N x = m at e
    subst m
    obtain ⟨ht,hfit⟩ := mem_filter.mp hx
    have hu := (mem_sdiff.mp (mem_filter.mp ht).1).1
    obtain ⟨hr,hq,hp⟩ := A94N10.data hu
    have hoff : x.1 ≠ x.2 := by
      intro e
      apply P01.disjoint b170 (N - rem N x)
      refine ⟨Or.inr hfit,x.1,x.2,hr,hq,e.le,Nat.sub_sub_self hp,?_⟩
      rw [e]
      exact rpow_lt_self_of_one_lt (by exact_mod_cast hq.one_lt) (by norm_num [b170])
    by_cases hb : decide (x.1 < x.2) = b
    · exact mem_image.mpr ⟨x,hx,Prod.ext rfl hb⟩
    have hf : x.swap ∈ short N := mem_filter.mpr ⟨Ceiling94.flip ht,by
      rw [A94N10.rem_flip]; exact hfit⟩
    refine mem_image.mpr ⟨x.swap,hf,Prod.ext (A94N10.rem_flip _ _) ?_⟩
    change decide (x.2 < x.1) = b
    cases b <;> simp at hb ⊢ <;> omega
  have h := (card_le_card hs).trans card_image_le
  rwa [card_product,show (univ : Finset Bool).card = 2 by decide,Nat.mul_comm] at h

theorem shell_price (hn : threshold ≤ N) (he : Even N) :
    shellGross N ≤ (mass N + epsilon N) * (shell N).card + 2 * (H N / 10^241) := by
  have h₁ := (abs_le.mp (upper_approx hn he (S:=strip N) (T:=outer N)
    (sdiff_subset.trans (outer_sub hn)) (outer_sub hn) (A88N05.band_above hn (by norm_num)))).2
  have h₂ := (abs_le.mp (upper_approx hn he (S:=mid N) (T:=strip N)
    ((nested hn).trans (outer_sub hn)) (sdiff_subset.trans (outer_sub hn))
    (A93N11.band_strip hn))).2
  obtain ⟨hs,hd⟩ := A93N11.split_shell hn
  unfold shellGross
  rw [A94N19.shell_sum hn,hs,card_union_of_disjoint hd,Nat.cast_add]
  linarith only [h₁,h₂]

theorem wide_price (hn : threshold ≤ N) (he : Even N) :
    gross N ≤ (mass N + epsilon N) * (Extent94.box N).card + H N / 10^241 := by
  have ha := (abs_le.mp (upper_approx (S:=small N) (T:=tall N) hn he (filter_subset _ _)
    ((Cover94.tall_sub hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num)))).2
  unfold gross Extent94.box
  linarith only [ha]

theorem price (hn : threshold ≤ N) (he : Even N) {v t : ℝ}
    (hv : t ≤ v * ((N:ℝ) / log N)) :
    (mass N + epsilon N) * t + v * densitySave N ≤ coeff * v * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hm : 0 ≤ mass N := by
    rw [A93N19.decompose hn]
    exact add_nonneg (le_trans (by positivity) (A93N19.base hn he)) (A93N19.extra_nn hn he)
  refine (add_le_add (mul_le_mul_of_nonneg_left hv (show 0 ≤ mass N + epsilon N by
    unfold epsilon; positivity)) le_rfl).trans_eq ?_
  unfold epsilon densitySave coeff excCap H
  ring

theorem shell_cap (hn : threshold ≤ N) (he : Even N) :
    ((short N).card:ℝ) + shellRefund N + 0.00011571492796754957585811 * densitySave N <
      0.000925719423740396606901909 * H N := by
  have h := price hn he (Shell93.volume hn).2
  unfold coeff massCap excCap at h
  unfold shellRefund
  linarith only [h,shell_price hn he,P13.hpos (above hn)]

theorem wide_cap (hn : threshold ≤ N) (he : Even N) :
    ((wide N).card:ℝ) + refund N + 1.252702253884378214648 * densitySave N <
      10.021618031075025717584865 * H N := by
  have h := price hn he (Ceiling94.volume hn)
  unfold coeff massCap excCap at h
  unfold refund
  linarith only [h,wide_price hn he,P13.hpos (above hn)]

def bonus (N : ℕ) := shellRefund N / 2 + 1.252760111348361989435929055 * densitySave N

theorem bonus_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ bonus N := by
  have h := (Nat.cast_nonneg _).trans (shellRefund_floor hn)
  unfold bonus
  linarith only [h,A94N20.densitySave_nn hn he]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((composites N).card:ℝ) + refund N + bonus N < 10.022080890786895915888316 * H N := by
  have h := (card_le_card (Ceiling94.cover N)).trans (card_union_le _ _)
  have hw : ((wide N).image (rem N)).card ≤ (wide N).card := card_image_le
  have hd := doubled N
  have ha : 2 * (composites N).card ≤ 2 * (wide N).card + (short N).card := by omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ha
  push_cast at hc
  have h1 := price hn he (Ceiling94.volume hn)
  have h2 := price hn he (Shell93.volume hn).2
  unfold coeff massCap excCap at h1 h2
  unfold bonus refund shellRefund
  linarith only [hc,h1,h2,wide_price hn he,shell_price hn he,P13.hpos (above hn)]

theorem parts (hn : threshold ≤ N) (he : Even N) :
    (∑ k ∈ Icc 2 6, ((Square94.part N k).card:ℝ)) + refund N + bonus N <
      10.022080890786895915888316 * H N := by
  rw [← Square94.pieces hn]
  exact lt_of_le_of_lt (add_le_add (add_le_add
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) le_rfl) le_rfl) (upper hn he)

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + Composite94.credit N / 2 + refund N + bonus N -
      3.075307217252257029738516 * H N < (D b170 N:ℝ) := by
  have h := Square94.margin hn he
  unfold Square94.limit at h
  have hu := parts hn he
  rw [← Square94.pieces hn] at hu
  linarith only [h,hu]

#print axioms shellRefund_floor
#print axioms doubled
#print axioms shell_price
#print axioms wide_price
#print axioms shell_cap
#print axioms wide_cap
#print axioms bonus_nn
#print axioms upper
#print axioms parts
#print axioms margin
end High
end Article169.A95N20
