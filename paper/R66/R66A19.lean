import Bridge65
import Finish64
import Route57.G07
import Route60.Q17
import Route57.G19

/-! Rank three only. At most two factors are below label 16. We bound the
residual there by a function of the counts of labels 0,1,2 and the high
sieve indicator. Two integer majorants use different sets of moments. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.R66A19
open Finset Tables Angle Pricing Filter Charge55 Sift
open private Article169.BG12.words Article169.BG12.mem_words Article169.BG12.high_of_all
  Article169.BG12.fast from Route57.G12
open private Article169.BP12.envelope from Route59.P12
open private Article169.BN16.length_le from Route58.N16
open private Article169.BQ13.hits_three from Route60.Q13
open private Article169.BQ12.incl from Route60.Q12
variable {N q : ℕ}

/-- The three-factor support inherited from the clean complement logarithm. -/
theorem support (hn : threshold ≤ N) (hq : q ∈ Base57.trios N) :
    (V20.low N (N-q)).length ≤ 2 := by
  have hr := (mem_filter.mp (mem_filter.mp hq).1).2.1
  have h := (F09.low_perm hn hr).length_eq
  rw [List.length_map,length_toList] at h
  rw [h]
  refine le_trans (card_le_card ?_) (BG19.two_low hn hq)
  intro r hr'
  obtain ⟨hm,hl⟩ := mem_filter.mp hr'
  exact mem_filter.mpr ⟨hm,(F09.level_iff_late hn hr hm).mpr hl⟩

/-- Units are ten millionths. A second early hit leaves at most one unit. -/
def price (z x y : ℕ) : ℕ :=
  let k := z + (x+y)
  if k = 0 then 70188679
  else if k = 1 then 31698113*z + 39622642*x + 47547170*y
  else if k = 2 ∧ z = 0 ∧ x ≠ 0 then 1 else 0

/-- Distinct prime divisors of a triple with labels in the interval [6,16). -/
def middle (s : List ℕ) := (s.filter (fun i ↦ 6 ≤ i)).length

/-- Binning levels 10 and 11 together overprices two mixed pairs with level 0.
Use the raw table on these two pairs before taking the positive part. -/
private def envelope (s : List ℕ) : ℤ :=
  if s = [0,10] ∨ s = [0,11] then 0 else Article169.BG12.fast (s.map BG12.bin)

private theorem envelope_bound {s : List ℕ} (hs : s.Pairwise (· ≤ ·))
    (ht : ∀ i ∈ s, i < 16) : units s ≤ envelope s := by
  unfold envelope
  split
  · rename_i ha
    rcases ha with rfl | rfl <;> decide +kernel
  · exact Article169.BP12.envelope hs ht

private theorem short :
    ∀ n : Fin 3, ∀ s ∈ Article169.BG12.words 16 n.val,
      max (envelope s) 0 + 31698113 * (middle s:ℤ) ≤
        (price (s.count 0) (s.count 1) (s.count 2) : ℤ) +
        if ∀ i ∈ s.map BG12.bin, 6 ≤ i then 109811321 else 0 := by
  decide +kernel

def localPrice (N q : ℕ) : ℝ :=
  let s := V20.low N (N-q)
  (price (s.count 0) (s.count 1) (s.count 2) : ℝ) / 10^7

def rebate (N q : ℕ) : ℝ := 3.1698113 * middle (V20.low N (N-q))

theorem point_kept (hn : threshold ≤ N) (hq : q ∈ Base57.trios N) :
    U20.residual N (N-q) + rebate N q ≤ localPrice N q +
      if q ∈ K05.base N (Cut.high N) then 10.9811321 else 0 := by
  let s := V20.low N (N-q)
  have hl : s.length ≤ 2 := support hn hq
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have ht : ∀ i ∈ s, i < 16 := fun i hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  have hu := short ⟨s.length,Nat.lt_succ_of_le hl⟩ s
    (Article169.BG12.mem_words (by decide) hs rfl ht)
  have ht₁ := (Int.cast_le (R := ℝ)).mpr
    ((envelope_bound hs ht).trans (le_max_left _ 0))
  have ht₂ := (Int.cast_le (R := ℝ)).mpr
    (le_max_right (envelope s) 0)
  push_cast at ht₁ ht₂
  have hw := (Int.cast_le (R := ℝ)).mpr hu
  have hv := (mem_filter.mp hq).1
  have hpay : 0 ≤ pay (charge N) (N-q) := sum_nonneg fun i _ ↦ charge_nonneg _ _ _
  rw [U20.residual,W,ite_eq_left (mem_filter.mp hv).2.1,V20.units_low]
  change max ((units s:ℝ) / 10^7 - _) 0 + 3.1698113 * middle s ≤
    (price (s.count 0) (s.count 1) (s.count 2):ℝ) / 10^7 + _
  rw [← max_add_add_right]
  by_cases ha : ∀ i ∈ s.map BG12.bin, 6 ≤ i
  · rw [ite_eq_left ha] at hw
    rw [ite_eq_left (Article169.BG12.high_of_all hn hv ha)]
    push_cast at hw
    apply max_le <;> linarith only [hw,hpay,ht₁,ht₂]
  · rw [ite_eq_right ha] at hw
    push_cast at hw
    split <;> apply max_le <;> linarith only [hw,hpay,ht₁,ht₂]

theorem point (hn : threshold ≤ N) (hq : q ∈ Base57.trios N) :
    U20.residual N (N-q) ≤ localPrice N q +
      if q ∈ K05.base N (Cut.high N) then 10.9811321 else 0 :=
  (le_add_of_nonneg_right (show 0 ≤ rebate N q by unfold rebate; positivity)).trans
    (point_kept hn hq)

/-- Extend the nonnegative early prices to the ordinary survivors. The high
increment only needs to be paid on actual triples in the high sieve. -/
def high3 (N : ℕ) := (Base57.trios N).filter fun q ↦ q ∈ K05.base N (Cut.high N)

theorem cover (hn : threshold ≤ N) :
    reduced N (charge N) 3 ≤ (∑ q ∈ V20.survivors N, localPrice N q) +
      10.9811321 * (high3 N).card := by
  have hi : Base57.trios N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.BQ12.incl hn)
  refine le_trans (sum_le_sum fun q hq ↦ point hn (show q ∈ Base57.trios N from hq)) ?_
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (10.9811321:ℝ)]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg hi
    fun q _ _ ↦ by unfold localPrice; dsimp only; positivity) le_rfl

/-- Retain the middle-label rebate and both extensions beyond the rank-three support. -/
def credit (N : ℕ) : ℝ :=
  (∑ q ∈ Base57.trios N, rebate N q) +
    (∑ q ∈ V20.survivors N \ Base57.trios N, localPrice N q) +
    10.9811321 * ((K05.base N (Cut.high N) \ high3 N).card:ℝ)

theorem credit_nonneg (N : ℕ) : 0 ≤ credit N := by
  unfold credit
  refine add_nonneg (add_nonneg (sum_nonneg fun _ _ ↦ ?_) (sum_nonneg fun _ _ ↦ ?_))
    (by positivity)
  · unfold rebate
    positivity
  · unfold localPrice
    dsimp only
    positivity

theorem retained (hn : threshold ≤ N) :
    reduced N (charge N) 3 + credit N ≤ (∑ q ∈ V20.survivors N, localPrice N q) +
      10.9811321 * (K05.base N (Cut.high N)).card := by
  have hi : Base57.trios N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.BQ12.incl hn)
  have hj : high3 N ⊆ K05.base N (Cut.high N) := fun _ hq ↦ (mem_filter.mp hq).2
  have h := sum_le_sum (s := Base57.trios N) fun q hq ↦ point_kept hn hq
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  change reduced N (charge N) 3 + _ ≤ _ + ((high3 N).card:ℝ) * 10.9811321 at h
  have hs := sum_sdiff hi (f := localPrice N)
  unfold credit
  rw [card_sdiff_of_subset hj,Nat.cast_sub (card_le_card hj)]
  linarith only [h,hs]

private theorem firstCert : ∀ z x y : Fin 12, z.val + (x.val + y.val) ≤ 11 →
    10 * (price z.val x.val y.val : ℤ) ≤
      348679244 - 31698113 * (z.val:ℤ) + 47547177 * x.val + 126792457 * y.val +
        if z.val + (x.val + y.val) = 0 then 353207546 else 0 := by
  decide +kernel

private def polynomial (z x y : ℕ) : ℤ :=
  356603778 - 71320761 * (z:ℤ) + 71320752 * y -
    213962256 * z.choose 2 - 194150945 * x.choose 2 - 265471697 * y.choose 2 -
    285283017 * z * x - 320943393 * z * y - 229811321 * x * y +
    273396216 * z.choose 3 + 344716977 * z.choose 2 * (x+y : ℕ) +
    253584905 * z * (x+y).choose 2 + 11886792 * y.choose 3 +
    225849057 * (z+(x+y)).choose 3 + if z+(x+y) = 0 then 275094333 else 0

private theorem cubicCert : ∀ z x y : Fin 12, z.val + (x.val + y.val) ≤ 11 →
    9 * (price z.val x.val y.val : ℤ) ≤ polynomial z.val x.val y.val := by
  decide +kernel

private theorem counts (i : ℕ) :
    J12a.bandCount N i = ∑ q ∈ V20.survivors N, (BQ16.countAt N q i : ℝ) := by
  rw [BL14.bandCount_eq]
  exact sum_congr rfl fun q _ ↦ by rw [BL14.hits,sum_boole,BQ16.countAt]

private theorem range3 (hq : q ∈ V20.survivors N) :
    let s := V20.low N (N-q)
    s.count 0 + (s.count 1 + s.count 2) ≤ 11 := by
  dsimp only
  rw [← Article169.BQ13.hits_three]
  exact List.length_filter_le _ _ |>.trans (Article169.BN16.length_le hq)

private theorem firstReal {z x y : ℕ} (hk : z + (x+y) ≤ 11) :
    (price z x y : ℝ) / 10^7 ≤
      3.48679244 - 0.31698113 * z + 0.47547177 * x + 1.26792457 * y +
      3.53207546 * (if z + (x+y) = 0 then 1 else 0) := by
  have hu : 10 * (price z x y : ℤ) ≤
      348679244 - 31698113 * (z:ℤ) + 47547177 * x + 126792457 * y +
        if z + (x+y) = 0 then 353207546 else 0 :=
    firstCert ⟨z,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ hk
  have hv := (Int.cast_le (R := ℝ)).mpr hu
  split_ifs at hv ⊢ <;> push_cast at hv <;> linarith only [hv]

private theorem cubicReal {z x y : ℕ} (hk : z + (x+y) ≤ 11) :
    (price z x y : ℝ) / 10^7 ≤
      3.9622642 - 0.7924529 * z + 0.7924528 * y -
      (213962256/90000000) * z.choose 2 - (194150945/90000000) * x.choose 2 -
      (265471697/90000000) * y.choose 2 -
      (285283017/90000000) * ((z:ℝ) * x) - (320943393/90000000) * ((z:ℝ) * y) -
      (229811321/90000000) * ((x:ℝ) * y) +
      (273396216/90000000) * z.choose 3 + (344716977/90000000) * ((z.choose 2:ℝ) * (x+y:ℕ)) +
      (253584905/90000000) * ((z:ℝ) * (x+y).choose 2) + (11886792/90000000) * y.choose 3 +
      (225849057/90000000) * (z+(x+y)).choose 3 +
      3.0566037 * (if z+(x+y) = 0 then 1 else 0) := by
  have hu : 9 * (price z x y : ℤ) ≤ polynomial z x y :=
    cubicCert ⟨z,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ hk
  have hv := (Int.cast_le (R := ℝ)).mpr hu
  unfold polynomial at hv
  split_ifs at hv ⊢ <;> push_cast at hv ⊢ <;> linarith only [hv]

/-- A certificate using cardinalities and first moments only. -/
theorem first_account (N : ℕ) :
    (∑ q ∈ V20.survivors N, localPrice N q) ≤
      3.48679244 * (V20.survivors N).card - 0.31698113 * J12a.bandCount N 0 +
      0.47547177 * J12a.bandCount N 1 + 1.26792457 * J12a.bandCount N 2 +
      3.53207546 * Book52.sift N 0.1345 := by
  rw [mul_comm 3.48679244, ← nsmul_eq_mul, ← sum_const, counts, counts, counts,
    ← BG07.zero_eq N, ← sum_boole]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  simp only [BQ16.countAt, BN01.band_card hq (by decide : 0 < 16),
    BN01.band_card hq (by decide : 1 < 16), BN01.band_card hq (by decide : 2 < 16),
    Article169.BQ13.hits_three]
  exact firstReal (range3 hq)

/-- A tighter certificate retaining six pair counts and five third moments. -/
theorem cubic_account (N : ℕ) :
    (∑ q ∈ V20.survivors N, localPrice N q) ≤
      3.9622642 * (V20.survivors N).card - 0.7924529 * J12a.bandCount N 0 +
      0.7924528 * J12a.bandCount N 2 -
      (213962256/90000000) * (∑ q ∈ V20.survivors N, ((Anchor57.start N q).card.choose 2:ℝ)) -
      (194150945/90000000) * BQ16.diag N 1 - (265471697/90000000) * BQ16.diag N 2 -
      (285283017/90000000) * BQ16.cross N 0 1 - (320943393/90000000) * BQ16.cross N 0 2 -
      (229811321/90000000) * BQ16.cross N 1 2 + (273396216/90000000) * Base58.triples N +
      (344716977/90000000) * Base60.missed N + (253584905/90000000) * BQ14.sideTriples N +
      (11886792/90000000) * BP12.third N (J12a.band N 2) +
      (225849057/90000000) * (∑ q ∈ V20.survivors N,
        ((Duo55.hits (V20.low N (N-q))).choose 3:ℝ)) +
      3.0566037 * Book52.sift N 0.1345 := by
  rw [mul_comm 3.9622642, ← nsmul_eq_mul, ← sum_const, counts, counts,
    ← BG07.zero_eq N, ← sum_boole]
  simp only [BQ16.diag, BQ16.cross, Base58.triples, Base60.missed, BQ14.sideTriples,
    BP12.third, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  simp only [Base60.b, Base60.a, Base60.h, Anchor57.start, BQ16.countAt,
    BN01.band_card hq (by decide : 0 < 16), BN01.band_card hq (by decide : 1 < 16),
    BN01.band_card hq (by decide : 2 < 16), Article169.BQ13.hits_three,
    Nat.add_sub_cancel_left]
  exact cubicReal (range3 hq)

private theorem ordinary_card (hn : threshold ≤ N) (he : Even N) :
    ((V20.survivors N).card:ℝ) ≤ 1.00201 * (12.902353 * H N) + 3 * totalErr N := by
  have h := BE11.ordinary_upper hn he
  rw [Book52.sift,J11a.rough_eq hn] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (Integrated56.product hn he)
    (by norm_num)) le_rfl)

private theorem band_upper (hn : threshold ≤ N) (he : Even N) {i : ℕ} (hi : i < 16)
    {u : ℚ} (hc : 0 ≤ BE15.budget i) (hu : 12.902353 * BE15.budget i ≤ u) :
    J12a.bandCount N i ≤ (u:ℝ) * H N + 3 * totalErr N := by
  have h := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at h
  refine (Integrated56.price hn he hi).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_right (Integrated56.product hn he)
    (show (0:ℝ) ≤ BE15.budget i by exact_mod_cast hc)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le

private theorem band1 (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 1 ≤ 1.681548761579 * H N + 3 * totalErr N := by
  have h := band_upper hn he (by decide : 1 < 16) (u := 1.681548761579)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

private theorem band2 (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 2 ≤ 1.543016297722 * H N + 3 * totalErr N := by
  have h := band_upper hn he (by decide : 2 < 16) (u := 1.543016297722)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

open private Article169.BQ15.lowerSum Article169.BQ15.low from Route60.Q15
open private Article169.BE11.band_error from Route56.E11

/-- Keep the discrepancy explicit in the transfer from BQ15.lowerSum. -/
theorem band0 (hn : threshold ≤ N) (he : Even N) :
    2.41041487978 * H N - 3 * totalErr N ≤ J12a.bandCount N 0 := by
  let err (r : ℕ) := |Kernel53.test false N r ordinary (BL18.radius N r) (Kernel53.realAP N) -
    Ideal53.price false N r ordinary (BL18.radius N r) (T09.X N)|
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f := err) hs
    (fun _ _ _ ↦ abs_nonneg _)).trans (Article169.BE11.band_error hn he _ (BD19.admissible hn))
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine le_trans ?_ ((sub_le_sub (mul_le_mul_of_nonneg_left
    (Article169.BQ15.lowerSum hn) hp) herr).trans ?_)
  · linarith only [AnchorPrice57.scale hn he,P13.hpos (above hn)]
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun r hr ↦ ?_
  have pr := (Prime55.facts hn (hs hr)).1
  have h : BE11.base N * Article169.BQ15.low N r =
      Ideal53.price false N r ordinary (BL18.radius N r) (T09.X N) := by
    rw [Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,
      BE11.base,Article169.BQ15.low,Z13.a]
    ring
  rw [h,Prime55.count_eq]
  refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    r (BL18.radius N r)).1
  unfold err
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _

theorem high_bound (hn : threshold ≤ N) (he : Even N) :
    ((high3 N).card:ℝ) ≤ 8.03202 * H N + 1.000001 * totalErr N := by
  have hs : high3 N ⊆ K05.base N (Cut.high N) := fun q hq ↦ (mem_filter.mp hq).2
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (BE02.high_upper_sharp hn he)

/-- A finite bound using only cardinalities and first moments. -/
theorem first_explicit (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 ≤ 165.967126324144 * H N + 41.398 * totalErr N := by
  linarith only [cover hn,first_account N,ordinary_card hn he,BG07.zero_upper hn he,
    high_bound hn he,band0 hn he,band1 hn he,band2 hn he,Band55.total_nonneg N,
    P13.hpos (above hn)]

theorem cubic_local (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ V20.survivors N, localPrice N q) ≤
      (2268355290489120555391/30000000000000000000) * H N + 115.86415 * totalErr N := by
  have hc := cubic_account N
  rw [Pool64.first_cross,Pool60.second] at hc
  linarith only [hc,ordinary_card hn he,BG07.zero_upper hn he,band0 hn he,band2 hn he,
    BP08.explicit_lower hn he,Rect64.pair11 hn he,Rect64.pair22 hn he,
    BQ11.explicit_one hn he,BQ11.explicit_two hn he,Rect64.pair12 hn he,
    BP17.explicit000 hn he,BQ17.missed_explicit hn he,BQ14.side_explicit hn he,
    BP12.pure hn he,BP17.explicit_all hn he,Band55.total_nonneg N,P13.hpos (above hn)]

/-- Exact coefficient for the selected moment relaxation without discrepancy. -/
def optimum : ℝ := 4914375469984380555391 / 30000000000000000000

/-- All even N at or above the article threshold, with the actual error sum. -/
theorem explicit_bound (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 ≤ optimum * H N + 126.846 * totalErr N := by
  unfold optimum
  linarith only [cover hn,cubic_local hn he,high_bound hn he,
    Band55.total_nonneg N,P13.hpos (above hn)]

theorem with_credit (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 + credit N ≤ optimum * H N + 126.846 * totalErr N := by
  unfold optimum
  linarith only [retained hn,cubic_local hn he,BE02.high_upper_sharp hn he,
    Band55.total_nonneg N]

/-- Sufficient credit for the rank-three clause of Credit65.Groups alone. -/
theorem rank_three_of_credit (hn : threshold ≤ N) (he : Even N) (e : ℝ)
    (hc : (optimum - p 3 - 3/4 * e) * H N + 126.846 * totalErr N ≤ credit N) :
    reduced N (charge N) 3 ≤ (p 3 + 3/4 * e) * H N := by
  linarith only [hc,with_credit hn he]

theorem first_moment : ∀ᶠ N : ℕ in atTop, Even N →
    reduced N (charge N) 3 < 165.967126324145 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  linarith only [first_explicit hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    reduced N (charge N) 3 < 163.812515666147 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have h := explicit_bound hn he
  unfold optimum at h
  linarith only [h,Band55.small_error hn hb,P13.hpos (above hn)]

/-- The shortfall is between the budgets, with no lower bound on the actual loss. -/
theorem comparison :
    49.55482663345655 < p 3 ∧ p 3 < 49.55482663345656 ∧
    114.257689032689 < optimum - p 3 ∧ optimum < 163.812515666147 ∧
    (163.812515666147:ℝ) < 165.967126324145 := by
  norm_num [optimum,Angle.p,Angle.numerators,Angle.common,List.getD]

/-- Complement with three prime factors, all at level 16 or higher. -/
def unmarked (N : ℕ) := (Base57.trios N).filter fun q ↦ V20.low N (N-q) = []

theorem unmarked_price (hq : q ∈ unmarked N) : U20.residual N (N-q) = 18 := by
  obtain ⟨ht,hl⟩ := mem_filter.mp hq
  have hr := (mem_filter.mp (mem_filter.mp ht).1).2.1
  have hz : 15 ∉ marks N (N-q) := by
    intro h
    have hh : 15 ∈ V20.low N (N-q) := List.mem_filter.mpr ⟨h,by decide⟩
    rw [hl] at hh
    contradiction
  rw [U20.residual,Z16.pay_eq_zero_of_no15 hz,W,ite_eq_left hr,V20.units_low,hl,
    show units [] = 180000000 by decide +kernel]
  norm_num

theorem unmarked_split (N : ℕ) :
    reduced N (charge N) 3 = 18 * (unmarked N).card +
      ∑ q ∈ Base57.trios N \ unmarked N, U20.residual N (N-q) := by
  have hs : unmarked N ⊆ Base57.trios N := filter_subset _ _
  have h : (∑ q ∈ unmarked N, U20.residual N (N-q)) = 18 * (unmarked N).card := by
    rw [sum_congr rfl (g := fun _ ↦ (18:ℝ)) fun _ hq ↦ unmarked_price hq,
      sum_const,nsmul_eq_mul,mul_comm]
  rw [← h,add_comm,sum_sdiff hs]
  rfl

/-- The actual unmarked triples by themselves impose a necessary condition. -/
theorem necessary (hn : threshold ≤ N) {δ : ℝ}
    (h : reduced N (charge N) 3 ≤ (p 3 + δ) * H N) :
    ((unmarked N).card:ℝ) < (2.753045924081 + δ / 18) * H N := by
  have hu : 0 ≤ ∑ q ∈ Base57.trios N \ unmarked N, U20.residual N (N-q) :=
    sum_nonneg fun _ _ ↦ le_max_right _ _
  rw [unmarked_split] at h
  linarith only [h,hu,mul_lt_mul_of_pos_right comparison.2.1 (P13.hpos (above hn)),
    P13.hpos (above hn)]

/-! Sharpness for the scalar relaxation only. These masses are not prime counts.
Normalize by H, set the discrepancy allowance to zero, keep the scalar
inequalities actually used above, and allow arbitrary finite rational profiles. -/
namespace Model

structure Cell where
  z : ℕ
  x : ℕ
  y : ℕ
  w : ℚ

def mass (xs : List Cell) (f : ℕ → ℕ → ℕ → ℕ) : ℚ :=
  (xs.map fun t ↦ t.w * (f t.z t.x t.y : ℚ)).sum

def valid (xs : List Cell) : Prop :=
  ∀ t ∈ xs, 0 ≤ t.w ∧ t.z + (t.x + t.y) ≤ 11

def zeroHit (z x y : ℕ) : ℕ := if z+(x+y) = 0 then 1 else 0

def feasible (xs : List Cell) (u : ℚ) : Prop :=
  valid xs ∧ 0 ≤ u ∧ u ≤ 8.03202 ∧ u ≤ mass xs zeroHit ∧
  mass xs (fun _ _ _ ↦ 1) ≤ 1.00201 * 12.902353 ∧
  mass xs zeroHit ≤ 8.690726 ∧
  2.41041487978 ≤ mass xs (fun z _ _ ↦ z) ∧
  mass xs (fun _ x _ ↦ x) ≤ 1.681548761579 ∧
  mass xs (fun _ _ y ↦ y) ≤ 1.543016297722 ∧
  0.21307395496 ≤ mass xs (fun z _ _ ↦ z.choose 2) ∧
  0.09379994996 ≤ mass xs (fun _ x _ ↦ x.choose 2) ∧
  0.06838314748 ≤ mass xs (fun _ _ y ↦ y.choose 2) ∧
  0.28458225819 ≤ mass xs (fun z x _ ↦ z*x) ∧
  0.24999442651 ≤ mass xs (fun z _ y ↦ z*y) ∧
  0.16202848347 ≤ mass xs (fun _ x y ↦ x*y) ∧
  mass xs (fun z _ _ ↦ z.choose 3) ≤ 0.020769748806 ∧
  mass xs (fun z x y ↦ z.choose 2 * (x+y)) ≤ 0.092536175462 ∧
  mass xs (fun z x y ↦ z * (x+y).choose 2) ≤ 0.139706482716 ∧
  mass xs (fun _ _ y ↦ y.choose 3) ≤ 0.0097533 ∧
  mass xs (fun z x y ↦ (z+(x+y)).choose 3) ≤ 0.324884885317

def cost (xs : List Cell) (u : ℚ) := mass xs price / 10^7 + 10.9811321 * u
def optimumQ : ℚ := 4914375469984380555391 / 30000000000000000000

private theorem dual {xs : List Cell} (h : valid xs) :
    9 * mass xs price ≤
      356603778 * mass xs (fun _ _ _ ↦ 1) + 275094333 * mass xs zeroHit -
      71320761 * mass xs (fun z _ _ ↦ z) + 71320752 * mass xs (fun _ _ y ↦ y) -
      213962256 * mass xs (fun z _ _ ↦ z.choose 2) -
      194150945 * mass xs (fun _ x _ ↦ x.choose 2) -
      265471697 * mass xs (fun _ _ y ↦ y.choose 2) -
      285283017 * mass xs (fun z x _ ↦ z*x) - 320943393 * mass xs (fun z _ y ↦ z*y) -
      229811321 * mass xs (fun _ x y ↦ x*y) + 273396216 * mass xs (fun z _ _ ↦ z.choose 3) +
      344716977 * mass xs (fun z x y ↦ z.choose 2 * (x+y)) +
      253584905 * mass xs (fun z x y ↦ z * (x+y).choose 2) +
      11886792 * mass xs (fun _ _ y ↦ y.choose 3) +
      225849057 * mass xs (fun z x y ↦ (z+(x+y)).choose 3) := by
  induction xs with
  | nil => simp [mass]
  | cons t xs ih =>
    have hi := ih (fun a ha ↦ h a (List.mem_cons_of_mem _ ha))
    obtain ⟨hw,hk⟩ := h t List.mem_cons_self
    have hh : 9 * (price t.z t.x t.y : ℤ) ≤ polynomial t.z t.x t.y :=
      cubicCert ⟨t.z,by omega⟩ ⟨t.x,by omega⟩ ⟨t.y,by omega⟩ hk
    have hp := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℚ)).mpr hh) hw
    simp only [mass,List.map_cons,List.sum_cons] at hi ⊢
    unfold polynomial at hp
    unfold zeroHit at hi ⊢
    split_ifs at hp ⊢ <;> push_cast at hp hi ⊢ <;> linarith only [hp,hi]

theorem upper {xs : List Cell} {u : ℚ} (h : feasible xs u) : cost xs u ≤ optimumQ := by
  obtain ⟨hv,_,hu,_,ha,hb,hz,_,hy,h00,h11,h22,h01,h02,h12,h000,hm,hs,h222,h3⟩ := h
  unfold cost optimumQ
  linarith only [dual hv,hu,ha,hb,hz,hy,h00,h11,h22,h01,h02,h12,h000,hm,hs,h222,h3]

private def atom (z x y w : ℕ) : Cell := ⟨z,x,y,w / (6000000000000:ℚ)⟩

def witness : List Cell :=
  [atom 0 0 0 52144356000000, atom 0 0 1 7662966587252, atom 0 0 4 9135821065,
   atom 0 1 0 4115835888589, atom 0 1 3 21976515740, atom 0 2 1 306785522778,
   atom 1 0 0 11020670191308, atom 1 0 2 289554411270, atom 1 1 0 420548210064,
   atom 1 1 1 292670308044, atom 1 2 0 256014176982, atom 2 0 0 349371198480,
   atom 2 0 1 314093714238, atom 2 1 0 241123338534, atom 3 0 0 124618492836]

theorem attained : feasible witness 8.03202 ∧ cost witness 8.03202 = optimumQ := by
  unfold feasible valid
  decide +kernel

theorem sharp :
    IsGreatest {v : ℝ | ∃ xs u, feasible xs u ∧ v = (cost xs u : ℝ)} optimum := by
  have h : (optimumQ : ℝ) = optimum := by norm_num [optimumQ,optimum]
  refine ⟨⟨witness,8.03202,attained.1,by rw [attained.2,h]⟩,?_⟩
  rintro v ⟨xs,u,hf,rfl⟩
  rw [← h]
  exact Rat.cast_le.mpr (upper hf)
end Model

#print axioms support
#print axioms point_kept
#print axioms point
#print axioms with_credit
#print axioms credit_nonneg
#print axioms cover
#print axioms first_explicit
#print axioms explicit_bound
#print axioms first_moment
#print axioms comparison
#print axioms unmarked_split
#print axioms necessary
#print axioms Model.attained
#print axioms Model.sharp
#print axioms rank_three_of_credit
#print axioms first_account
#print axioms cubic_account
#print axioms main
end Article169.R66A19
