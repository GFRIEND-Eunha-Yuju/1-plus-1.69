import Rank101

/-! One BP16 ledger for seven third-moment price corrections, the singleton
and ordinary returns, and four displacement tangents on each cross interval.
The previously counted cash and the correction on the diagonal each enter once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A102N13
open Finset Real Sift Charge55 Angle Tables Pricing
open A99N13 (gain diagonal tailDebt)
open A101N03 (seven room refund)
open A101N13 (rateReturn rootReturn mixedReturn earned bonus)
open A97N03 (shifted11 shifted22)
open private Article169.A97N03.pair_cap from A97N03
open private Article169.Next75A17.fee Article169.Next75A17.base
  Article169.Next75A17.base_id Article169.Next75A17.full from Next75A17
variable {N : ℕ}


namespace Pair
open A94N09 (old wt)
open V04 (size)
open private Article169.R66A14.edge Article169.R66A14.ap from R66A14
open private Article169.A96N09.disp Article169.A96N09.sizes
  Article169.A96N09.steps from A96N09
open private Article169.A97N03.Good Article169.A97N03.tail
  Article169.A97N03.geometry Article169.A97N03.r Article169.A97N03.s
  Article169.A97N03.reward Article169.A97N03.eligible Article169.A97N03.point
  Article169.A97N03.convert_price from A97N03
open private Article169.BQ16.keys Article169.BQ16.inject
  Article169.BQ16.apart from Route60.Q16
open private Article169.B76N06.cross_eq from B76N06
open private Article169.A95N09.price_le Article169.A95N09.price from A95N09
local notation "edge" => Article169.R66A14.edge
local notation "disp" => Article169.A96N09.disp
local notation "Good" => Article169.A97N03.Good
local notation "reward" => Article169.A97N03.reward
local notation "keys" => Article169.BQ16.keys
variable {i j : ℕ}

/-- Each quarter uses its own reciprocal tangent. Thresholds are unchanged,
so exactly the same prime displacement is charged as in the single chord. -/
private def slope (i : ℕ) (c : ℚ) :=
  1 / (edge (i+1) + (edge i + (c + 125000.5) * ((edge (i+1) - edge i)/1000000)))

private def part (i : ℕ) (c : ℚ) :=
  (edge (i+1) - edge i) / 4 * (4 * edge (i+1) * slope i c - 2 - 2/10^12)

private def moment (i : ℕ) := part i 0 + part i 250000 + part i 500000 + part i 750000

private def line (a b d t : ℝ) (k : ℕ) :=
  d * (4*b*(2*t-t^2*(b+(a+((k:ℝ)+1)*d)))-2-2/10^12)

private theorem quarterSum (i c : ℕ) :
    let a : ℝ := edge i
    let b : ℝ := edge (i+1)
    let d := (b-a)/1000000
    (part i c:ℝ) = ∑ k ∈ range 250000, line a b d (slope i c) (c+k) := by
  intro a b d
  have e : (∑ k ∈ range 250000, (k:ℝ)) = 31249875000 := by
    rw [← Nat.cast_sum,sum_range_id]
    norm_num
  unfold line
  simp only [Nat.cast_add]
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_sub_distrib,
    ← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,← sum_mul,sum_add_distrib,
    sum_add_distrib,e]
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  have hid : (slope i c:ℝ)^2 * (b+(a+((c:ℝ)+125000.5)*d)) = slope i c := by
    unfold slope
    push_cast
    unfold d a b
    have hid' (x : ℝ) : (1/x)^2*x = 1/x := by
      by_cases hx : x = 0
      · simp [hx]
      · field_simp
    exact hid' _
  unfold part
  push_cast
  change (b-a) / 4 * (4 * b * (slope i c:ℝ) - 2 - 2 / 10^12) = _
  unfold d at hid ⊢
  linear_combination b * (b-a) * hid

private theorem moment_le (hn : threshold ≤ N) (hi : i < 11) :
    (moment i:ℝ) ≤ ∑ p ∈ J12a.band N i, disp N i p * Z13.a p := by
  let a : ℝ := edge i
  let b : ℝ := edge (i+1)
  let d := (b-a)/1000000
  let f := fun k : ℕ ↦ d *
    ∑ p ∈ (J12a.band N i).filter (fun p ↦ a+((k:ℝ)+1)*d ≤ size N p), Z13.a p
  obtain ⟨ha,hab,hb,_⟩ := Article169.A97N03.geometry i (mem_range.mpr hi)
  have ha' : 0.01 ≤ a := by simpa [a] using ((Rat.cast_le (K:=ℝ)).mpr ha)
  have hab' : a ≤ b := Rat.cast_le.mpr hab
  have hb' : b ≤ 1 := by unfold b; exact_mod_cast hb
  have hd : 0 ≤ d := by unfold d; linarith
  have hpart (c : ℕ) (hc : c ≤ 750000) :
      (part i c:ℝ) ≤ ∑ k ∈ range 250000, f (c+k) := by
    rw [quarterSum]
    refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (Article169.A97N03.tail (i:=i) (slope i c) hn hi ha' rfl (show b = _ by rfl)
      (x:=a+(((c+k:ℕ):ℝ)+1)*d) (le_add_of_nonneg_right (by positivity)) ?_ hb') hd
    have hu : ((c+k:ℕ):ℝ)+1 ≤ 1000000 := by
      have h := mem_range.mp hk
      exact_mod_cast (show c+k+1 ≤ 1000000 by omega)
    linarith only [mul_le_mul_of_nonneg_right hu hd,show 1000000*d=b-a by unfold d;ring]
  have hsum : (moment i:ℝ) ≤ ∑ k ∈ range 1000000, f k := by
    rw [show 1000000 = 750000 + 250000 by decide, sum_range_add,
      show 750000 = 500000 + 250000 by decide, sum_range_add,
      show 500000 = 250000 + 250000 by decide, sum_range_add]
    unfold moment
    push_cast
    simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_add,Nat.reduceAdd] using
      add_le_add (add_le_add (add_le_add (hpart 0 (by decide)) (hpart 250000 (by decide)))
        (hpart 500000 (by decide))) (hpart 750000 le_rfl)
  refine hsum.trans ?_
  unfold f
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp ↦ ?_
  have h := mul_le_mul_of_nonneg_right (Article169.A96N09.steps
    (Article169.A96N09.sizes hn hi hp) hd 1000000) (Article169.R66A14.ap hp)
  rw [sum_mul] at h
  refine le_trans ?_ h
  apply sum_le_sum
  intro k _
  change d * (if a + ((k:ℝ)+1)*d ≤ size N p then Z13.a p else 0) ≤
    (if a + ((k:ℝ)+1)*d ≤ size N p then d else 0) * Z13.a p
  split <;> simp


local notation "slopeR" => Article169.A97N03.r
local notation "slopeS" => Article169.A97N03.s
local notation "principal" => Article169.Next75A17.base

private def value (i j : ℕ) :=
  slopeR i j * (wt i * wt j) + slopeS i j * (moment i * wt j + wt i * moment j)

private theorem nonnegative : ∀ i ∈ range 11, 0 ≤ moment i := by decide +kernel

private theorem rectangle (hn : threshold ≤ N) (hj : Good i j) :
    (value i j:ℝ) ≤ ∑ p ∈ J12a.band N i, ∑ q ∈ J12a.band N j, reward N i j p q := by
  obtain ⟨_,_,hr,hs,_,hi,ij,_⟩ := hj
  have mass (k : ℕ) (hk : k < 11) : (wt k:ℝ) ≤ ∑ p ∈ J12a.band N k, Z13.a p := by
    unfold wt
    push_cast
    exact BD11.band_numeric hn (by omega)
  have h0 (k : ℕ) (hk : k < 11) : (0:ℝ) ≤ wt k :=
    Rat.cast_nonneg.mpr (Article169.A97N03.geometry k (mem_range.mpr hk)).2.2.2.2
  have hm (k : ℕ) (hk : k < 11) : (0:ℝ) ≤ moment k :=
    Rat.cast_nonneg.mpr (nonnegative k (mem_range.mpr hk))
  unfold value
  push_cast
  have hw := (h0 i hi).trans (mass i hi)
  have hv := (hm i hi).trans (moment_le hn hi)
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul (mass i hi) (mass j ij) (h0 j ij) hw)
      (Rat.cast_nonneg.mpr hr))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul (moment_le hn hi) (mass j ij) (h0 j ij) hv)
      (mul_le_mul (mass i hi) (moment_le hn ij) (hm j ij) hw))
      (Rat.cast_nonneg.mpr hs))).trans_eq ?_
  simp only [sum_mul_sum]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  unfold Article169.A97N03.reward
  ring

private theorem mixed (hn : threshold ≤ N) (he : Even N) (hj : Good i j) (hz : i ≠ j) :
    (∑ t ∈ keys N i j, old N t) + (value i j:ℝ) * BE11.base N ≤
      BQ16.cross N i j + 4.902e-12 * H N := by
  have ⟨_,_,_,_,_,hi,hu,_⟩ := hj
  have ht := A94N09.transfer (S:=keys N i j) (u:=4) hn he (by
    intro t h
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    exact Article169.A97N03.eligible hn hj hp hq (Article169.BQ16.apart hz hp hq))
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Article169.B76N06.cross_eq (by omega : i < 12) (by omega : j < 12) hz]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (rectangle hn hj) hb))
    (le_trans ?_ (add_le_add le_rfl ht))
  simp only [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hz N),
    sum_product,sum_mul,← sum_add_distrib]
  exact sum_le_sum fun p hp ↦ sum_le_sum fun q hq ↦
    Article169.A97N03.point hn he hj hp hq (Article169.BQ16.apart hz hp hq)

private theorem first (hn : threshold ≤ N) (he : Even N) (h : Good 0 j)
    (hj : j ∈ Ico 1 11) {g : ℚ}
    (hg : 0 ≤ value 0 j ∧ g + 4.902e-12 ≤ value 0 j * 12.902338932367021202558811075889) :
    (Article169.A95N09.price j:ℝ) * principal N + (g:ℝ) * A94N09.scale N ≤ BQ16.cross N 0 j :=
  Article169.A97N03.convert_price hn he (Article169.A95N09.price_le hn he hj)
    (mixed hn he h (by have := (mem_Ico.mp hj).1; omega)) hg


open private Article169.A96N03.price_mass Article169.A96N03.gridRate
  Article169.A96N03.num12 Article169.A96N03.num13 Article169.A96N03.num14
  Article169.A96N03.num15 Article169.A96N03.num16 Article169.A96N03.num17
  Article169.A96N03.num18 Article169.A96N03.num19 Article169.A96N03.num23
  Article169.A96N03.num24 Article169.A96N03.num25 Article169.A96N03.num26 from A96N03

private theorem nextRow (hn : threshold ≤ N) (he : Even N) (h : Good i j) (hne : i ≠ j)
    {b g : ℚ} (hb : b ≤ Article169.A96N03.gridRate i j)
    (hg : 0 ≤ value i j ∧ g + 4.902e-12 ≤ value i j * 12.902338932367021202558811075889) :
    (b:ℝ) * principal N + (g:ℝ) * A94N09.scale N ≤ BQ16.cross N i j := by
  have ⟨_,_,_,_,_,hi,hj,hu,_⟩ := h
  exact Article169.A97N03.convert_price hn he (Article169.A96N03.price_mass hn he hi hj hu hne hb)
    (mixed hn he h hne) hg


private theorem cell01 (hn : threshold ≤ N) (he : Even N) :
    0.2846435649881378 * principal N + 0.000000632296353313 * A94N09.scale N ≤
      BQ16.cross N 0 1 := by
  have h := first (j:=1) (g:=0.000000632296353313) hn he
    (by unfold Article169.A97N03.Good; decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h

private theorem cell02 (hn : threshold ≤ N) (he : Even N) :
    0.2500682390988121 * principal N + 0.000000774149804438 * A94N09.scale N ≤
      BQ16.cross N 0 2 := by
  have h := first (j:=2) (g:=0.000000774149804438) hn he
    (by unfold Article169.A97N03.Good; decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h

private theorem cell04 (hn : threshold ≤ N) (he : Even N) :
    0.1193346753963998 * principal N + 0.000000585565198050 * A94N09.scale N ≤
      BQ16.cross N 0 4 := by
  have h := first (j:=4) (g:=0.000000585565198050) hn he
    (by unfold Article169.A97N03.Good; decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h

private theorem cell05 (hn : threshold ≤ N) (he : Even N) :
    0.1717374139555935 * principal N + 0.000001119031726519 * A94N09.scale N ≤
      BQ16.cross N 0 5 := by
  have h := first (j:=5) (g:=0.000001119031726519) hn he
    (by unfold Article169.A97N03.Good; decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h

private theorem cell06 (hn : threshold ≤ N) (he : Even N) :
    0.1550556371244370 * principal N + 0.000001554238569818 * A94N09.scale N ≤
      BQ16.cross N 0 6 := by
  have h := first (j:=6) (g:=0.000001554238569818) hn he
    (by unfold Article169.A97N03.Good; decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h

private theorem cell07 (hn : threshold ≤ N) (he : Even N) :
    0.0812656494548649 * principal N + 0.000001289927382005 * A94N09.scale N ≤
      BQ16.cross N 0 7 := by
  have h := first (j:=7) (g:=0.000001289927382005) hn he
    (by unfold Article169.A97N03.Good; decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h

private theorem cell08 (hn : threshold ≤ N) (he : Even N) :
    0.0174165178354164 * principal N + 0.000000363532219225 * A94N09.scale N ≤
      BQ16.cross N 0 8 := by
  have h := first (j:=8) (g:=0.000000363532219225) hn he
    (by unfold Article169.A97N03.Good; decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h

private theorem cell09 (hn : threshold ≤ N) (he : Even N) :
    0.0176954583509666 * principal N + 0.000000420565802066 * A94N09.scale N ≤
      BQ16.cross N 0 9 := by
  have h := first (j:=9) (g:=0.000000420565802066) hn he
    (by unfold Article169.A97N03.Good; decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h

private theorem cell010 (hn : threshold ≤ N) (he : Even N) :
    0.0666650215861833 * principal N + 0.000002764199148003 * A94N09.scale N ≤
      BQ16.cross N 0 10 := by
  have h := first (j:=10) (g:=0.000002764199148003) hn he
    (by unfold Article169.A97N03.Good; decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h

private theorem cell12 (hn : threshold ≤ N) (he : Even N) :
    0.1620824699587761 * principal N + 0.000000725752433521 * A94N09.scale N ≤
      BQ16.cross N 1 2 := by
  have h := nextRow (g:=0.000000725752433521) hn he (by unfold Article169.A97N03.Good; decide +kernel)
    (by decide) Article169.A96N03.num12 (by decide +kernel)
  rw [show (0.1620824699587761:ℝ) = ((0.1620824699587761:ℚ):ℝ) by norm_num,
    show (0.000000725752433521:ℝ) = ((0.000000725752433521:ℚ):ℝ) by norm_num]
  exact h

private theorem cell13 (hn : threshold ≤ N) (he : Even N) :
    0.0768391486211847 * principal N + 0.000000451996597360 * A94N09.scale N ≤
      BQ16.cross N 1 3 := by
  have h := nextRow (g:=0.000000451996597360) hn he (by unfold Article169.A97N03.Good; decide +kernel)
    (by decide) Article169.A96N03.num13 (by decide +kernel)
  rw [show (0.0768391486211847:ℝ) = ((0.0768391486211847:ℚ):ℝ) by norm_num,
    show (0.000000451996597360:ℝ) = ((0.000000451996597360:ℚ):ℝ) by norm_num]
  exact h

private theorem cell14 (hn : threshold ≤ N) (he : Even N) :
    0.0745425406519775 * principal N + 0.000000541583910691 * A94N09.scale N ≤
      BQ16.cross N 1 4 := by
  have h := nextRow (g:=0.000000541583910691) hn he (by unfold Article169.A97N03.Good; decide +kernel)
    (by decide) Article169.A96N03.num14 (by decide +kernel)
  rw [show (0.0745425406519775:ℝ) = ((0.0745425406519775:ℚ):ℝ) by norm_num,
    show (0.000000541583910691:ℝ) = ((0.000000541583910691:ℚ):ℝ) by norm_num]
  exact h

private theorem cell15 (hn : threshold ≤ N) (he : Even N) :
    0.1035127921289331 * principal N + 0.000001048040857497 * A94N09.scale N ≤
      BQ16.cross N 1 5 := by
  have h := nextRow (g:=0.000001048040857497) hn he (by unfold Article169.A97N03.Good; decide +kernel)
    (by decide) Article169.A96N03.num15 (by decide +kernel)
  rw [show (0.1035127921289331:ℝ) = ((0.1035127921289331:ℚ):ℝ) by norm_num,
    show (0.000001048040857497:ℝ) = ((0.000001048040857497:ℚ):ℝ) by norm_num]
  exact h

private theorem cell16 (hn : threshold ≤ N) (he : Even N) :
    0.0861436465230102 * principal N + 0.000001470257396754 * A94N09.scale N ≤
      BQ16.cross N 1 6 := by
  have h := nextRow (g:=0.000001470257396754) hn he (by unfold Article169.A97N03.Good; decide +kernel)
    (by decide) Article169.A96N03.num16 (by decide +kernel)
  rw [show (0.0861436465230102:ℝ) = ((0.0861436465230102:ℚ):ℝ) by norm_num,
    show (0.000001470257396754:ℝ) = ((0.000001470257396754:ℚ):ℝ) by norm_num]
  exact h

private theorem cell17 (hn : threshold ≤ N) (he : Even N) :
    0.0387930551650369 * principal N + 0.000001222955089312 * A94N09.scale N ≤
      BQ16.cross N 1 7 := by
  have h := nextRow (g:=0.000001222955089312) hn he (by unfold Article169.A97N03.Good; decide +kernel)
    (by decide) Article169.A96N03.num17 (by decide +kernel)
  rw [show (0.0387930551650369:ℝ) = ((0.0387930551650369:ℚ):ℝ) by norm_num,
    show (0.000001222955089312:ℝ) = ((0.000001222955089312:ℚ):ℝ) by norm_num]
  exact h

private theorem cell18 (hn : threshold ≤ N) (he : Even N) :
    0.0071321980260020 * principal N + 0.000000345958297745 * A94N09.scale N ≤
      BQ16.cross N 1 8 := by
  have h := nextRow (g:=0.000000345958297745) hn he (by unfold Article169.A97N03.Good; decide +kernel)
    (by decide) Article169.A96N03.num18 (by decide +kernel)
  rw [show (0.0071321980260020:ℝ) = ((0.0071321980260020:ℚ):ℝ) by norm_num,
    show (0.000000345958297745:ℝ) = ((0.000000345958297745:ℚ):ℝ) by norm_num]
  exact h

private theorem cell19 (hn : threshold ≤ N) (he : Even N) :
    0.0065393678859818 * principal N + 0.000000401096949840 * A94N09.scale N ≤
      BQ16.cross N 1 9 := by
  have h := nextRow (g:=0.000000401096949840) hn he (by unfold Article169.A97N03.Good; decide +kernel)
    (by decide) Article169.A96N03.num19 (by decide +kernel)
  rw [show (0.0065393678859818:ℝ) = ((0.0065393678859818:ℚ):ℝ) by norm_num,
    show (0.000000401096949840:ℝ) = ((0.000000401096949840:ℚ):ℝ) by norm_num]
  exact h

private theorem cell23 (hn : threshold ≤ N) (he : Even N) :
    0.0631741161819107 * principal N + 0.000000540528759416 * A94N09.scale N ≤
      BQ16.cross N 2 3 := by
  have h := nextRow (g:=0.000000540528759416) hn he (by unfold Article169.A97N03.Good; decide +kernel)
    (by decide) Article169.A96N03.num23 (by decide +kernel)
  rw [show (0.0631741161819107:ℝ) = ((0.0631741161819107:ℚ):ℝ) by norm_num,
    show (0.000000540528759416:ℝ) = ((0.000000540528759416:ℚ):ℝ) by norm_num]
  exact h

private theorem cell24 (hn : threshold ≤ N) (he : Even N) :
    0.0596166605494826 * principal N + 0.000000656531549932 * A94N09.scale N ≤
      BQ16.cross N 2 4 := by
  have h := nextRow (g:=0.000000656531549932) hn he (by unfold Article169.A97N03.Good; decide +kernel)
    (by decide) Article169.A96N03.num24 (by decide +kernel)
  rw [show (0.0596166605494826:ℝ) = ((0.0596166605494826:ℚ):ℝ) by norm_num,
    show (0.000000656531549932:ℝ) = ((0.000000656531549932:ℚ):ℝ) by norm_num]
  exact h

private theorem cell25 (hn : threshold ≤ N) (he : Even N) :
    0.0781025155429078 * principal N + 0.000001274546713184 * A94N09.scale N ≤
      BQ16.cross N 2 5 := by
  have h := nextRow (g:=0.000001274546713184) hn he (by unfold Article169.A97N03.Good; decide +kernel)
    (by decide) Article169.A96N03.num25 (by decide +kernel)
  rw [show (0.0781025155429078:ℝ) = ((0.0781025155429078:ℚ):ℝ) by norm_num,
    show (0.000001274546713184:ℝ) = ((0.000001274546713184:ℚ):ℝ) by norm_num]
  exact h

private theorem cell26 (hn : threshold ≤ N) (he : Even N) :
    0.0554247222906996 * principal N + 0.000001792356920880 * A94N09.scale N ≤
      BQ16.cross N 2 6 := by
  have h := nextRow (g:=0.000001792356920880) hn he (by unfold Article169.A97N03.Good; decide +kernel)
    (by decide) Article169.A96N03.num26 (by decide +kernel)
  rw [show (0.0554247222906996:ℝ) = ((0.0554247222906996:ℚ):ℝ) by norm_num,
    show (0.000001792356920880:ℝ) = ((0.000001792356920880:ℚ):ℝ) by norm_num]
  exact h

def actual (N : ℕ) := A86N17.reserve N +
    10.8679245 * BQ16.cross N 0 1 + 10.0754717 * BQ16.cross N 0 2 +
    10.0754717 * BQ16.diag N 1 + 9.2830189 * BQ16.cross N 1 2 +
    8.490566 * BQ16.diag N 2

def unused (N : ℕ) := actual N -
    (12.75860831691546362003173 * principal N + 0.0000941924652430211224339 * A94N09.scale N)

theorem unused_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ unused N := by
  unfold unused actual A86N17.reserve
  linarith only [cell01 hn he,cell02 hn he,cell04 hn he,cell05 hn he,
    cell06 hn he,cell07 hn he,cell08 hn he,cell09 hn he,
    cell010 hn he,shifted11 hn he,cell12 hn he,cell13 hn he,
    cell14 hn he,cell15 hn he,cell16 hn he,cell17 hn he,
    cell18 hn he,cell19 hn he,shifted22 hn he,cell23 hn he,
    cell24 hn he,cell25 hn he,cell26 hn he]

#print axioms unused_nn
end Pair


/-- Upper errors paid by the remaining cells in the old pair allocation.
Only the zero cell still requires an error in the exact ledger. -/
def otherFees (N : ℕ) := 11.6603773 * A80N17.wideErr N -
  11.6595771 * Article169.Next75A17.fee N 0 - A86N17.pairCredit N

theorem otherFees_nn (N : ℕ) : 0 ≤ otherFees N :=
  sub_nonneg.mpr (Article169.A97N03.pair_cap N)

/-- Keep the actual seven terms until they cancel against the seven in
A86N17.rest. Retain the identical ordinary sift and singleton terms. -/
theorem simultaneous (hn : threshold ≤ N) (he : Even N) :
    12.75860831691546362003173 * Article169.Next75A17.base N +
    (12.575244644392431390981935312 / 3 + 0.000002913868158317131 -
      18 * 0.999778930155706 + 0.000000103809630866984) * BE11.base N +
    18 * Book52.sift N ordinary + A94N13.singles N + rateReturn N +
    refund N + Pair.unused N + otherFees N + A86N17.saved N + 11.6595771 * A93N09.excess N +
    0.0000941924652430211224339 * A94N09.scale N -
    21.4327002 * (B76N17.singleErr N + (A80N17.wideErr N + Next75A17.tripleErr N))
    ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * A78N17.plus00 N + A93N09.excess N - Article169.Next75A17.fee N 0 =
      ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
    change _ = BQ16.diag N 0
    unfold A93N09.excess A93N09.benchmark
    ring
  unfold Pair.unused Pair.actual otherFees A86N17.saved A86N17.splitSaving Next75A17.cap Budget64.S
    A78N06.tripleSlack A86N17.rest BE11.base refund seven
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [h00,
    A101N13.singleton_exact hn,Article169.Next75A17.full hn he,
    (Next75A17.pure_bounds hn he).2,
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le]

theorem ledger (hn : threshold ≤ N) (he : Even N) :
    66.84209776400377447501252276 * H N + 66.84209776410881613869272276 * (H N / log N) +
    refund N + Pair.unused N + otherFees N + A86N17.saved N + 11.6595771 * A93N09.excess N + earned N < Budget64.S N := by
  have h := simultaneous hn he
  have hb := A93N16.base_two hn he
  unfold earned rootReturn mixedReturn
  unfold BE11.base at h hb ⊢
  unfold A94N09.scale at h ⊢
  linarith only [h,hb,Article169.Next75A17.base_id N,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


/-- Retain the residuals only above the three bounds already used. -/
def residual (N : ℕ) :=
  (refund N - (0.0000074052848782619 * H N + 0.0000074052848782545 * (H N / log N) + room N)) +
  5.8856815 * (A78N06.tripleSlack N - A101N13.reference N) +
  (A86N17.splitSaving N - 15.5470187 *
    (0.000000100049095652698 * H N + 0.000000100053997652598 * (H N/log N)))

theorem residual_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ residual N := by
  unfold residual A101N13.reference
  linarith only [A101N03.refund_lower hn he,A100N03.slack_residual hn he,
    A93N03.pure_slack hn he]

def extra (N : ℕ) := Pair.unused N + otherFees N + residual N

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N :=
  add_nonneg (add_nonneg (Pair.unused_nn hn he) (otherFees_nn N)) (residual_nn hn he)

/-- This form isolates the gain before any AP or angular transfer. -/
theorem signed_room (hn : threshold ≤ N) (he : Even N) :
    66.8421305352913424463600932126 * H N +
      66.8421305355014471974659913426 * (H N / log N) +
      11.6595771 * A78N17.plus00 N + Rows94.retained N +
      5.8856815 * A100N03.residual N + room N + diagonal N + earned N + extra N <
    Budget64.S N := by
  have h := ledger hn he
  unfold A86N17.saved at h
  unfold Rows94.retained diagonal A94N09.scale extra residual A101N13.reference
  linarith only [h]

/-- Rank101.newCredit already contains cash and room. -/
def recovered (N : ℕ) := bonus N - A101N13.cash N +
  0.0000076592341830227074561 * (H N / log N) + extra N

theorem recovered_pos (hn : threshold ≤ N) (he : Even N) : 0 < recovered N := by
  unfold recovered bonus
  linarith only [A101N13.earned_pos hn he,extra_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    65.49531149397499782501622026 * H N + A98N14.returned N + gain N +
      Rank100.extra N + Rank101.newCredit N + recovered N <
    18 * (D12 N:ℝ) + Rows93.ranks N := by
  unfold A98N14.returned gain Rank100.extra Rank101.newCredit recovered bonus
  linarith only [signed_room hn he,A101N13.net hn,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms simultaneous
#print axioms ledger
#print axioms otherFees_nn
#print axioms residual_nn
#print axioms extra_nn
#print axioms signed_room
#print axioms recovered_pos
#print axioms joint

end Article169.A102N13
