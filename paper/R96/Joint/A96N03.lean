import Rows95

/-! Refine the existing cell contributions of the signed row bound using
the R94 quadrature on both axes. Keep the diagonal loss and joint error. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 70000000
open scoped Classical
namespace Article169.A96N03
open Finset Real Sift Charge55
open A94N09 (scale scale_ge)
open A95N09.Pool (uplift)
open private Article169.R66A14.edge Article169.R66A14.x0 from R66A14
open private Article169.A81N17.coeff Article169.A81N17.pair from A81N17
open private Article169.BQ16.keys Article169.BQ16.inject Article169.BQ16.diag_eq from Route60.Q16
open private Article169.Next75A17.base Article169.Next75A17.base_id
  Article169.Next75A17.base_pos Article169.Next75A17.price Article169.Next75A17.same
  Article169.Next75A17.band1 Article169.Next75A17.band2 from Next75A17
open private Article169.A94N06.Rect.bands Article169.A94N06.Rect.quad
  Article169.A94N06.Rect.quick Article169.A94N06.Rect.quick_eq
  Article169.A94N06.Rect.pairMass Article169.A94N06.Rect.rectangle from A94N06
open private Article169.B76N06.cross_eq from B76N06
open private Article169.A77N17.deficit Article169.A77N17.pairMass from A77N17
open private Article169.A80N17.cellErr from A80N17
local notation "ed" => Article169.R66A14.edge
local notation "cellErr" => Article169.A80N17.cellErr
variable {N i j : ℕ}

open private Article169.BQ16.acts Article169.BQ16.apart Article169.BQ16.cross_eq from Route60.Q16
open private Article169.BQ11.early Article169.BQ11.product_eq from Route60.Q11
open private Article169.Next75A17.fee Article169.Next75A17.fee_bound
  Article169.Next75A17.crossTag Article169.Next75A17.digit from Next75A17

local notation "keys" => Article169.BQ16.keys
local notation "digit" => Article169.Next75A17.digit
local notation "fee" => Article169.Next75A17.fee
local notation "base" => Article169.Next75A17.base

private def gridRate (i j : ℕ) : ℚ := 12.9023388 * Article169.A94N06.Rect.quad i (fun a ↦ Article169.A94N06.Rect.quad j (Article169.A94N06.Rect.quick a))
set_option maxHeartbeats 900000000 in
private theorem num19 : 0.0065393678859818 ≤ gridRate 1 9 := by decide +kernel
set_option maxHeartbeats 900000000 in
private theorem num18 : 0.0071321980260020 ≤ gridRate 1 8 := by decide +kernel
set_option maxHeartbeats 900000000 in
private theorem num17 : 0.0387930551650369 ≤ gridRate 1 7 := by decide +kernel
set_option maxHeartbeats 900000000 in
private theorem num16 : 0.0861436465230102 ≤ gridRate 1 6 := by decide +kernel
set_option maxHeartbeats 900000000 in
private theorem num15 : 0.1035127921289331 ≤ gridRate 1 5 := by decide +kernel
set_option maxHeartbeats 900000000 in
private theorem num14 : 0.0745425406519775 ≤ gridRate 1 4 := by decide +kernel
set_option maxHeartbeats 900000000 in
private theorem num13 : 0.0768391486211847 ≤ gridRate 1 3 := by decide +kernel
set_option maxHeartbeats 900000000 in
private theorem num26 : 0.0554247222906996 ≤ gridRate 2 6 := by decide +kernel
set_option maxHeartbeats 900000000 in
private theorem num25 : 0.0781025155429078 ≤ gridRate 2 5 := by decide +kernel
set_option maxHeartbeats 900000000 in
private theorem num24 : 0.0596166605494826 ≤ gridRate 2 4 := by decide +kernel
set_option maxHeartbeats 900000000 in
private theorem num23 : 0.0631741161819107 ≤ gridRate 2 3 := by decide +kernel
set_option maxHeartbeats 900000000 in
private theorem num12 : 0.1620824699587761 ≤ gridRate 1 2 := by decide +kernel
set_option maxHeartbeats 900000000 in
private theorem num11 : 0.1876438719521205 ≤ gridRate 1 1 := by decide +kernel
set_option maxHeartbeats 900000000 in
private theorem num22 : 0.1368334717330414 ≤ gridRate 2 2 := by decide +kernel
private theorem price_mass (hn : threshold ≤ N) (he : Even N)
    (hi : i < 11) (hj : j < 11) (hu : ed (i+1) + ed (j+1) ≤ 0.325)
    (hne : i ≠ j) {B : ℚ} (hB : B ≤ gridRate i j) :
    (B:ℝ) * base N ≤ ∑ t ∈ keys N i j,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr hB
  unfold gridRate at h
  rw [show Article169.A94N06.Rect.quick = Article169.A81N17.coeff from
    funext fun a ↦ funext (Article169.A94N06.Rect.quick_eq a)] at h
  rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
  refine (mul_le_mul_of_nonneg_right h (Article169.Next75A17.base_pos N he)).trans ?_
  rw [mul_right_comm,Article169.Next75A17.base_id,Article169.BQ16.keys,
    sum_image (Article169.BQ16.inject hne N),sum_product]
  refine (mul_le_mul_of_nonneg_left (Article169.A94N06.Rect.rectangle hn
    (mem_range.mpr hi) (mem_range.mpr hj) hu) (Article169.R66A14.x0 he)).trans ?_
  unfold Article169.A94N06.Rect.pairMass
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun q hq ↦ Article169.A81N17.pair hn he hi hj hu hne hp hq

private theorem off (hn : threshold ≤ N) (he : Even N)
    (hi : i < 11) (hj : j < 11) (hu : ed (i+1) + ed (j+1) ≤ 0.325)
    (hne : i ≠ j) {B : ℚ} (hB : B ≤ gridRate i j) :
    (B:ℝ) * base N - cellErr N i j ≤ BQ16.cross N i j := by
  rw [Article169.B76N06.cross_eq (hi.trans (by decide)) (hj.trans (by decide)) hne]
  have hm := price_mass hn he hi hj hu hne hB
  unfold Article169.A80N17.cellErr
  refine (sub_le_sub hm le_rfl).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

theorem mix19 (hn : threshold ≤ N) (he : Even N) :
    0.0065393678859818 * base N - cellErr N 1 9 ≤ BQ16.cross N 1 9 := by
  rw [show (0.0065393678859818:ℝ) = ((0.0065393678859818:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) (by decide) num19

theorem mix18 (hn : threshold ≤ N) (he : Even N) :
    0.0071321980260020 * base N - cellErr N 1 8 ≤ BQ16.cross N 1 8 := by
  rw [show (0.0071321980260020:ℝ) = ((0.0071321980260020:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) (by decide) num18

theorem mix17 (hn : threshold ≤ N) (he : Even N) :
    0.0387930551650369 * base N - cellErr N 1 7 ≤ BQ16.cross N 1 7 := by
  rw [show (0.0387930551650369:ℝ) = ((0.0387930551650369:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) (by decide) num17

theorem mix16 (hn : threshold ≤ N) (he : Even N) :
    0.0861436465230102 * base N - cellErr N 1 6 ≤ BQ16.cross N 1 6 := by
  rw [show (0.0861436465230102:ℝ) = ((0.0861436465230102:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) (by decide) num16

theorem mix15 (hn : threshold ≤ N) (he : Even N) :
    0.1035127921289331 * base N - cellErr N 1 5 ≤ BQ16.cross N 1 5 := by
  rw [show (0.1035127921289331:ℝ) = ((0.1035127921289331:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) (by decide) num15

theorem mix14 (hn : threshold ≤ N) (he : Even N) :
    0.0745425406519775 * base N - cellErr N 1 4 ≤ BQ16.cross N 1 4 := by
  rw [show (0.0745425406519775:ℝ) = ((0.0745425406519775:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) (by decide) num14

theorem mix13 (hn : threshold ≤ N) (he : Even N) :
    0.0768391486211847 * base N - cellErr N 1 3 ≤ BQ16.cross N 1 3 := by
  rw [show (0.0768391486211847:ℝ) = ((0.0768391486211847:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) (by decide) num13

theorem mix26 (hn : threshold ≤ N) (he : Even N) :
    0.0554247222906996 * base N - cellErr N 2 6 ≤ BQ16.cross N 2 6 := by
  rw [show (0.0554247222906996:ℝ) = ((0.0554247222906996:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) (by decide) num26

theorem mix25 (hn : threshold ≤ N) (he : Even N) :
    0.0781025155429078 * base N - cellErr N 2 5 ≤ BQ16.cross N 2 5 := by
  rw [show (0.0781025155429078:ℝ) = ((0.0781025155429078:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) (by decide) num25

theorem mix24 (hn : threshold ≤ N) (he : Even N) :
    0.0596166605494826 * base N - cellErr N 2 4 ≤ BQ16.cross N 2 4 := by
  rw [show (0.0596166605494826:ℝ) = ((0.0596166605494826:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) (by decide) num24

theorem mix23 (hn : threshold ≤ N) (he : Even N) :
    0.0631741161819107 * base N - cellErr N 2 3 ≤ BQ16.cross N 2 3 := by
  rw [show (0.0631741161819107:ℝ) = ((0.0631741161819107:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) (by decide) num23

theorem mix12 (hn : threshold ≤ N) (he : Even N) :
    0.1620824699587761 * base N - fee N 5 ≤ BQ16.cross N 1 2 := by
  have hs : keys N 1 2 ⊆ Next75A17.rows N := by
    intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    apply mem_union_left
    refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr ⟨p,q,Article169.BQ16.apart (by decide : 1 ≠ 2) hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h | h
    · rw [h]; exact Article169.BQ11.early (by decide : 1 < 3) hp
    · rw [mem_singleton.mp h]; exact Article169.BQ11.early (by decide : 2 < 3) hq
  have herr := Article169.Next75A17.fee_bound hs (Article169.Next75A17.crossTag N (by decide : 1 ≠ 2))
  have hm := price_mass hn he (by decide) (by decide) (by decide +kernel) (by decide) num12
  rw [Article169.BQ16.cross_eq (by decide : 1 < 3) (by decide : 2 < 3) (by decide),
    show (0.1620824699587761:ℝ) = ((0.1620824699587761:ℚ):ℝ) by norm_num]
  refine (sub_le_sub hm herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem diag (hn : threshold ≤ N) (he : Even N) (hi : i < 3)
    (hu : ed (i+1) + ed (i+1) ≤ 0.325) {L U B T : ℚ} (ht : T ≤ gridRate i i)
    (hm : (L:ℝ) ≤ Z10.layer (J12a.band N i) 2)
    (hu' : (BL09.width i ^ 2 - T / 12.9023388) / 2 ≤ U)
    (hc : 0 ≤ 0.9999999999 * L - U ∧ B ≤ 12.9023388 * (0.9999999999 * L - U)) :
    (B:ℝ) * base N - fee N (digit i + digit i) ≤ BQ16.diag N i := by
  rw [Article169.BQ16.diag_eq N hi]
  refine Article169.Next75A17.price hn he (Article169.Next75A17.same N i) ?_ hm ?_ hc
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BQ11.early hi (hs hx),hc⟩
  · have hr := Article169.A94N06.Rect.rectangle hn (mem_range.mpr (by omega : i < 11)) (mem_range.mpr (by omega : i < 11)) hu
    have hT := (Rat.cast_le (K:=ℝ)).mpr ht
    have hU := (Rat.cast_le (K:=ℝ)).mpr hu'
    unfold gridRate at hT
    rw [show Article169.A94N06.Rect.quick = Article169.A81N17.coeff from
      funext fun a ↦ funext (Article169.A94N06.Rect.quick_eq a)] at hT
    norm_num only [Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,Rat.cast_div,
      Rat.cast_ofNat,Rat.cast_ofScientific] at hT hU
    have hD := Article169.A77N17.deficit hn hi
    rw [show Article169.A77N17.pairMass N i i = Article169.A94N06.Rect.pairMass N i i from rfl] at hD
    linarith only [hD,hr,hT,hU]

theorem mix11 (hn : threshold ≤ N) (he : Even N) :
    0.0938219346500962 * base N - fee N 2 ≤ BQ16.diag N 1 := by
  rw [show (0.0938219346500962:ℝ) = ((0.0938219346500962:ℚ):ℝ) by norm_num]
  refine diag (i := 1) (B := 0.0938219346500962) hn he (by decide) (by decide +kernel)
    (L := 0.0083664901118996969738252) (U := 0.0010947902972202061) num11 ?_ (by decide +kernel) (by decide +kernel)
  exact le_trans (by norm_num) (BD11.pair_lower hn (filter_subset _ _) (by norm_num)
    (Article169.Next75A17.band1 hn))
theorem mix22 (hn : threshold ≤ N) (he : Even N) :
    0.0684167353509757 * base N - fee N 8 ≤ BQ16.diag N 2 := by
  rw [show (0.0684167353509757:ℝ) = ((0.0684167353509757:ℚ):ℝ) by norm_num]
  refine diag (i := 2) (B := 0.0684167353509757) hn he (by decide) (by decide +kernel)
    (L := 0.0069912743741005131585207) (U := 0.0016886128628404715) num22 ?_ (by decide +kernel) (by decide +kernel)
  exact le_trans (by norm_num) (BD11.pair_lower hn (filter_subset _ _) (by norm_num)
    (Article169.Next75A17.band2 hn))
#print axioms mix26
#print axioms mix12
#print axioms mix11
#print axioms mix22

open private Article169.A95N09.Pool.cell Article169.A95N09.Pool.unit
  Article169.A95N09.Pool.base_floor Article169.A95N09.Pool.fee_nn
  Article169.A95N09.price from A95N09
open private Article169.A81N17.cell_nn from A81N17

theorem reserve_price (hn : threshold ≤ N) (he : Even N) :
    0.0002491855145 * Article169.Next75A17.base N + 0.000024654940 * scale N + 4.114507205195760394929 * Article169.Next75A17.base N -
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
  have h4 := Article169.A95N09.Pool.cell hn he 4 (by decide)
  have h5 := Article169.A95N09.Pool.cell hn he 5 (by decide)
  have h6 := Article169.A95N09.Pool.cell hn he 6 (by decide)
  have h7 := Article169.A95N09.Pool.cell hn he 7 (by decide)
  have h8 := Article169.A95N09.Pool.cell hn he 8 (by decide)
  have h9 := Article169.A95N09.Pool.cell hn he 9 (by decide)
  have h10 := Article169.A95N09.Pool.cell hn he 10 (by decide)
  norm_num [Article169.A95N09.Pool.unit,Article169.A95N09.price,List.getD] at h4 h5 h6 h7 h8 h9 h10
  have hf := Article169.A81N17.cell_nn N
  linarith only [Article169.Next75A17.base_pos N he,h4,h5,h6,h7,h8,h9,h10,hf 0 8,hf 0 9,hf 0 10,
    Article169.A95N09.Pool.fee_nn N 14,Article169.A95N09.Pool.fee_nn N 15,Article169.A95N09.Pool.fee_nn N 16,Article169.A95N09.Pool.fee_nn N 17,scale_ge hn,P13.hpos (above hn),
    mix14 hn he,mix15 hn he,
    mix16 hn he,mix24 hn he,mix25 hn he,
    mix17 hn he,mix26 hn he,
    mix18 hn he,mix13 hn he,
    mix23 hn he,mix19 hn he]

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

open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open A79N17 (singleCredit singleCredit_nonneg single_price)
open A80N17 (wideErr)

private theorem biasedCore (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    12.7583508066517240799894 * Article169.Next75A17.base N +
      (12.575244644392431390981935312 / 3 + 0.000002913868158317131) * (T09.X N * Q11.density (small N ordinary)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + A94N09.Pool.gain N + uplift N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N + A93N09.excess N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    by change _ ≤ BQ16.diag N 0; unfold A93N09.excess benchmark; exact le_of_eq (by ring)
  have h1 := Article169.A95N09.Pool.cell hn he 1 (by decide)
  have h2 := Article169.A95N09.Pool.cell hn he 2 (by decide)
  norm_num [Article169.A95N09.Pool.unit,Article169.A95N09.price,List.getD] at h1 h2
  unfold A94N09.Pool.gain uplift
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack rest
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [reserve_price hn he,h00,h1,h2,
    Article169.A95N09.Pool.fee_nn N 1, Article169.A95N09.Pool.fee_nn N 4,Article169.A95N09.Pool.base_floor hn he,scale_ge hn,P13.hpos (above hn),
    mix11 hn he, mix12 hn he, mix22 hn he,
    Article169.A94N03.side_explicit_local hn he, Article169.A94N03.tri01_local hn he, Article169.A94N03.tri10_local hn he,
    Article169.A94N03.cube1_local hn he, Article169.A94N03.tri12_local hn he, Article169.A94N03.tri20_local hn he, Article169.A94N03.tri21_local hn he,
    root a hn he, singleton_price hn he, Article169.Next75A17.full hn he,
    (Next75A17.pure_bounds hn he).2,
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem biased (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.841744719715832145 * (H N + 0.999999999999 * (H N / log N)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + A94N09.Pool.gain N + uplift N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h := biasedCore a hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, D89N01.Density.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


theorem settled (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.841744719715832145 * (H N + 0.999999999999 * (H N / log N)) + saved N + 11.6595771 * A93N09.excess N + A94N09.Pool.gain N + uplift N -
      1.050416636802e-10 * H N - 18.00000000000018 * A85N12.full a -
      3.432700200000214327002 * A85N12.hard a ≤ Budget64.S N := by
  unfold saved splitSaving
  linarith only [biased a hn he,joint_error a hn he,P13.hpos (above hn)]

theorem ledger (hn : threshold ≤ N) (he : Even N) :
    66.841744719604004481 * H N + 66.841744719648990398 * (H N / log N) +
      saved N + 11.6595771 * A93N09.excess N + A94N09.Pool.gain N + uplift N < Budget64.S N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have ht := settled a hn he
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  unfold A85N12.full at ht
  have hp := P13.hpos (above hn)
  linarith only [ht,ha,hm,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms reserve_price
#print axioms ledger

open Angle Tables Pricing
open Rows94 (retained retained_nn)
theorem signed_full (hn : threshold ≤ N) (he : Even N) :
    66.841759986985110306 * H N + 66.841759987135159304 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N + uplift N < Budget64.S N := by
  have h := ledger hn he
  unfold A86N17.saved at h
  unfold A93N09.gain retained
  linarith only [h,A95N03.slack hn he,A93N03.pure_slack hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.842056349754110306 * H N < Budget64.S N := by
  have h := signed_full hn he
  unfold A94N09.Pool.gain uplift at h
  linarith only [h,scale_ge hn,(A95N09.diagonal_gain hn he).2,retained_nn hn,
    A78N17.plus_nonneg N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The threshold and predicates agree with Overlap93.fixed_rows. -/
theorem fixed_rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.528019051118139101 ∧
    Budget64.rowFee N < 1.528019051118139101 ∧
    66.842056349754110306 * H N < Budget64.S N := by
  rw [← Nero.e] at hn
  have hp := P13.hpos (above hn)
  have hf : Budget64.rowFee N < 1.528019051118139101 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hf.le,hf,positive hn he⟩

#print axioms signed_full
#print axioms positive
#print axioms fixed_rows

end Article169.A96N03
