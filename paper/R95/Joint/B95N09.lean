import A95N02
import A95N06
import A95N07
import A95N08
import A95N09
import A95N10
import A95N15
import A95N16
import A95N17
import A95N20
import High95

/-! Price the two orientations in the edge box once. Retain the
unused rows and combine the independent D12 improvements before splitting. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.B95N09
open Finset Real
open A90N18 (Y)
open A92N18 (scored)
open Reverse92 (score)
open Best93 (anchorCredit reserve credit)
open B90N16 (spare)
open B90N07 (cleanTwo)
open A95N16 (earned)
open A95N17 (higher unusedPrice)
open A94N09 (scale scale_ge)
open private Article169.Next75A17.fee from Next75A17
variable {N : ℕ}

/-- Only the eleventh price is changed. The first ten are actual counts. -/
theorem pairs (hn : threshold ≤ N) (he : Even N) :
    0.1335124925132254668117 * BE11.base N + 4 * A78N17.plus00 N + 2 * A93N09.excess N -
      3 * A80N17.wideErr N + 6 * earned N ≤ A90N08.pairs N + BQ16.cross N 0 11 := by
  have h00 : 0.01651472386280223624 * BE11.base N +
      2 * A78N17.plus00 N + A93N09.excess N - Article169.Next75A17.fee N 0 = BQ16.diag N 0 := by
    unfold A93N09.excess A93N09.benchmark BE11.base
    ring
  unfold A90N08.pairs earned
  linarith only [A95N06.Edge.mix011 hn he,A92N06.cell_le (N:=N) 11 (by decide),
    h00,A93N09.fee_le N]

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.52648880220538651360 * H N + 6.52648880221028651460 * (H N / log N + higher N) +
      4/3 * A78N17.plus00 N + anchorCredit N + 2 * unusedPrice N + 2 * earned N <
      scored N + BQ16.cross N 0 11 / 3 := by
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hh (j : ℕ) : 0 ≤ H N / log N ^ j := by positivity
  unfold scored Best93.anchorCredit unusedPrice higher
  linarith only [A95N17.joint_cut hn he,pairs hn he,B90N06.corrected hn he,
    A93N16.base_six hn he,hp,div_nonneg hp.le hl,hh 2,hh 3,hh 4,hh 5]

def recovered (N : ℕ) :=
  (B90N08.cross N - 0.00000279766423 * H N) / 36 +
  (0.0126477690065025354 * H N - (7 * Quartic70.fourth N + A92N08.bill N)) / 6

theorem recovered_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ recovered N := by
  unfold recovered
  linarith only [A95N15.loss hn he, B90N08.cross_lower hn he]

def extra (N : ℕ) := A95N17.extra N + A95N20.gain N + recovered N +
  0.000007696815 * (H N / log N)

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N := by
  unfold extra
  linarith only [recovered_nn hn he,A95N17.extra_nn hn he,A95N20.gain_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76657999646470980 * H N + reserve N + earned N + extra N) +
      2 * H N / 10^107 < score N := by
  unfold score Best93.reserve Best92.reserve extra recovered A95N17.extra A95N20.gain
  have h := anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hh : 0 ≤ higher N := by unfold higher; positivity
  linarith only [h,Union92.combined hn,A95N20.switch_total hn he,
    hp,div_nonneg hp.le hl,hh]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76657999646470980 * H N + credit N + earned N + extra N < (D12 N:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.766581330037182218 * H N + extra N < (D12 N:ℝ) := by
  linarith only [signed hn he,A94N09.credit_floor hn,(A95N09.diagonal_gain hn he).1,
    A95N16.earned_floor hn he,scale_ge hn,P13.hpos (above hn)]

#print axioms pairs
#print axioms anchor
#print axioms extra_nn
#print axioms signed
#print axioms chen

open A90N09 (edge)
open A90N09.Coupled (band)
open A90N09.Joint (mass)
open A94N19 (model correction)
open A94N20 (coeff massCap excCap densitySave)
open B90N09 (box)
open A95N02 (far near other)
open A93N10 (hits)

/-- Capacity measured in units of N / log N, at the unchanged edge. -/
def vol : ℝ := 0.71335560217134232439559586532834400001
def exceptional (N : ℕ) := excCap * CN N / log N
def volumeGap (N : ℕ) :=
  (mass N + exceptional N) * (vol * ((N:ℝ) / log N) - (box N).card)
def conductorGap (N : ℕ) := exceptional N * (box N).card - correction N
def edgeSaving (N : ℕ) := vol * densitySave N + volumeGap N + conductorGap N

theorem volume (hn : threshold ≤ N) :
    ((box N).card:ℝ) ≤ vol * ((N:ℝ) / log N) := by
  have h : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  refine (C89N05.region_card hn (a:=edge) (by norm_num [edge]) (by norm_num [edge])).trans
    (mul_le_mul_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)))
  unfold vol
  linarith only [h,A93N08.edge_log]

theorem volumeGap_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ volumeGap N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hm : 0 ≤ mass N := by
    rw [A93N19.decompose hn]
    exact add_nonneg (le_trans (by positivity) (A93N19.base hn he)) (A93N19.extra_nn hn he)
  exact mul_nonneg (by unfold exceptional excCap; positivity) (sub_nonneg.mpr (volume hn))

theorem conductorGap_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ conductorGap N := by
  apply sub_nonneg.mpr
  have h := A90N09.Joint.Flex.exceptional_cost (band N) (band N) hn he
  unfold exceptional excCap correction
  rw [div_eq_mul_one_div (8.000000000000000015:ℝ) (10^40)]
  exact h

theorem edgeSaving_floor (hn : threshold ≤ N) (he : Even N) :
    vol * densitySave N ≤ edgeSaving N := by
  unfold edgeSaving
  linarith only [volumeGap_nn hn he,conductorGap_nn hn he]

theorem edgeSaving_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ edgeSaving N :=
  (mul_nonneg (by norm_num [vol]) (A94N20.densitySave_nn hn he)).trans (edgeSaving_floor hn he)

theorem model_price (N : ℕ) : model N + edgeSaving N = coeff * vol * H N := by
  unfold model edgeSaving volumeGap conductorGap exceptional densitySave coeff H
  ring

/-- The Euler and geometric terms apply simultaneously, including the
signed conductor contribution. The box uses the original R90 edge. -/
theorem mass_bound (hn : threshold ≤ N) (he : Even N) :
    B90N09.mass N + B90N03.unused N + edgeSaving N <
      5.706844817370738595393040715321582 * H N := by
  have h := model_price N
  unfold coeff massCap excCap vol at h
  have ht := (abs_le.mp (A95N08.error_bound hn he)).2
  unfold A95N08.error at ht
  linarith only [ht,h,A95N08.gross_eq hn,P13.hpos (above hn)]

/-- Each far squarefree semiprime consumes exactly two negative rows.
The prime remainder is accounted for by the D12 split. -/
def refund (N : ℕ) :=
  (((other N).card:ℝ) + B90N03.falsePlus N + B90N03.unused N + edgeSaving N)/2 +
    (hits N).card

theorem refund_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ refund N := by
  have hf := B90N03.falsePlus_nn N
  have hu := B90N03.unused_nn hn
  have hs := edgeSaving_nn hn he
  unfold refund
  positivity

theorem two_price (hn : threshold ≤ N) (he : Even N) :
    ((far N).card:ℝ) + (B b170 N:ℝ) + refund N <
      2.853422408685369297696520357660792 * H N := by
  unfold refund
  linarith only [A95N02.account hn,A93N10.bad_exact hn,(A93N10.defect_bounds hn).2,
    mass_bound hn he,P13.hpos (above hn)]

theorem far_signed (hn : threshold ≤ N) (he : Even N) :
    ((far N).card:ℝ) + refund N + credit N + earned N + extra N <
      2.086842412220659497696520357660792 * H N + (D b170 N:ℝ) := by
  have hc := signed hn he
  rw [P01.split b170,Nat.cast_add] at hc
  linarith only [hc,two_price hn he]

theorem far_margin (hn : threshold ≤ N) (he : Even N) :
    ((far N).card:ℝ) + refund N + extra N <
      2.08684107864818707970 * H N + (D b170 N:ℝ) := by
  have hc := chen hn he
  rw [P01.split b170,Nat.cast_add] at hc
  linarith only [hc,two_price hn he,P13.hpos (above hn)]

theorem far_failure (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    ((far N).card:ℝ) + refund N + extra N < 2.08684451790618707970 * H N := by
  linarith only [far_margin hn he,hd]

#print axioms edgeSaving_nn
#print axioms mass_bound
#print axioms two_price
#print axioms refund_nn
#print axioms far_signed
#print axioms far_margin
#print axioms far_failure

/-- Comparison with the old far bound, retaining the complete old
leftOver including its original switch prices. -/
theorem upgrade (hn : threshold ≤ N) (he : Even N) :
    ((far N).card:ℝ) + A95N02.leftOver N + 0.000018111163142836 * H N +
      edgeSaving N / 2 + A95N17.extra N + recovered N +
      0.000007696815 * (H N / log N) <
    2.0868591898113299159465203576608 * H N + (D b170 N:ℝ) := by
  have ht := far_margin hn he
  unfold refund extra A95N20.gain at ht
  unfold A95N02.leftOver
  rw [Best94.gain,A95N20.reprice]
  unfold coeff massCap excCap A94N20.tailVol A94N20.wingVol A95N20.tailVol A95N20.wingVol
  linarith only [ht,P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

open A95N07 (bad large good high)
open Square94 (part)

/-- Retain the full residual above the old certified ticket refund.
A small error is included because the old certificate allows this error. -/
def residual (N : ℕ) :=
  (B90N03.unused N + H N / 10^99 - A93N08.rebate N - A94N08.bonus N) / 2
def badCredit (N : ℕ) := A95N07.reserve N + residual N + edgeSaving N / 2 +
    (hits N).card + extra N

theorem residual_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ residual N := by
  unfold residual
  linarith only [A94N08.bonus_le hn he]

theorem badCredit_floor (hn : threshold ≤ N) (he : Even N) :
    A95N07.reserve N + vol * densitySave N / 2 + (hits N).card + extra N ≤ badCredit N := by
  unfold badCredit
  linarith only [residual_nn hn he,edgeSaving_floor hn he]

theorem badCredit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ badCredit N := by
  have hd := A94N20.densitySave_nn hn he
  have hx := extra_nn hn he
  have hs := A95N07.reserve_nn hn
  refine le_trans ?_ (badCredit_floor hn he)
  unfold vol
  positivity

/-- Two choices of the switched set partition the same minus rows.
This equality prevents spending the overlap twice. -/
theorem exchange (hn : threshold ≤ N) :
    2 * ((large N).card:ℝ) + (A95N07.other N).card =
      2 * ((far N).card:ℝ) + (other N).card := by
  have h := card_sdiff_add_card_eq_card (A95N07.cells_sub hn)
  have k := card_sdiff_add_card_eq_card (show A95N02.switched N ⊆ B90N03.minusRows N
    from filter_subset _ _)
  rw [A95N07.doubled hn] at h
  rw [A95N02.switch_exact hn] at k
  unfold A95N07.other other
  exact_mod_cast (show 2 * (large N).card + (B90N03.minusRows N \ A95N07.cells N).card =
    2 * (far N).card + (B90N03.minusRows N \ A95N02.switched N).card by omega)

theorem bad_margin (hn : threshold ≤ N) (he : Even N) :
    ((bad N).card:ℝ) + badCredit N <
      2.08684107864818707971 * H N + (D b170 N:ℝ) := by
  have h := far_margin hn he
  unfold refund at h
  unfold badCredit A95N07.reserve residual
  linarith only [h,exchange hn,A95N07.tiny_loss hn,P13.hpos (above hn)]

theorem bad_failure (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    ((bad N).card:ℝ) + badCredit N < 2.08684451790618707971 * H N := by
  linarith only [bad_margin hn he,hd]

/-- The reverse triple refund is retained only on its own side. -/
theorem high_bound (hn : threshold ≤ N) (he : Even N) :
    high N + A95N10.refund N < 6.4281969277740177009 * H N := by
  unfold high
  rw [show Icc (3:ℕ) 6 = {3,4,5,6} by decide,sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton]
  linarith only [A95N10.upper hn he,High95.four hn he,High95.five hn he,High95.six hn he,
    P13.hpos (above hn)]

def room (N : ℕ) :=
  0.5185767457606211852498 * H N + Composite94.credit N / 2 + A95N10.refund N

theorem part2_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (room N - (part N 2).card) < (D b170 N:ℝ) := by
  have hs := Square94.margin hn he
  rw [A95N07.split hn,Square94.limit] at hs
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show bad N ⊆ part N 2 from filter_subset _ _))
  rw [Nat.cast_add] at h
  change ((good N).card:ℝ) + (bad N).card = _ at h
  unfold room
  linarith only [hs,h,high_bound hn he]

/-- The maximum keeps both tests without adding overlapping counts. -/
theorem split_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      max (room N - (part N 2).card)
        (((bad N).card:ℝ) + badCredit N - 2.08684451790618707971 * H N) < (D b170 N:ℝ) := by
  rw [← max_add_add_left,max_lt_iff]
  exact ⟨part2_margin hn he,by linarith only [bad_margin hn he]⟩

theorem reduced (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Composite94.credit N / 2 + A95N10.refund N + badCredit N -
      1.5682677721455658944602 * H N - (good N).card) / 2 < (D b170 N:ℝ) := by
  have h := Square94.margin hn he
  rw [A95N07.split hn,Square94.limit] at h
  linarith only [h,high_bound hn he,bad_margin hn he]

#print axioms upgrade
#print axioms badCredit_floor
#print axioms badCredit_nn
#print axioms exchange
#print axioms bad_margin
#print axioms bad_failure
#print axioms high_bound
#print axioms part2_margin
#print axioms split_margin
#print axioms reduced

/- The decimal cut 0.41177 is strictly inside the original box. Carry
the full payment on the difference when returning to the original cut. -/
open A88N05 (abovePrimes region)
open A90N09.Joint (payment weight)
def inner (N : ℕ) := region (abovePrimes N 0.41177) (abovePrimes N 0.41177) N
def stripPay (N : ℕ) := ∑ x ∈ box N \ inner N, payment N (weight N) x
def innerVol : ℝ := 0.713306173676054691660732701686731

theorem inner_sub (hn : threshold ≤ N) : inner N ⊆ box N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hs : abovePrimes N 0.41177 ⊆ band N := by
    intro p hp
    obtain ⟨hr,pr,hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hr,pr,lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hN
      (by norm_num [edge] : edge ≤ 0.41177)) hl⟩
  exact filter_subset_filter _ (product_subset_product hs hs)

theorem inner_volume (hn : threshold ≤ N) :
    ((inner N).card:ℝ) ≤ innerVol * ((N:ℝ)/log N) := by
  have hx : log ((1-0.41177)/0.41177) ≤ 0.35665308683802734583036635084336549 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.41177) (by norm_num) 24
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have h : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  refine (C89N05.region_card hn (a:=0.41177) (by norm_num) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)))
  unfold innerVol
  linarith only [hx,h]

theorem inner_mass (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ inner N, payment N (weight N) x) + innerVol * densitySave N <
      5.706449389408437533515 * H N := by
  have hs := Annulus94.support_sub hn (a:=0.41177) (by norm_num)
  have h := (abs_le.mp (Annulus94.upper_approx hn he hs hs
    (A88N05.band_above hn (by norm_num)))).2
  change (∑ x ∈ inner N, payment N (weight N) x) - mass N * (inner N).card ≤
    Annulus94.epsilon N * (inner N).card + H N / 10^241 at h
  have ht := A95N20.High.price hn he (inner_volume hn)
  unfold coeff massCap excCap innerVol at ht
  unfold innerVol
  linarith only [h,ht,P13.hpos (above hn)]

def stripBonus (N : ℕ) :=
  max 0 (0.000395427962301061878 * H N + innerVol * densitySave N - stripPay N - edgeSaving N)

theorem mass_split (hn : threshold ≤ N) (he : Even N) :
    B90N09.mass N + B90N03.unused N + edgeSaving N + stripBonus N <
      5.706844817370738595393040715321582 * H N := by
  have h := A95N08.gross_eq hn
  unfold A95N08.gross at h
  rw [← sum_sdiff (f:=payment N (weight N)) (inner_sub hn)] at h
  rw [stripBonus,← max_add_add_left,max_lt_iff,add_zero]
  refine ⟨mass_bound hn he,?_⟩
  unfold stripPay
  linarith only [h,inner_mass hn he,P13.hpos (above hn)]

theorem bad_split (hn : threshold ≤ N) (he : Even N) :
    ((bad N).card:ℝ) + badCredit N + stripBonus N / 2 <
      2.08684107864818707971 * H N + (D b170 N:ℝ) := by
  have hc := chen hn he
  rw [P01.split b170,Nat.cast_add] at hc
  unfold badCredit A95N07.reserve residual
  linarith only [hc,exchange hn,A95N07.tiny_loss hn,A95N02.account hn,
    A93N10.bad_exact hn,(A93N10.defect_bounds hn).2,mass_split hn he,P13.hpos (above hn)]

#print axioms inner_mass
#print axioms mass_split
#print axioms bad_split
end Article169.B95N09
