import Quartic93
import A93N06
import A93N09
import A93N12
import A93N15
import A93N16
import A93N17
import A93N20

/-! All moment prices are applied on the same even N. Retain the signed
diagonal, the cost of each switch and the clipped clean-row contribution. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.Best93
open Real Finset Sift Charge55
open A90N18 (Y Y_lt joint_product)
open A92N18 (scored)
open Reverse92 (score)
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)
variable {N : ℕ}

open private Article169.A77N17.new01 Article169.A77N17.new02 Article169.A77N17.new04
  Article169.A77N17.new05 Article169.A77N17.new06 Article169.A77N17.new07 from A77N17
open private Article169.A81N17.mix08 Article169.A81N17.mix09 Article169.A81N17.mix010 from A81N17
open private Article169.A78N06.block_cross from A78N06
open private Article169.Next75A17.base_id from Next75A17
open private Article169.A80N17.expanded from A80N17
open private Article169.A77N06.grid Article169.A77N06.fibers Article169.A77N06.unique_cell
  from A77N06
open private Article169.A90N08.disjoint_tags from A90N08
open private Article169.A85N04.widened from A85N04
open private Article169.Next75A17.fee from Next75A17
theorem pairs_joint (hn : threshold ≤ N) (he : Even N) :
    (0.13259251258216753219 + 0.00091171513405933245) * BE11.base N + 4 * A78N17.plus00 N + 2 * A93N09.excess N -
      3 * A80N17.wideErr N ≤ A90N08.pairs N + BQ16.cross N 0 11 := by
  have hx (j : ℕ) (hj : j ∈ Ico 3 12) := Article169.A78N06.block_cross hj N
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hm := A93N06.mix011 hn he
  unfold BE11.base at hb hm ⊢
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * A78N17.plus00 N + A93N09.excess N - Article169.Next75A17.fee N 0 = BQ16.diag N 0 := by
    unfold A93N09.excess A93N09.benchmark
    ring
  unfold A90N08.pairs
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd]
  linarith only [Article169.Next75A17.base_id N,hb,hm,h00,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,A92N06.mix03 hn he,
    Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,
    Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,
    Article169.A81N17.mix08 hn he,Article169.A81N17.mix09 hn he,Article169.A81N17.mix010 hn he,
    hx 4 (by decide),hx 5 (by decide),hx 6 (by decide),hx 7 (by decide),
    Article169.A90N08.disjoint_tags N,Article169.A85N04.widened N,A93N06.five N]

def anchorCredit (N : ℕ) :=
  2/3 * B76N17.singleErr N + Next75A17.tripleErr N + 2/3 * A93N09.excess N

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.526453129903112892255 * H N + 6.526453129908516893255 * (H N / log N) +
      4/3 * A78N17.plus00 N + anchorCredit N < scored N + BQ16.cross N 0 11 / 3 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hp := P13.hpos (above hn)
  unfold scored anchorCredit
  linarith only [joint_product hn he Y_lt.le,mul_le_mul_of_nonneg_right (A93N17.grid hn) hb,
    A93N17.first hn he,pairs_joint hn he,B90N06.corrected hn he,
    A93N16.base_two hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

def reserve (N : ℕ) :=
  Best92.reserve N + anchorCredit N / 2 + 3.2632265649542584466275 * (H N / log N) +
    (A92N08.bill N - Union92.crowded N + A93N20.tailGain N + 2 * A93N20.wingGain N) / 6 +
    A92N05.credit N (E90N02.S N)

theorem reserve_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ reserve N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ A93N20.wingGain N := add_nonneg (A92N16.recovery_nn hn _ _) (A93N20.gain_nn _ _)
  have hx : 0 ≤ A93N20.tailGain N := A93N20.gain_nn _ _
  unfold reserve anchorCredit
  linarith only [Best92.reserve_nn hn,hs,ht,A93N09.excess_nonneg hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),Union92.crowded_le hn,hx,hw,
    A92N05.credit_nn hn (E90N02.S N)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76655270598552022697 * H N + reserve N) + 2 * H N / 10^107 < score N := by
  unfold score reserve Best92.reserve
  have h := anchor hn he
  unfold scored at h
  have hc := A93N12.core_credit hn he
  unfold A92N05.coeff at hc
  linarith only [h,Union92.combined hn,A93N15.short_bound hn he,B90N08.cross_lower hn he,
    A93N20.wing_signed hn he,hc,A93N20.tail_bound hn he,Quartic93.fourth hn he,P13.hpos (above hn)]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.76655270598552022697 * H N + reserve N + paid N Y / 2 < ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

def credit (N : ℕ) := reserve N + paid N Y / 2 + ((spare N).card:ℝ)

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N :=
  add_nonneg (add_nonneg (reserve_nn hn he) (div_nonneg (B90N05.paid_nn N Y) (by norm_num)))
    (Nat.cast_nonneg _)

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76655270598552022697 * H N + credit N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold credit
  linarith only [h,clean hn he]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76655270598552022697 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,credit_nn hn he]

#print axioms pairs_joint
#print axioms anchor
#print axioms lower
#print axioms signed
#print axioms chen
end Article169.Best93
