import A94N03
import A94N09

/-! Reassemble the pooled lower bound, pricing the single, mixed-pair
and triple terms in the same identity before dropping any errors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 70000000
open scoped Classical
namespace Article169.Rows94
open Finset Real Sift Charge55
variable {N : ℕ}
open A94N03 (singleton_price)
open A94N09 (scale_ge)
open private Article169.A94N09.Pool.reserve_price Article169.A94N09.Pool.cell
  Article169.A94N09.Pool.unit Article169.A94N09.Pool.fee_nn Article169.A94N09.price from A94N09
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
open private Article169.A86N17.reserve_price from A86N17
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
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + A94N09.Pool.gain N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N + A93N09.excess N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    by change _ ≤ BQ16.diag N 0; unfold A93N09.excess benchmark; exact le_of_eq (by ring)
  have h1 := Article169.A94N09.Pool.cell hn he 1 (by decide)
  have h2 := Article169.A94N09.Pool.cell hn he 2 (by decide)
  norm_num [Article169.A94N09.Pool.unit,Article169.A94N09.price,List.getD] at h1 h2
  unfold A94N09.Pool.gain
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack rest
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Article169.A94N09.Pool.reserve_price hn he,h00,h1,h2,
    Article169.A94N09.Pool.fee_nn N 1, Article169.A94N09.Pool.fee_nn N 4,scale_ge hn,P13.hpos (above hn),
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
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + A94N09.Pool.gain N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h := biasedCore a hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, D89N01.Density.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


theorem settled (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.841574161322297239 * (H N + 0.999999999999 * (H N / log N)) + saved N + 11.6595771 * A93N09.excess N + A94N09.Pool.gain N -
      1.050416636802e-10 * H N - 18.00000000000018 * A85N12.full a -
      3.432700200000214327002 * A85N12.hard a ≤ Budget64.S N := by
  unfold saved splitSaving
  linarith only [biased a hn he,joint_error a hn he,P13.hpos (above hn)]

theorem ledger (hn : threshold ≤ N) (he : Even N) :
    66.841574161210469575 * H N + 66.841574161255455664 * (H N / log N) +
      saved N + 11.6595771 * A93N09.excess N + A94N09.Pool.gain N < Budget64.S N := by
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

/-- Other credits still available after the R93 correction on the 00 cell. -/
def retained (N : ℕ) :=
  A86N17.rest N + A79N17.singleCredit N + A86N17.pairCredit N + 6.6025115 * B76N17.singleErr N

theorem retained_nn (hn : threshold ≤ N) : 0 ≤ retained N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold retained
  linarith only [A86N17.rest_nn hn,hs,A79N17.singleCredit_nonneg N,A86N17.pairCredit_nonneg N]

theorem signed_full (hn : threshold ≤ N) (he : Even N) :
    66.841587364814522018 * H N + 66.841587364964571190 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N < Budget64.S N := by
  have h := ledger hn he
  unfold A86N17.saved at h
  unfold A93N09.gain retained
  linarith only [h,A93N03.slack hn he,A93N03.pure_slack hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

def gain (N : ℕ) := A94N03.gain N + A94N09.Pool.gain N + retained N

theorem gain_pos (hn : threshold ≤ N) : 0 < gain N := by
  unfold gain A94N09.Pool.gain
  linarith only [A94N03.gain_pos hn,scale_ge hn,P13.hpos (above hn),retained_nn hn]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    (R - 18 * Rows93.fee N) * H N + gain N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have h : (R - 18 * Rows93.fee N) * H N =
      (R - 18 * 1.528047395792079529) * H N + Pooled92.saved N + Rows93.gain N := by
    unfold Rows93.fee Pooled92.fee
    field_simp [hp.ne']
    ring
  rw [h]
  unfold R Pooled92.saved Rows93.gain A93N03.gain gain A94N03.gain
  linarith only [signed_full hn he,hp]

def fee (N : ℕ) := Rows93.fee N - gain N / H N / 18

theorem rows (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (fee N) ∧ rowFee N < fee N ∧ fee N < Rows93.fee N := by
  have hp := P13.hpos (above hn)
  have h : R - 18 * Rows93.fee N < (Budget64.S N - gain N) / H N := by
    rw [lt_div_iff₀ hp]
    linarith only [lower hn he]
  rw [sub_div] at h
  have hs : rowFee N < fee N := by
    unfold rowFee fee
    linarith only [h]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs,
    sub_lt_self _ (div_pos (div_pos (gain_pos hn) hp) (by norm_num))⟩

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.841625568120522018 * H N < Budget64.S N := by
  have h := signed_full hn he
  unfold A94N09.Pool.gain at h
  linarith only [h,scale_ge hn,(A94N09.diagonal_gain hn he).2,retained_nn hn,
    A78N17.plus_nonneg N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The threshold and predicates agree with Overlap93.fixed_rows. -/
theorem fixed_rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.528042983431117 ∧
    Budget64.rowFee N < 1.528042983431117 ∧
    66.841625568120522018 * H N < Budget64.S N := by
  rw [← Nero.e] at hn
  have hp := P13.hpos (above hn)
  have hf : Budget64.rowFee N < 1.528042983431117 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hf.le,hf,positive hn he⟩

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Rows93.cap N + gain N - Top.total N) / 18 < (D b170 N:ℝ) := by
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
    (3439258:ℝ)/10^12 * H N + (Rows93.limit N + gain N - Rows93.ranks N) / 18 < (D b170 N:ℝ) := by
  unfold Rows93.limit Rows93.ranks
  linarith only [margin hn he,A93N02.total_upper hn he]

#print axioms signed_full
#print axioms lower
#print axioms rows
#print axioms fixed_rows
#print axioms margin
#print axioms ranked
end Article169.Rows94

