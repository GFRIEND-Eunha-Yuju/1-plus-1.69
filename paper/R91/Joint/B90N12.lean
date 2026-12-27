import Close90
import A90N01

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.B90N12
open Finset Real Charge55
open A86N11 (countPairs)
open Close86 (gap)
open Cut87 (bill)
open A88N04 (three)
open C86N04 (four)
open A88N10 (target)
open C86N03 (single triple)
open B89N15 (retained)
open A88N14 (unusedError)
open Reduce88 (survivor)
open A90N14 (returned charged)
open A90N04 (gain projection four_excess)
variable {N : ℕ}

def stageSlack (N : ℕ) := 0.04 * (C86N08.stagePairs N - 0.184517233 * H N)

theorem stage_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ stageSlack N := by
  unfold stageSlack
  linarith only [C86N08.stage_lower hn he]

theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.38832013621580507759 * H N + unusedError N + returned N + B89N14.rebate N <
      Close87.left N + 0.178 * countPairs N + 0.178 * gap N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hp := P13.hpos (above hn)
  have hs := C86N02.signed_identity hn
  unfold A79N08.higher at hs
  unfold Close87.left Panel87.credit Balance87.credit Balance87.productSlack C86N18.retained
    B81N20.margin gap B89N14.rebate
  linarith only [A90N12.early a hn he,charged a hn he ha,hs,C86N02.net_identity hn,
    A88N17.sum_fee N,A88N12.tight_account a hn he ha,A79N04.book hn,Balance78.separate hn,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem marked_pairs (hn : threshold ≤ N) (he : Even N) :
    bill N (single N) - Panel87.credit N + retained N + gain N +
      0.178 * A86N11.countPairs N + stageSlack N ≤ 0.433277145475242831 * H N := by
  have ht : triple N = A88N15.triples N := by
    ext p
    simp only [triple,single,A88N15.triples,mem_filter,and_assoc]
  have h := sum_sdiff (f:=A90N04.Ordered.excess N) (B89N04.four_single N)
  rw [B89N04.side_partition hn,ht] at h
  unfold gain stageSlack
  linarith only [projection hn,h,A90N04.Ordered.triple_excess hn he,four_excess hn he,
    B89N20.singles hn he,C86N08.stage_lower hn he,C86N03.cube_upper hn he,
    A86N11.incidence hn he,B89N08.collected_lower hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N + stageSlack N < 0.50247936280447685341 * H N + 0.178 * gap N ∧
    Ledger90.receipts N - Tight89.margin N + A90N01.crossFee N + stageSlack N <
      0.50128827692390085341 * H N + 0.178 * gap N := by
  unfold Ledger90.receipts A90N14.credit Tight89.credit
  have hm := marked_pairs hn he
  have ha := A90N04.account hn
  have hj := A90N14.joint hn he
  have hd := direct hn he
  constructor
  · linarith only [hm,ha,hj,hd,Tight89.zero hn he]
  · linarith only [hm,ha,hj,hd,A90N01.triangle hn he]

theorem saturated (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N)
    (hl : Close87.left N ≤ 0.311 * H N + unusedError N) :
    Ledger90.receipts N < 0.49682261212447685341 * H N ∧
    Ledger90.receipts N - Tight89.margin N + A90N01.crossFee N <
      0.49563152624390085341 * H N := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  obtain ⟨h,k⟩ := joint hn he
  unfold stageSlack at h k
  have hq := (A90N12.forcing hn he hd hl).2.1
  constructor <;> linarith only [h,k,hg,hq]

#print axioms direct
#print axioms marked_pairs
#print axioms joint
#print axioms saturated

open Unified77 (free)
open A81N07 (u)
open Base60 (b)
open B89N19 (weight)
open A90N13 (prefixRefund refund badRows)
open private Article169.C86N02.rate_nn from C86N02

/-- Retain one row exactly when the free multiplicity incurs a deduction. -/
def multiple (N : ℕ) := (free N).filter fun p => 2 ≤ b N p ∧ u N p = 0

theorem apart (hn : threshold ≤ N) {S : Finset ℕ} (hs : S ⊆ Panel87.remaining N) :
    Disjoint S (multiple N) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have hb := (mem_filter.mp hq).2.1
  rcases (Panel87.shape hn (hs hp)).2.2 with h|h <;> have := h.1 <;> omega

theorem count_paid (hn : threshold ≤ N) :
    0.178 * countPairs N ≤ 0.178 * C86N19.pairs N + B89N19.surplus N +
      0.178 * (multiple N).card := by
  have hs : free N ⊆ V20.survivors N := fun _ h => (mem_inter.mp (Support77.clean hn h)).1
  have he : C86N19.pairs N + ∑ p ∈ free N, weight N p = countPairs N := by
    rw [A86N11.pair_count]
    exact sum_sdiff (f:=weight N) hs
  have hx : 0.178 * (∑ p ∈ free N, weight N p) ≤
      B89N19.surplus N + 0.178 * (multiple N).card := by
    rw [mul_sum,B89N19.surplus,mul_comm (0.178:ℝ) ((multiple N).card:ℝ),
      ← nsmul_eq_mul,← sum_const,multiple,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    by_cases hb : 2 ≤ b N p
    · have hl : 0 ≤ C86N02.latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
      simp only [hb,true_and,weight,B89N19.extra]
      linarith only [hl,le_max_left (C86N02.latePay N p + 0.178 * ((b N p).choose 2:ℝ) -
        (if u N p = 0 then 0.178 else 0)) 0]
    simp only [weight,Nat.choose_eq_zero_of_lt (lt_of_not_ge hb),Nat.cast_zero,mul_zero,
      hb,false_and,ite_false,add_zero]
    exact le_max_right _ _
  linarith only [he,hx]

theorem reserve (hn : threshold ≤ N) (he : Even N) :
    (0.00033218122 + 0.00013898422389 + 0.178 * 2.854462295816931) * H N +
      0.178 * countPairs N + unusedError N + 0.356 * A78N17.plus00 N ≤
    Bill88.reserve N + 0.178 * (OffDiagonal.count N:ℝ) + 0.178 * (multiple N).card := by
  have h := A88N14.credit hn
  unfold A88N14.reserve Balance87.productSlack at h
  have hf := B89N19.credit_eq hn
  unfold A88N19.exterior at hf
  have hd : 0 ≤ ∑ p ∈ A81N07.stage N \ free N, C86N02.debit N p :=
    sum_nonneg fun _ _ => sum_nonneg fun _ hq => Article169.C86N02.rate_nn hn (mem_filter.mp hq).1
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold Bill88.reserve Panel87.credit
  linarith only [h,hf,hd,hc,B89N13.earned_lower hn he,count_paid hn,
    Nat.cast_nonneg (α:=ℝ) (B89N13.light N).card,A88N14.saved_nn hn he,
    A79N13.anchorErr_nonneg N,Nat.cast_nonneg (α:=ℝ) (Band59.short N).card,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

def total (N : ℕ) (S : Finset ℕ) : ℝ := ((S ∪ multiple N).card:ℝ)
def offset (N : ℕ) := refund N + 2 * A78N17.plus00 N + (500/89) * unusedError N

theorem offset_nn (_hn : threshold ≤ N) : 0 ≤ offset N := by
  unfold offset
  linarith only [A90N13.refund_nn N,A78N17.plus_nonneg N,A88N14.unused_nn N]

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.550119175500040291 * H N + countPairs N + (500/89) * A90N12.bonus N +
      offset N + prefixRefund N < total N (survivor N) + gap N ∧
    0.983148972642658611 * H N + countPairs N + (500/89) * A90N12.bonus N +
      offset N < total N (three N) + gap N := by
  have hs : three N ⊆ Panel87.remaining N := filter_subset _ _
  have ht : survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset hs
  have h := A90N12.triples hn he
  have hk := A90N14.cut hn he
  unfold A90N14.prefixCredit at hk
  unfold Bill88.net at h
  unfold total offset prefixRefund
  rw [card_union_of_disjoint (apart hn ht),card_union_of_disjoint (apart hn hs),
    Nat.cast_add,Nat.cast_add]
  constructor <;> linarith only [h,hk,reserve hn he,A90N13.refund_bound hn he,
    Reduce88.subset_price hn ht,Reduce88.subset_price hn hs,P13.hpos (above hn)]

theorem cross (hn : threshold ≤ N) (he : Even N) :
    0.079696366892322652 * H N ≤ A90N12.bonus N + 0.178 * countPairs N ∧
    0.063069341867915918 * H N + 0.044 * countPairs N ≤
      A90N12.bonus N + 0.178 * countPairs N := by
  have hb : A90N12.room N + (0.077794654450961752 * H N + B89N14.balanceReturn N -
      0.178 * countPairs N) ≤ A90N12.bonus N := add_le_add le_rfl (le_max_right _ _)
  have hf := B89N17.fee_floor hn he
  rw [Balance78.spent_eq,B89N17.feeFloor,← le_sub_iff_add_le,max_le_iff,max_le_iff] at hf
  have hc := A90N14.clipped_return hn he
  unfold B89N14.price at hc
  constructor
  · linarith only [hb,A90N12.room_nn hn he,A90N14.tilt_floor hn he,A79N13.sideErr_nonneg N]
  · linarith only [hb,A90N12.room_nn hn he,hc,hf.2.2,A79N13.sideErr_nonneg N]

theorem minimum (hn : threshold ≤ N) (he : Even N) :
    0.997851573771515864 * H N < total N (survivor N) + gap N ∧
    1.430881370914134184 * H N < total N (three N) + gap N := by
  obtain ⟨hs,ht⟩ := density hn he
  constructor <;> linarith only [hs,ht,(cross hn he).1,A90N13.prefix_nn hn,offset_nn hn,
    P13.hpos (above hn)]

theorem pressure (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N)
    (hl : Close87.left N ≤ 0.311 * H N + unusedError N) :
    0.467229285644622305 * H N < countPairs N ∧
    Ledger90.receipts N < 0.496763015898691962 * H N := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  have hp : 0.467229285644622305 * H N < countPairs N := by
    linarith only [hg,hl,A90N12.sharp hn he,(cross hn he).2,P13.hpos (above hn)]
  have h := (joint hn he).1
  unfold stageSlack at h
  exact ⟨hp,by linarith only [h,hg,hp,B89N17.stage_deficit hn he,P13.hpos (above hn)]⟩

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N)
    (hl : Close87.left N ≤ 0.311 * H N + unusedError N) :
    1.019936200422957703 * H N < total N (survivor N) ∧
    1.452965997565576023 * H N < total N (three N) ∧
    0.761955553866234371331 * H N < ((badRows N).card:ℝ) := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  obtain ⟨hs,ht⟩ := density hn he
  have hp := (pressure hn he hd hl).1
  have h := Anchor90.signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  refine ⟨?_,?_,?_⟩
  · linarith only [hs,hp,hg,(cross hn he).2,P13.hpos (above hn),A90N13.prefix_nn hn,offset_nn hn]
  · linarith only [ht,hp,hg,(cross hn he).2,P13.hpos (above hn),offset_nn hn]
  change _ < (B b170 N:ℝ)
  linarith only [hd,h,A78N17.plus_nonneg N]

#print axioms count_paid
#print axioms reserve
#print axioms density
#print axioms cross
#print axioms pressure
#print axioms minimum
#print axioms forced
end Article169.B90N12
