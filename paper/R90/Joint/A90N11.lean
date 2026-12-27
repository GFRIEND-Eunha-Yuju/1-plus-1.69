import Tight89
import B89N11
import B89N20
import B89N03

/-! R90, task 11. Retain the signed side moment until its cancellation
against the direct lower inequality. No factor-count hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A90N11
open Finset Real
open Close86 (gap)
open A81N07 (stage hits u)
open A86N11 (countPairs)
open A88N11 (signedSaving cap)
open A88N14 (unusedError)
open B89N12 (profile saving savingAt)
open B89N11.Sharp (boost extra)
open Unified77 (free)
open C86N01 (blank)
open C86N08 (singles stagePairs)
open Cut87 (bill)
open Base60 (b)
variable {N p : ℕ}

/-- The two nonnegative direct returns, with the smaller medium-prime cap. -/
def directReturn (N : ℕ) := B89N14.balanceReturn N + B89N20.stageReturn N

theorem direct_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ directReturn N :=
  add_nonneg (sub_nonneg.mpr (B89N14.clipped_price hn he)) (B89N20.stage_nn hn he)

theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.387394579089058148 * H N + unusedError N + directReturn N <
      Close87.left N + 0.178 * countPairs N + 0.178 * gap N := by
  have h := B89N14.direct hn he
  unfold B89N14.rebate at h
  unfold directReturn B89N20.stageReturn
  linarith only [h]

def stageSlack (N : ℕ) := 0.178 * (stagePairs N - 0.184517233 * H N)

theorem stage_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ stageSlack N :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (C86N08.stage_lower hn he))

/-- No use of a lower bound on the all-pairs count in this transfer. -/
theorem profile_budget (hn : threshold ≤ N) (he : Even N) :
    profile N + stageSlack N + directReturn N <
      0.542692969887400802 * H N + 0.178 * gap N := by
  have h := B89N12.side_joint hn
  simp only [cap,← mul_sum,sum_add_distrib,sum_sub_distrib] at h
  unfold profile stageSlack singles stagePairs B89N12.triples
  linarith only [h,direct hn he,A88N11.bare hn he]

def signed (N : ℕ) := signedSaving N + B89N20.refund N + B89N20.slack N +
  unusedError N + directReturn N

theorem signed_budget (hn : threshold ≤ N) (he : Even N) :
    signed N < 0.541931040587418517 * H N + 0.178 * gap N := by
  unfold signed
  linarith only [B89N20.side hn,direct hn he,A88N11.bare hn he]

open private Article169.B89N11.Sharp.paid from B89N11

theorem absolute_budget (hn : threshold ≤ N) (he : Even N) :
    signedSaving N + extra N + unusedError N + directReturn N + stageSlack N <
      0.541931040587418517 * H N + 0.178 * gap N := by
  have h := Article169.B89N11.Sharp.paid hn
  simp only [cap,← mul_sum,sum_add_distrib,sum_sub_distrib] at h
  have hu := B89N20.singles hn he
  have ht : B89N12.triples N ≤ 0.072005 * H N :=
    (sum_le_sum_of_subset_of_nonneg (s:=stage N) (t:=V20.survivors N)
      (f:=fun p => ((b N p).choose 3:ℝ)) (filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)).trans (C86N03.cube_upper hn he)
  unfold B89N12.triples at ht
  unfold singles at hu
  unfold stageSlack stagePairs
  linarith only [h,ht,hu,A86N11.incidence hn he,direct hn he,A88N11.bare hn he]

theorem reserve_budget (hn : threshold ≤ N) (he : Even N) :
    B89N11.reserve N - B89N11.remainder N - bill N (A88N11.removed N) +
      unusedError N + directReturn N + stageSlack N <
      0.541498573578861517 * H N + 0.178 * gap N := by
  have h := B89N11.Sharp.boosted hn he
  unfold Bill88.saved at h
  linarith only [h,absolute_budget hn he]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : 0.542692969887400802 * H N ≤ profile N ∨
         0.541931040587418517 * H N ≤ signed N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  rcases h with h|h
  · linarith only [h,profile_budget hn he,stage_nn hn he,direct_nn hn he]
  linarith only [h,signed_budget hn he]


open private Article169.B89N11.sub_strip from B89N11
open private Article169.A81N07.side_cnt Article169.A81N07.facts from A81N07
open private Article169.BQ16.side_eq from Route60.Q16
open B89N11 (earlySet lateSet)
open C86N02 (latePay)
open A88N08 (value side zeros)

theorem hit_le (hn : threshold ≤ N) (hf : p ∈ free N) :
    B89N11.hits N p ≤ (b N p:ℝ) * (lateSet N p).card := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hsub : B89N11.side N ⊆ A81N07.left N :=
    Article169.B89N11.sub_strip hn le_rfl (by norm_num) (by norm_num)
  have h : (earlySet N p).card ≤ b N p := le_trans
    (card_le_card (filter_subset_filter (fun r => r ∣ N-p) hsub))
    (Article169.A81N07.side_cnt hn hs).le
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

/-- On the first three side ranks the late boost vanishes. From rank four
onwards there is no positive mixed-row refund in the older profile. -/
theorem both_row (hn : threshold ≤ N) (hf : p ∈ free N) :
    savingAt N p + boost N p ≤ B89N20.rebate (b N p) (u N p) + 0.004775 * hits N p := by
  by_cases hb : b N p ≤ 3
  · have h0 : boost N p = 0 := by
      have hu : (b N p:ℝ) ≤ 3 := by exact_mod_cast hb
      unfold boost
      have hc : (0:ℝ) ≤ (lateSet N p).card := Nat.cast_nonneg _
      apply max_eq_left
      linarith only [hit_le hn hf,mul_le_mul_of_nonneg_right hu hc,hc]
    rw [h0,add_zero]
    by_cases hz : b N p = 0
    · by_cases h : u N p = 0
      · norm_num [savingAt,hz,h,B89N20.rebate,A88N13.rebate,hits]
      have hu : (1:ℝ) ≤ u N p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      norm_num [savingAt,hz,h,B89N20.rebate,A88N13.rebate,hits,max_eq_left (sub_nonneg.mpr hu)]
    have hpos : 0 < b N p := Nat.pos_of_ne_zero hz
    unfold savingAt hits
    interval_cases b N p <;> norm_num [B89N20.rebate,max_def,Nat.choose] <;> linarith
  have hh : (4:ℝ) ≤ b N p := by exact_mod_cast (show 4 ≤ b N p by omega)
  have hz : savingAt N p = 0 := by
    rw [savingAt,ite_eq_right (show b N p ≠ 0 by omega),max_eq_right
      (by linarith only [hh]),zero_mul]
  have hu := B89N11.Sharp.signed_row hn hf
  have hv := B89N20.row hn hf
  have hi : 0 ≤ hits N p := by unfold hits; positivity
  unfold C86N02.row A88N11.fee at hu
  unfold value at hv
  linarith only [hu,hv,hz,hi]

open private Article169.A88N11.cap_nn from A88N11

theorem joint_profile (hn : threshold ≤ N) (he : Even N) :
    profile N + extra N + stageSlack N + directReturn N <
      0.542692969887400802 * H N + 0.178 * gap N := by
  have h := sum_le_sum (s:=free N) fun _ hp => both_row hn hp
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at h
  have hc : 0 ≤ ∑ p ∈ stage N \ free N, cap N p :=
    sum_nonneg fun _ hp => Article169.A88N11.cap_nn (mem_filter.mp (mem_sdiff.mp hp).1).1
  have hs : stage N ⊆ V20.survivors N := filter_subset _ _
  have hb := signed_budget hn he
  unfold signed B89N20.refund B89N20.slack B76N18.cube at hb
  rw [sum_sdiff_eq_sub hs] at hb
  unfold profile extra saving stageSlack B89N12.triples
  linarith only [h,hc,hb]

/-- Cut on the blank set itself. The four-prime peak is disjoint from it. -/
theorem blank_margin (hn : threshold ≤ N) (he : Even N) :
    bill N (blank N) + Tight89.margin N ≤ 0.4641664448864 * H N := by
  let S := blank N \ C86N05.part N (C86N05.node 39000)
  let T := S \ C86N01.first N 0.16675 0.16935
  have hs : S ⊆ Cut87.tailRows N 39000 := by
    intro p hp
    obtain ⟨ha,hx⟩ := mem_sdiff.mp hp
    obtain ⟨ht,hb,hu⟩ := mem_filter.mp ha
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht,?_⟩,hx⟩,?_⟩
    · intro h
      have := (mem_filter.mp h).2.2
      omega
    intro h
    have := (mem_filter.mp (mem_filter.mp h).1).2.1
    omega
  have ht : T \ C86N10.core N 0.2945 ⊆ A88N10.target N := by
    intro p hp
    obtain ⟨ha,hc⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hf⟩ := mem_sdiff.mp ha
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hs ha,hf⟩,hc⟩,
      (mem_filter.mp (mem_sdiff.mp ha).1).2.1⟩
  have hz : bill N (T \ C86N10.core N 0.2945) ≤ bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg ht fun _ hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have hx : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by norm_num; exact h
  have h1 : bill N (blank N) ≤ bill N S + C86N05.total N 0.45 := by
    have hv := Cut87.cut N (blank N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change bill N (blank N) ≤ bill N S + C86N05.total N (C86N05.node 39000) at hv
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at hv
  have h2 : bill N S ≤ bill N T + bill N (C86N01.first N 0.16675 0.16935) :=
    Cut87.cut N _ _ (Subset.trans (filter_subset _ _) (filter_subset _ _))
  have h3 : bill N (C86N01.first N 0.16675 0.16935) ≤ 0.010242614 * H N :=
    C86N01.first_paid hn he
  linarith only [h1,h2,h3,hx,hz,Tight89.zero hn he,B89N05.Triangle.central hn he,
    Cut87.cut N T (C86N10.core N 0.2945) (filter_subset _ _)]


/- The singleton switch is used only on the excess above .132.
The other rows pay both incidence counts on their actual joint support. -/
open C86N03 (single)
open private Article169.A81N07.mid_cnt from A81N07
open private Article169.A88N03.cap from A88N03
open B89N03 (excess)
open V04 (size)

private theorem cert : ∀ x ∈ range 10, ∀ y ∈ range 8, ∀ z ∈ range 6,
    10500*x+13450*y+16675*z ≤ 100000 → 1 ≤ x → 2 ≤ x+y →
    1780000 + 860000*x.choose 2 + 483600*(x*y) + 316350*(x*z) +
      65*((17800-5085*x)*y) ≤
    1320000*x + 569400*x.choose 3 + 1780000*y + 1111000*z := by decide +kernel

theorem late_floor (hn : threshold ≤ N) (hf : p ∈ free N) :
    0.1111 * (lateSet N p).card ≤ latePay N p := by
  have ho : 0 ≤ B89N11.other N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have hs : 0 ≤ ∑ q ∈ lateSet N p, (0.1834 - size N q) :=
    sum_nonneg fun _ hq => sub_nonneg.mpr
      (Article169.A81N07.facts hn (mem_filter.mp hq).1).2.2.2.le
  rw [B89N11.late_formula hn hf,B89N11.unspent]
  linarith only [ho,hs]

private theorem mixed_eq (hb : 0 < b N p) :
    10000000 * (0.65 * savingAt N p) =
      ((65*((17800-5085*b N p)*u N p):ℕ):ℝ) := by
  rw [savingAt,ite_eq_right hb.ne',Nat.cast_mul,Nat.cast_mul]
  by_cases h : 5085*b N p ≤ 17800
  · have ht := (Nat.cast_le (α:=ℝ)).mpr h
    push_cast at ht
    rw [Nat.cast_sub h,max_eq_left (by linarith only [ht])]
    push_cast
    ring
  have ht := (Nat.cast_lt (α:=ℝ)).mpr (lt_of_not_ge h)
  push_cast at ht
  rw [Nat.sub_eq_zero_of_le (by omega),max_eq_right (by linarith only [ht])]
  simp

def residueAt (N p : ℕ) :=
  B89N03.P 0.05694 (b N p) + (if p ∈ single N then excess N p else 0) -
    value N p - 0.04836 * hits N p - 0.031635 * B89N11.hits N p - 0.65 * savingAt N p

theorem row_nn (hn : threshold ≤ N) (hp : p ∈ side N) : 0 ≤ residueAt N p := by
  have hf := (mem_sdiff.mp hp).1
  have hb : 0 < b N p := Nat.pos_of_ne_zero fun h =>
    (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hf,h⟩)
  have hl := late_floor hn hf
  have hx := hit_le hn hf
  unfold residueAt
  by_cases hs : b N p = 1 ∧ u N p = 0
  · have hv := (B89N03.price_row hn hf hb).1
    rw [hs.1,Nat.cast_one,one_mul] at hx
    norm_num [B89N03.give,B89N03.bonus,B89N03.P,hits,savingAt,hs.1,hs.2,Nat.choose] at hv ⊢
    by_cases hz : (lateSet N p).card = 0
    · rw [hz,Nat.cast_zero] at hx
      linarith only [hx,hv,le_max_right (latePay N p - 0.046) 0]
    have ht : (1:ℝ) ≤ (lateSet N p).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    linarith only [hx,hv,hl,ht,le_max_left (latePay N p - 0.046) 0]
  have ho : p ∉ single N := fun h => hs (C86N03.single_shape h)
  have hm := B89N11.Sharp.log_mass hn hf
  have ht := Nat.cast_le (α:=ℝ) |>.mpr
    (cert (b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
      (lateSet N p).card (mem_range.mpr (by omega)) hm hb (by omega))
  have heq := mixed_eq hb
  push_cast at ht heq
  rw [ite_eq_right ho]
  unfold B89N03.P value hits
  linarith only [ht,hl,hx,heq]

def residue (N : ℕ) := ∑ p ∈ side N, residueAt N p
def mixed (N : ℕ) := ∑ p ∈ side N, savingAt N p

theorem residue_nn (hn : threshold ≤ N) : 0 ≤ residue N :=
  sum_nonneg fun _ hp => row_nn hn hp

theorem mixed_nn (N : ℕ) : 0 ≤ mixed N :=
  sum_nonneg fun _ _ => B89N12.saving_nonneg _ _

theorem unmarked_eq (hn : threshold ≤ N) : B89N15.unmarked N = A88N08.reserve N := by
  unfold B89N15.unmarked A88N08.reserve zeros
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hf,hb⟩ := mem_filter.mp hp
  have hy : BQ16.countAt N p 2 = 0 := by
    have := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
    omega
  have hl : 0 ≤ latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  by_cases hu : u N p = 0
  · rw [A88N08.reserveAt,ite_eq_left hu]
    have he : A85N11.adjusted N p = value N p := by
      have hm : C86N02.marks N p = ∅ :=
        card_eq_zero.mp ((Article169.A81N07.mid_cnt hn p).trans hu)
      rw [A85N11.adjusted_eq hf hn,C86N02.raw_split hn hf]
      simp [value,C86N02.debit,hm,hits,hb,hu,hy]
    rw [he]
    simp [C86N02.row,value,hb,hy]
  have ht : (1:ℝ) ≤ u N p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu
  rw [A88N08.reserveAt,ite_eq_right hu]
  norm_num [C86N02.row,hb,hy]
  rw [max_eq_left (by linarith only [ht,hl])]
  ring

/-- Off the free set a clean row has at most two factors. Only the exceptional
set is charged the rounding allowance. -/
theorem outside_price (hn : threshold ≤ N) :
    0.089 * (∑ p ∈ stage N \ free N, (b N p:ℝ)) ≤
      (∑ p ∈ stage N \ side N, B89N03.P 0.05694 (b N p)) + 2 * (H N / 10^150) := by
  let bad := V20.survivors N \ Base57.clean N
  have ht : ((stage N \ side N).filter fun p => p ∈ bad) ⊆ bad :=
    fun _ hp => (mem_filter.mp hp).2
  have hc : (((stage N \ side N).filter fun p => p ∈ bad).card:ℝ) ≤ 2 * (H N / 10^150) :=
    (Nat.cast_le.mpr (card_le_card ht)).trans (BN09.exceptional_card hn)
  have hs : stage N \ free N ⊆ stage N \ side N :=
    fun _ hp => mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,fun h => (mem_sdiff.mp hp).2 (mem_sdiff.mp h).1⟩
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 0.089)) ?_
  refine le_trans ?_ (add_le_add le_rfl hc)
  rw [mul_sum,← mul_one (((stage N \ side N).filter fun p => p ∈ bad).card:ℝ),
    ← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hs,hf⟩ := mem_sdiff.mp hp
  have hv := (mem_filter.mp hs).1
  split
  · have := Article169.A88N03.cap hv
    have hb : b N p ≤ 11 := by omega
    interval_cases b N p <;> norm_num [B89N03.P,Nat.choose]
  next ho =>
    have hb : b N p ≤ 2 := by
      by_cases h : p ∈ free N
      · have hz : p ∈ zeros N := by
          by_contra hh
          exact hf (mem_sdiff.mpr ⟨h,hh⟩)
        have := (mem_filter.mp hz).2
        omega
      have hclean : p ∈ Base57.clean N := by
        by_contra hh
        exact ho (mem_sdiff.mpr ⟨hv,hh⟩)
      have hm : p ∈ A81N07.missed N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hs,hclean⟩,h⟩
      have := (A81N07.two_only hm).2
      omega
    interval_cases b N p <;> norm_num [B89N03.P,Nat.choose]

/-- Each of the five terms uses its original support, including the signed
difference between the actual and guaranteed late incidence counts. -/
def analytic (N : ℕ) :=
  0.132 * (2.782744962855055 * H N - singles N) +
  0.086 * (stagePairs N - 0.184517233 * H N) +
  0.05694 * (0.072005 * H N - B89N12.triples N) +
  0.04836 * ((∑ p ∈ free N, hits N p) - 0.152623892813 * H N) +
  0.031635 * (B89N11.cleanHits N - 0.007924899 * H N)

theorem analytic_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ analytic N := by
  have ht : B89N12.triples N ≤ 0.072005 * H N :=
    (sum_le_sum_of_subset_of_nonneg (s:=stage N) (t:=V20.survivors N)
      (f:=fun p => ((b N p).choose 3:ℝ)) (filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)).trans (C86N03.cube_upper hn he)
  unfold analytic
  linarith only [B89N20.singles hn he,C86N08.stage_lower hn he,ht,A86N11.incidence hn he,
    B89N11.clean_floor hn he]

def gain (N : ℕ) := 0.0115 * Fine66.cube N 2 + 0.65 * mixed N + residue N + analytic N

theorem gain_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ gain N := by
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold gain
  linarith only [hc,mixed_nn N,residue_nn hn,analytic_nn hn he]

private theorem incidence_eq (hn : threshold ≤ N) :
    (∑ p ∈ side N, hits N p) = ∑ p ∈ free N, hits N p ∧
    (∑ p ∈ side N, B89N11.hits N p) = B89N11.cleanHits N := by
  have h0 : ∑ p ∈ zeros N, hits N p = 0 :=
    sum_eq_zero fun _ hp => by simp [hits,(mem_filter.mp hp).2]
  have h1 : ∑ p ∈ zeros N, B89N11.hits N p = 0 := by
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨hf,hb⟩ := mem_filter.mp hp
    have h := hit_le hn hf
    rw [hb,Nat.cast_zero,zero_mul] at h
    exact le_antisymm h (by unfold B89N11.hits; positivity)
  have hz : zeros N ⊆ free N := filter_subset _ _
  rw [side,sum_sdiff_eq_sub hz,sum_sdiff_eq_sub hz,h0,h1,sub_zero,sub_zero,B89N11.cleanHits]
  exact ⟨rfl,rfl⟩

theorem side_budget (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + B89N15.retained N + gain N + 0.178 * countPairs N ≤
      bill N (blank N) + 0.438333011122565581 * H N := by
  have hr : residue N = (∑ p ∈ side N, B89N03.P 0.05694 (b N p)) +
      (∑ p ∈ single N, excess N p) - (∑ p ∈ side N, value N p) -
      0.04836 * (∑ p ∈ free N, hits N p) - 0.031635 * B89N11.cleanHits N -
      0.65 * mixed N := by
    unfold residue residueAt mixed
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,
      B89N03.exact_single,(incidence_eq hn).1,(incidence_eq hn).2]
  have hc : (∑ p ∈ stage N, B89N03.P 0.05694 (b N p)) =
      0.132 * singles N - 0.086 * stagePairs N + 0.05694 * B89N12.triples N := by
    simp only [B89N03.P,sum_add_distrib,sum_sub_distrib,← mul_sum,singles,stagePairs,B89N12.triples]
  have ho := outside_price hn
  rw [sum_sdiff_eq_sub (B89N03.side_subset hn)] at ho
  have hs : (∑ p ∈ side N, value N p) + (∑ p ∈ zeros N, value N p) =
      ∑ p ∈ free N, value N p := sum_sdiff (show zeros N ⊆ free N from filter_subset _ _)
  have hz : (∑ p ∈ zeros N, value N p) + A88N08.reserve N = bill N (blank N) :=
    A88N08.zero_cancel hn
  have hx := A88N08.exact_left hn
  unfold A88N08.kept A88N08.outside at hx
  rw [B89N15.retained,unmarked_eq hn]
  unfold A88N19.exterior gain analytic
  linarith only [hr,hc,ho,hs,hz,hx,B89N03.single_excess hn he,P13.hpos (above hn)]

theorem left (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + Tight89.credit N + gain N +
      0.178 * (countPairs N - 0.324132908 * H N) ≤ 0.844803798384965581 * H N := by
  unfold Tight89.credit
  linarith only [side_budget hn he,blank_margin hn he]

theorem refund (hn : threshold ≤ N) (he : Even N) :
    Tight89.receipts N + gain N + 0.178 * (countPairs N - 0.324132908 * H N) <
      0.535213265124965581 * H N + 0.178 * gap N := by
  unfold Tight89.receipts
  linarith only [left hn he,Tight89.lower hn he]

def returns (N : ℕ) := B89N15.retained N + gain N + unusedError N + directReturn N

theorem returns_bound (hn : threshold ≤ N) (he : Even N) :
    returns N < 0.513452329833507433 * H N + 0.178 * gap N := by
  unfold returns
  linarith only [side_budget hn he,direct hn he,A88N11.bare hn he]

theorem returns_margin (hn : threshold ≤ N) (he : Even N) :
    returns N + Tight89.margin N < 0.515104876919907433 * H N + 0.178 * gap N := by
  unfold returns
  linarith only [side_budget hn he,direct hn he,blank_margin hn he]


def Covered (N : ℕ) : Prop :=
  0.535213265124965581 * H N ≤ Tight89.receipts N ∨
  0.513452329833507433 * H N ≤ returns N ∨
  0.515104876919907433 * H N ≤ returns N + Tight89.margin N ∨
  0.542692969887400802 * H N ≤ profile N + extra N + stageSlack N + directReturn N ∨
  0.541931040587418517 * H N ≤ signed N

theorem sufficient (hn : threshold ≤ N) (he : Even N) (hc : Covered N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  rcases hc with h|h|h|h|h
  · linarith only [h,refund hn he,gain_nn hn he,C86N08.pairs_lower hn he]
  · linarith only [h,returns_bound hn he]
  · linarith only [h,returns_margin hn he]
  · linarith only [h,joint_profile hn he]
  linarith only [h,signed_budget hn he]

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Covered N) : Statement312 :=
  fun N he hn => sufficient hn he (h N he hn)

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (hc : Covered N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h,← Nero.d]
  have hd := sufficient hn he hc
  exact ⟨hd,(Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩


/-- Only the inner part of the blank set survives in the panel.
The removed marked rows are still charged at their signed price. -/
theorem panel (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + bill N (A88N11.removed N) + Tight89.credit N + gain N +
    0.178 * (countPairs N - 0.324132908 * H N) ≤ 0.778059815498565581 * H N := by
  have ha : blank N ⊆ Cut87.plain N := by
    intro p hp
    obtain ⟨ht,_,hu⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨ht,fun h => ?_⟩
    have := (mem_filter.mp h).2.2
    omega
  have hi : A88N11.inner N ⊆ A88N10.target N :=
    fun _ h => mem_filter.mpr ⟨(mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).2.1⟩
  have ht : bill N (A88N11.inner N) ≤ bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg hi fun _ hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  have hx : bill N (Cut87.plain N \ blank N) - Panel87.credit N + bill N (blank N) =
      Close87.left N := by
    change _ = bill N (Cut87.plain N) - Panel87.credit N
    unfold bill
    rw [sum_sdiff_eq_sub ha]
    ring
  unfold Tight89.credit
  linarith only [ht,hx,A88N11.panel_split N,side_budget hn he,Tight89.zero hn he]

theorem preserved (hn : threshold ≤ N) (he : Even N) :
    0.000239587121303718 * H N + 0.089 * B89N05.waste N ≤ B89N15.retained N := by
  have hu : 0 ≤ B89N15.unmarked N := sum_nonneg fun _ _ => le_max_right _ _
  have hx : 0 ≤ A88N19.exterior N := add_nonneg
    (A88N08.outside_nn hn) (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))
  have hs : 0 ≤ ∑ p ∈ stage N \ free N, (b N p:ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold B89N15.retained
  linarith only [hu,hx,hs,B89N05.credit_floor hn he]

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + 0.089 * B89N05.waste N ≤ 0.777820228377261863 * H N ∧
    Close87.left N + 0.089 * B89N05.waste N ≤ 0.842911664177261863 * H N := by
  have h := panel hn he
  unfold Tight89.credit at h
  constructor
  · linarith only [h,preserved hn he,Tight89.margin_nn N,A88N11.removed_nn N,
      gain_nn hn he,C86N08.pairs_lower hn he]
  linarith only [side_budget hn he,preserved hn he,gain_nn hn he,A88N11.bare hn he,
    C86N08.pairs_lower hn he]

/-- Replace the paid component of the profile by the absolute reserve.
The removed-row bill occurs in the reserve but not in the profile. -/
theorem profile_reserve (hn : threshold ≤ N) (he : Even N) :
    profile N - signedSaving N + B89N11.reserve N - B89N11.remainder N -
      bill N (A88N11.removed N) + stageSlack N + directReturn N <
      0.542260502878843802 * H N + 0.178 * gap N := by
  have h := B89N11.Sharp.boosted hn he
  unfold Bill88.saved at h
  linarith only [h,joint_profile hn he]

theorem returns_floor (hn : threshold ≤ N) (he : Even N) :
    0.000239587121303718 * H N + 0.089 * B89N05.waste N + gain N +
      unusedError N + directReturn N ≤ returns N := by
  unfold returns
  linarith only [preserved hn he]

/-- A necessary simultaneous obstruction, stated only for failures of the count. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Tight89.receipts N + gain N + 0.178 * (countPairs N - 0.324132908 * H N) <
      0.535213265124965581 * H N ∧
    returns N < 0.513452329833507433 * H N ∧
    profile N + extra N + stageSlack N + directReturn N < 0.542692969887400802 * H N ∧
    ¬ Covered N := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  exact ⟨by linarith only [hg,refund hn he],by linarith only [hg,returns_bound hn he],
    by linarith only [hg,joint_profile hn he],mt (sufficient hn he) (not_lt.mpr hd)⟩

#print axioms public_point
#print axioms absolute
#print axioms profile_reserve
#print axioms reserve_budget
#print axioms obstruction
end Article169.A90N11
