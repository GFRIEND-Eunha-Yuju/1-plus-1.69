import B86N18
import A86N10
import Rank86
import B86N11
import A86N04

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.C86N07
open Real Finset Charge55 A85N12 Sift
open Anchor57 (start)
open B81N14 (carry free singles excess deposit)
open A81N14 (shortfall residual)
open private Article169.A77N16.shared_nn from A77N16
open private Article169.A85N04.widened from A85N04
variable {N p : ℕ}

/-- The exact part of the rank credit used by the one-anchor estimate. -/
def used (N : ℕ) := A81N14.returned N + B81N14.free N +
    B81N14.excess true N + 0.13074 * (Side75A15.collisions N).card

theorem covered (hn : threshold ≤ N) (he : Even N) : used N ≤ Rank86.kept N := by
  have hr := B81N14.rent_nn N
  unfold B81N14.rent at hr
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hj : 0 ≤ Next75A15.singlePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ho : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    have hm := le_max_left (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
      (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N)
    linarith only [hm,A81N13.extra_nonneg hn,A81N04.earlyRebate_nonneg N,
      A81N04.retainedRebate_nonneg N]
  unfold used Rank86.kept saved rankCredit B81N14.common carry Window79.extra singles
  linarith only [ht,hj,A79N16.orient_nn N,A79N08.early_nn N,hb,hs,
    A78N03.credit_nonneg N 0.222,A79N08.choice_nonneg N,A79N13.returned_nonneg N,
    A79N13.anchorErr_nonneg N,A79N13.gain_nonneg N,hr,A79N04.Estimate.fee_nonneg N,
    A80N13.uplift_nonneg hn he,Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card,
    B81N14.free_nn N,B81N14.excess_nn true hn,Article169.A77N16.shared_nn N,A81N18.Reserve.third_nn N,
    ho]

open A86N04 (stripFee late unusedRows slot mass polynomial multi)
open private Article169.Next75A17.fee Article169.Next75A17.base_id from Next75A17
open private Article169.A77N17.new04 Article169.A77N17.new05 from A77N17

def left (N : ℕ) := Rank86.kept N - used N + A86N04.kept N - stripFee N

theorem left_ge (hn : threshold ≤ N) (he : Even N) : Next75A17.pairErr N ≤ left N := by
  have hh : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold left
  linarith only [covered hn he,A86N04.fee_le N,hh,Article169.A85N04.widened N,
    A78N17.plus_nonneg N]

theorem first (hn : threshold ≤ N) (he : Even N) :
    residual N - Rank86.kept N + unusedRows N + left N + 3 * Quartic70.fourth N +
      0.734216828992 * (H N / log N) ≤ 1.699414902688 * H N := by
  unfold left used
  linarith only [A86N04.late_bound hn,A86N04.mass_upper hn he,A86N04.late_lower hn he]

#print axioms first
#print axioms left_ge

open BQ16 (countAt)
open R66A13 (both)
open private Article169.B76N16.sides Article169.B76N16.js Article169.B76N16.bounds from B76N16
open private Article169.A76N16.hit from A76N16
open private Article169.B81N14.member Article169.B81N14.row_sub from B81N14
open private Article169.A81N14.fee_min Article169.A81N14.surv from A81N14
open private Article169.Next75A18.limits from Next75A18
open private Article169.A86N04.one Article169.A86N04.restrict Article169.A86N04.price from A86N04
open private Article169.A78N06.block_cross from A78N06
local notation "sides" => Article169.B76N16.sides
local notation "hit" => Article169.A76N16.hit

/-- Prices guaranteed even on inactive single-anchor rows. -/
def middlePay (N p : ℕ) : ℝ :=
  ((start N p).card : ℝ) * (0.0570328 * countAt N p 4 + 0.0909909 * countAt N p 5)

theorem middle_deposit (hn : threshold ≤ N) (hv : p ∈ V20.survivors N) :
    middlePay N p ≤ deposit N p := by
  unfold middlePay deposit
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun r hr => ?_
  have h4 : hit N p 4 ⊆ sides N p :=
    fun _ h => mem_union_left _ (mem_union_right _ (mem_union_right _ h))
  have h5 : hit N p 5 ⊆ sides N p := fun _ h => mem_union_right _ h
  have hd : Disjoint (hit N p 4) (hit N p 5) := by
    refine disjoint_left.mpr fun q ha hb => ?_
    have h := (mem_filter.mp (mem_filter.mp ha).1).2
    have h' := (mem_filter.mp (mem_filter.mp hb).1).2
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (union_subset h4 h5)
    (f := fun q => Panel74.residue N (r,q)) (fun _ _ _ => le_max_left _ _))
  rw [sum_union hd]
  refine add_le_add ?_ ?_
  · change 0.0570328 * ((hit N p 4).card:ℝ) ≤ _
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    have hl := (Article169.Next75A18.limits hn (by decide : 4 < 16) (mem_filter.mp hq).1).1
    norm_num [Range52.edge,Tables.edges,List.getD] at hl
    exact Article169.A81N14.fee_min (mem_filter.mp (Article169.B81N14.member hv hr (h4 hq))).1
      (a := 0.14275) (by dsimp; linarith only [hl]) (by norm_num) (by norm_num) (by norm_num)
  · change 0.0909909 * ((hit N p 5).card:ℝ) ≤ _
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    have hl := (Article169.Next75A18.limits hn (by decide : 5 < 16) (mem_filter.mp hq).1).1
    norm_num [Range52.edge,Tables.edges,List.getD] at hl
    exact Article169.A81N14.fee_min (mem_filter.mp (Article169.B81N14.member hv hr (h5 hq))).1
      (a := 0.15175) (by dsimp; linarith only [hl]) (by norm_num) (by norm_num) (by norm_num)

/-- Only six tenths of one copy of the fourth moment is needed to release both
middle labels from multi-anchor rows. -/
private theorem many {k b j : ℕ} (hk : 2 ≤ k) (hb : b ≤ j) (hu : 100*k+120*j ≤ 1148) :
    polynomial k b + 0.091*k*((j:ℝ)-b) - 0.6*(k.choose 4:ℝ) ≤
      (k:ℝ)*(k-2:ℝ) + 0.629604757*k*j + (((k-1).choose 3):ℝ) -
        B81N14.demand true k j := by
  have hl : k ≤ 11 := by omega
  have h0 := Nat.cast_nonneg (α := ℝ) b
  have h1 : (b:ℝ) ≤ j := by exact_mod_cast hb
  have h2 := Nat.cast_nonneg (α := ℝ) (b.choose 2)
  have h4 : 100*(k:ℝ) + 120*j ≤ 1148 := by exact_mod_cast hu
  unfold polynomial
  interval_cases k <;>
    norm_num [slot,B81N14.demand,B81N14.third,B81N14.side,B81N14.fourth,
      Nat.choose_zero_right] at h4 ⊢ <;>
    norm_num [Nat.choose] <;> linarith only [h0,h1,h2,h4]

theorem middle_cap (hv : p ∈ V20.survivors N) :
    middlePay N p ≤ 0.091 * (start N p).card * (((sides N p).card:ℝ) - Base60.b N p) := by
  rw [Article169.B76N16.js hv,mul_comm (0.091:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) (countAt N p 3),Nat.cast_nonneg (α:=ℝ) (countAt N p 4),
    Nat.cast_nonneg (α:=ℝ) (countAt N p 5)]

theorem grouped_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    polynomial (Base60.a N p) (Base60.b N p) +
      (if p ∈ B81N14.rows N then middlePay N p else 0) -
        0.6 * ((start N p).card.choose 4:ℝ) ≤
      (if p ∈ B81N14.rows N then multi N p else 0) +
      (if p ∈ Side75A15.collisions N then 0.13074 else 0) +
      (if p ∉ Base57.clean N then 2000 else 0) := by
  have h := A86N04.grouped_row hn hp
  by_cases hm : p ∈ B81N14.rows N
  · rw [ite_eq_left hm,ite_eq_left hm]
    by_cases hz : (start N p).card = 0
    · rw [ite_eq_left hm] at h
      simpa [middlePay,hz,Nat.choose] using h
    have hne : (start N p).card ≠ 1 :=
      fun ha => (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨(mem_sdiff.mp hm).1,ha⟩)
    have hj : Base60.b N p ≤ (sides N p).card := by
      rw [Article169.B76N16.js hp]
      omega
    have hc := many (by omega : 2 ≤ (start N p).card) hj (Article169.B76N16.bounds hn hp).1
    have hd := B81N14.revenue hm
    dsimp only at hd
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (by split <;> norm_num))
      (by split <;> norm_num)
    unfold Base60.a multi B81N14.anchor
    linarith only [hc,hd,middle_cap hp]
  rw [ite_eq_right hm,add_zero]
  exact (sub_le_self _ (by positivity)).trans h

theorem grouped (hn : threshold ≤ N) :
    mass N + (∑ p ∈ B81N14.rows N, middlePay N p) + 2 * BQ16.diag N 0 + 0.629604757 * Base60.mixed N + 2.4 * Quartic70.fourth N ≤
    J12a.bandCount N 0 + 3 * Base58.triples N + 0.3948 * Base60.missed N +
      0.252691424 * BQ14.sideTriples N + B81N14.excess true N +
      0.13074 * (Side75A15.collisions N).card + 4000 * (H N / 10^150) := by
  have hs : B81N14.rows N ⊆ V20.survivors N := sdiff_subset.trans inter_subset_left
  have hc : Side75A15.collisions N ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have h := sum_le_sum (s := V20.survivors N) fun _ hp => grouped_row hn hp
  rw [sum_sub_distrib,sum_add_distrib,Article169.A86N04.restrict _ hs (middlePay N),
    sum_add_distrib,sum_add_distrib,Article169.A86N04.restrict _ hs (multi N),
    Article169.A86N04.restrict _ hc (fun _ => 0.13074),← sum_filter,filter_notMem_eq_sdiff,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  rw [← BM13.count,show BQ16.diag N 0 =
    (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) by rfl]
  simp only [polynomial,Base60.a,sum_sub_distrib,sum_add_distrib,← mul_sum] at h
  unfold mass Base60.mixed Base58.triples Base60.missed BQ14.sideTriples Quartic70.fourth
    Base60.a
  change _ ≤ _ + _ + _ + _ + (∑ p ∈ B81N14.rows N, multi N p) + _ + _
  linarith only [h,BN09.exceptional_card hn]

theorem mass_upper (hn : threshold ≤ N) (he : Even N) :
    mass N + (∑ p ∈ B81N14.rows N, middlePay N p) + A86N04.kept N + 2.4 * Quartic70.fourth N +
      0.628724336084 * (H N / log N) ≤ 1.804907395596 * H N +
      B81N14.excess true N + 0.13074 * (Side75A15.collisions N).card := by
  have hp := P13.hpos (above hn)
  have h := Article169.A86N04.price hn he
    (x := mass N + (∑ p ∈ B81N14.rows N, middlePay N p) + 2.4 * Quartic70.fourth N - B81N14.excess true N -
      0.13074 * (Side75A15.collisions N).card - 4000 * (H N / 10^150))
    (c := 0.3948) (d := 0.252691424)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [grouped hn])
  linarith only [h,hp,R71A08.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]

open A86N04 (lateRow middle)
open A81N14 (incidence)

/-- The remaining headroom on actual one-anchor rows after moving the
cutoff, and the full slot on all unused rows. -/
def unclaimed (N : ℕ) :=
  (∑ p ∈ V20.survivors N \ both N, slot (Base60.a N p) (Base60.b N p)) +
  ∑ p ∈ both N, (middle N p - middlePay N p)

theorem unclaimed_lb (N : ℕ) :
    0.538604757 * (∑ p ∈ both N, (A81N07.u N p:ℝ)) ≤ unclaimed N := by
  unfold unclaimed
  refine le_add_of_nonneg_of_le (sum_nonneg fun p _ => ?_) ?_
  · unfold slot
    split_ifs <;> norm_num
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hv := Article169.A81N14.surv hp
  have hk : (start N p).card = 1 :=
    (mem_union.mp hp).elim (fun h => (BP01.active_data h).2.2)
      (fun h => (BP01.active_data h).2.2)
  have h := middle_cap hv
  unfold middle A81N07.u
  rw [hk,Article169.B76N16.js hv] at h
  rw [Article169.B76N16.js hv]
  push_cast at h ⊢
  linarith only [h]

theorem strip_bound (hn : threshold ≤ N) :
    residual N + late N + unclaimed N + (∑ p ∈ V20.survivors N, middlePay N p) ≤
      mass N + A81N14.returned N + B81N14.free N +
        (∑ p ∈ B81N14.rows N, middlePay N p) := by
  have hs : both N ⊆ V20.survivors N := fun _ hp => Article169.A81N14.surv hp
  have ha : A81N14.signed N + (∑ p ∈ both N, lateRow N p) + (∑ p ∈ both N, middle N p) ≤
      ∑ p ∈ both N, slot (Base60.a N p) (Base60.b N p) := by
    rw [A81N14.signed,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have h := A86N04.disjoint_charge hn (hs hp)
    refine le_trans (by linarith only [h] :
      A81N14.row N p + lateRow N p + middle N p ≤
        A81N14.row N p + incidence N p - deposit N p + middle N p) ?_
    exact (mem_union.mp hp).elim (Article169.A86N04.one hn) (Article169.A86N04.one hn)
  have hb := sum_le_sum (s := V20.survivors N \ both N)
    fun _ hp => A86N04.disjoint_charge hn (mem_sdiff.mp hp).1
  rw [sum_add_distrib] at hb
  have hd : (∑ p ∈ B81N14.rows N, (deposit N p - middlePay N p)) ≤
      ∑ p ∈ V20.survivors N \ both N, (deposit N p - middlePay N p) :=
    sum_le_sum_of_subset_of_nonneg (fun _ hp => Article169.B81N14.row_sub hp)
      (fun _ hp _ => sub_nonneg.mpr (middle_deposit hn (mem_sdiff.mp hp).1))
  rw [sum_sub_distrib,sum_sub_distrib] at hd
  rw [← A81N14.signed_eq,late,← sum_sdiff hs,← sum_sdiff hs (f := middlePay N),
    B81N14.free,A81N14.unused,unclaimed,sum_sub_distrib,mass,
    ← sum_sdiff hs (f := fun p => slot (Base60.a N p) (Base60.b N p))]
  linarith only [ha,hb,hd]

theorem middle_lower (hn : threshold ≤ N) (he : Even N) :
    0.0224324614095 * (H N + H N / log N) ≤
      (∑ p ∈ V20.survivors N, middlePay N p) + left N := by
  have h4 := Article169.A77N17.new04 hn he
  have h5 := Article169.A77N17.new05 hn he
  rw [Article169.A78N06.block_cross (by decide : 4 ∈ Ico 3 12)] at h4
  rw [Article169.A78N06.block_cross (by decide : 5 ∈ Ico 3 12)] at h5
  have hf (i : ℕ) : Article169.Next75A17.fee N i ≤ Next75A17.pairErr N :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  have heq : (∑ p ∈ V20.survivors N, middlePay N p) =
      0.0570328 * BQ16.cross N 0 4 + 0.0909909 * BQ16.cross N 0 5 := by
    rw [BQ16.cross,BQ16.cross,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    change middlePay N p = 0.0570328 * (((start N p).card:ℝ) * countAt N p 4) +
      0.0909909 * (((start N p).card:ℝ) * countAt N p 5)
    unfold middlePay
    ring
  have hp := P13.hpos (above hn)
  have hg : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h4,h5,hf 14,hf 15,hg,heq,left_ge hn he,Article169.Next75A17.base_id N,
    R71A08.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem residual_net (hn : threshold ≤ N) (he : Even N) :
    residual N - Rank86.kept N + unclaimed N + 2.4 * Quartic70.fourth N +
      0.7566492904015 * (H N / log N) ≤ 1.6769824412785 * H N := by
  have hm := middle_lower hn he
  unfold left used at hm
  linarith only [mass_upper hn he,strip_bound hn,A86N04.late_lower hn he,hm]

theorem open_margin (hn : threshold ≤ N) (he : Even N) :
    0.12969748077448643 * H N + 1.236328165939524246232 * (H N / log N) +
      0.178 * (unclaimed N + 2.4 * Quartic70.fourth N) <
      Rank86.openCost N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [Rank86.joint hn he,residual_net hn he]

theorem payment (hn : threshold ≤ N) (he : Even N) :
    0.05073930377448643 * H N + 1.236328165939524246232 * (H N / log N) +
      0.178 * (unclaimed N + 2.4 * Quartic70.fourth N) + B86N11.refund N <
      B86N11.due N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have ha := B86N11.paid hn he
  change Rank86.openCost N + _ ≤ _ at ha
  linarith only [open_margin hn he,ha]

theorem unclaimed_nn (N : ℕ) : 0 ≤ unclaimed N :=
  le_trans (by positivity) (unclaimed_lb N)

theorem net (hn : threshold ≤ N) (he : Even N) :
    0.05073930377448643 * H N < B86N11.due N - B86N11.refund N +
      0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h4 : 0 ≤ Quartic70.fourth N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [payment hn he,h4,unclaimed_nn N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms middle_deposit
#print axioms middle_lower
#print axioms residual_net
#print axioms open_margin
#print axioms payment
#print axioms net

section High
open A81N07 (u stage)
open A85N11 (adjusted)
open B86N11 (thin due)
open private Article169.A81N07.stage_eq Article169.A81N07.cnt Article169.A81N07.cut
  Article169.A81N07.side_cnt Article169.A81N07.mid_cnt from A81N07
open private Article169.BP11.cut_iff from Route59.P11
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.Next75A19.strip from Next75A19

def high (N : ℕ) (c : ℝ) := (pool N).filter fun p => ∀ q ∈ small N c, ¬ q ∣ N-p
def emptyBand (N : ℕ) := (thin N).filter fun p => Base60.b N p + u N p = 0
def singleBand (N : ℕ) := thin N \ emptyBand N
def zeroCost (N : ℕ) := ∑ p ∈ emptyBand N, adjusted N p
def oneCost (N : ℕ) := ∑ p ∈ singleBand N, adjusted N p

theorem sift_eq (N : ℕ) (c : ℝ) : Book52.sift N c = ((high N c).card:ℝ) := by
  rw [Book52.sift,expand _ _ _ (is_prime _ _),← mul_one (((high N c).card:ℝ)),
    ← nsmul_eq_mul,← sum_const,high,sum_filter]
  simp only [indicator,mul_one]

theorem high_sub (hn : threshold ≤ N) : emptyBand N ⊆ high N 0.16675 := by
  intro p hp
  obtain ⟨ht,hz⟩ := mem_filter.mp hp
  have hf := (mem_filter.mp (mem_filter.mp ht).1).1
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have ha : p ∈ stage N := mem_filter.mpr ⟨hv,(mem_filter.mp hf).2⟩
  rw [Article169.A81N07.stage_eq,A78N02.stage] at ha
  obtain ⟨ha,hs⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha,fun q hq hd => ?_⟩
  obtain ⟨hq,hl,hu⟩ := mem_filter.mp hq
  have hpr := (mem_filter.mp hq).2
  have hlow : ¬ V04.size N q < 0.105 := fun h => hs q (mem_filter.mpr ⟨hq,h,hu⟩) hd
  have hg : q ∈ Article169.Next75A19.strip N 0.105 0.16675 :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Article169.BP11.cut_iff hn hpr).mpr hl),hpr⟩,
      fun h => hlow ((Article169.BP11.cut_iff hn hpr).mp (mem_range.mp (mem_filter.mp h).1))⟩,hu⟩
  have hpos : 0 < Article169.A81N07.cnt N p 0.105 0.16675 :=
    card_pos.mpr ⟨q,mem_filter.mpr ⟨hg,hd⟩⟩
  rw [Article169.A81N07.cut hn p (b:=0.1345) (by norm_num) (by norm_num),
    Article169.A81N07.side_cnt hn hv,Article169.A81N07.mid_cnt hn,hz] at hpos
  exact lt_irrefl _ hpos

theorem empty_price (hn : threshold ≤ N) (hp : p ∈ emptyBand N) :
    adjusted N p + Base57.cost N p ≤ 0.178 := by
  obtain ⟨ht,hz⟩ := mem_filter.mp hp
  have hf := (mem_filter.mp (mem_filter.mp ht).1).1
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have hb : Base60.b N p = 0 := by omega
  rw [Article169.BQ16.side_eq hv] at hz
  have h1 : countAt N p 1 = 0 := by omega
  have h2 : countAt N p 2 = 0 := by omega
  have hs := Exact78.side_cap N p
  rw [h1,h2,Nat.cast_zero] at hs
  rw [A85N11.adjusted_eq hf hn,A81N07.hits,hb,h2,Exact78.raw,Base57.score]
  norm_num [Nat.choose]
  linarith only [hs]

/-- Move the unmarked part of the bill to an arbitrary higher sieve.
The part with a divisor below the new cutoff has the smaller price. -/
theorem shift_row (hn : threshold ≤ N) (hp : p ∈ emptyBand N) (c : ℝ) :
    adjusted N p ≤ c - 0.1165 + if p ∈ high N c then 0.2945 - c else 0 := by
  have h := empty_price hn hp
  have hpool := (mem_filter.mp (high_sub hn hp)).1
  split
  · have hc : 0 ≤ Base57.cost N p := sum_nonneg fun _ _ => le_max_left _ _
    linarith only [h,hc]
  rename_i hno
  have hq : ¬ ∀ q ∈ small N c, ¬ q ∣ N-p := fun h => hno (mem_filter.mpr ⟨hpool,h⟩)
  push Not at hq
  obtain ⟨q,hq,hd⟩ := hq
  have h0 : 0 < N-p := zero_lt_one.trans (mem_filter.mp hpool).2.1
  have hpr := (mem_filter.mp (mem_filter.mp hq).1).2
  have hsmall : V04.size N q < c := (mem_filter.mp hq).2.1
  have hx : Base57.pay N q ≤ Base57.cost N p :=
    single_le_sum (f:=Base57.pay N) (fun _ _ => le_max_left _ _)
      (Nat.mem_primeFactors.mpr ⟨hpr,hd,h0.ne'⟩)
  have hy : 0.2945 - V04.size N q ≤ Base57.pay N q := le_max_right _ _
  linarith only [h,hx,hy,hsmall]

def offcut (N : ℕ) (c : ℝ) := high N c \ emptyBand N

theorem shift (hn : threshold ≤ N) {c : ℝ} (_hc : 0.16675 ≤ c) :
    zeroCost N + (c - 0.1165) * (offcut N 0.16675).card +
      (0.2945 - c) * (offcut N c).card ≤
    (c - 0.1165) * Book52.sift N 0.16675 + (0.2945 - c) * Book52.sift N c := by
  have h := sum_le_sum (s:=emptyBand N) fun _ hp => shift_row hn hp c
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at h
  have h1 := congrArg (Nat.cast (R:=ℝ))
    (card_sdiff_add_card_eq_card (high_sub hn))
  have h2 := congrArg (Nat.cast (R:=ℝ))
    (card_sdiff_add_card_inter (high N c) (emptyBand N))
  rw [inter_comm (high N c)] at h2
  push_cast at h1 h2
  rw [sift_eq,sift_eq,← h1,← h2]
  unfold zeroCost offcut
  linarith only [h]

theorem split_due (N : ℕ) : due N = oneCost N + zeroCost N :=
  (sum_sdiff (show emptyBand N ⊆ thin N from filter_subset _ _)).symm

end High

namespace Root
open Duo55 Kernel53 Scheme53 Ideal53 Ux17
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
open Core53 GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear Moment79
open private Article169.A85N11.Shift.injective_sum from A85N11
variable {Y : ℝ}

/- The translated root test at the new cutoff. Use the same corrected
error account as for Rank86, including when the amplitude vanishes. -/
open Bias79 (Model bias)
variable {B : Finset ℕ} {q m : ℕ}
private theorem sub (N : ℕ) : small N ordinary ⊆ small N 0.16675 := by
  intro p hp
  obtain ⟨h,h',h''⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h,h'.trans_le (by norm_num [ordinary]),h''⟩

private theorem part (h : Model N B Y) (hs : separated N m 0.16675)
    (hq : q ∈ (modulus (small N 0.16675)).divisors) :
    bias (modulus B) Y (Nat.lcm m q) =
      (Y / m.totient) * (if B ⊆ q.primeFactors then gMul gShift q else 0) := by
  have hm : Nat.Coprime m (modulus (small N 0.16675)) := Nat.coprime_prod_right_iff.mpr hs
  have hd := (Nat.mem_divisors.mp hq).1
  have hp := is_prime N 0.16675
  have hb := fun p (hh : p ∈ B) ↦ hp p ((sub N) (h.sub hh))
  have hq' := Nat.Coprime.of_dvd_right hd hm
  have hs' := Nat.squarefree_prod_primeFactors (modulus (small N 0.16675))
  rw [show (modulus (small N 0.16675)).primeFactors = small N 0.16675 from
    Nat.primeFactors_prod hp] at hs'
  have hsq := hs'.squarefree_of_dvd hd
  have hdiv : modulus B ∣ m*q ↔ B ⊆ q.primeFactors := by
    have hc : (modulus B).Coprime m :=
      (Nat.coprime_prod_right_iff.mpr (fun p h' ↦ hs p ((sub N) (h.sub h')))).symm
    constructor
    · intro a
      have he := Nat.primeFactors_mono (hc.dvd_of_dvd_mul_left a) (Nat.pos_of_mem_divisors hq).ne'
      rwa [show (modulus B).primeFactors = B from Nat.primeFactors_prod hb] at he
    · intro a
      have hx : modulus B ∣ ∏ p ∈ q.primeFactors, p := prod_dvd_prod_of_subset _ _ _ a
      rw [Nat.prod_primeFactors_of_squarefree hsq] at hx
      exact dvd_mul_of_dvd_right hx _
  simp only [hq'.lcm_eq_mul,bias,hdiv]
  split
  · rw [S09.gMul_gShift hsq,Nat.totient_mul hq',Nat.cast_mul]
    ring
  · ring

private def change (N b : ℕ) (Y : ℝ) (up : Bool) (D : ℝ) (m : ℕ) :=
  ∑ q ∈ (modulus (small N 0.16675)).divisors,
    Kernel53.coeff up N 0.16675 D q * Bias79.rest N b Y (Nat.lcm m q)

private theorem split_test (h : Model N B Y) (hs : separated N m 0.16675) (up : Bool) (D : ℝ) :
    test up N m 0.16675 D (realAP N) - center up N m 0.16675 D =
    change N (modulus B) Y up D m + (Y / m.totient) *
      response (small N 0.16675) B gShift (Kernel53.coeff up N 0.16675 D) := by
  rw [test_eq hs,change,response,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [Bias79.rest,part h hs hq]
  ring

private theorem estimate (hn : threshold ≤ N) (he : Even N) (h : Model N B Y)
    (hs : separated N m 0.16675) (up : Bool) (D : ℝ) :
    |test up N m 0.16675 D (realAP N) - center up N m 0.16675 D| ≤
      |change N (modulus B) Y up D m| +
      (1/10^8 * (T09.X N * Q11.density (small N 0.16675))) * (1 / m.totient) := by
  rw [split_test h hs]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg m.totient : (0:ℝ) ≤ m.totient)]
  refine (mul_le_mul (div_le_div_of_nonneg_right h.amp (Nat.cast_nonneg _))
    (Smooth79.response_le hn he (by norm_num) (h.sub.trans (sub N)) h.big up D) (abs_nonneg _)
    (div_nonneg (BL01.mass_nonneg N) (Nat.cast_nonneg _))).trans_eq ?_
  ring
private theorem test_price (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y)
    (up : Bool) (m : ℕ) (T : ℝ) (hs : separated N m 0.16675) :
    |test up N m 0.16675 T (realAP N) - price up N m 0.16675 T (T09.X N)| ≤
      |change N (modulus B) Y up T m| +
       (1/10^8 * (T09.X N * Q11.density (small N 0.16675))) * (1 / m.totient) +
       0.000001 * |Bias79.rest N (modulus B) Y m| := by
  refine (abs_sub_le _ (Ux17.center up N m 0.16675 T) _).trans
    (add_le_add (estimate hn he hM hs _ _) ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  have hsep : separated N m ordinary := fun p hp => hs p (sub N hp)
  rw [Bias79.zero_base hM hsep]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact A81N07.small_beta hn he (by norm_num) (by norm_num) _ _

def radius (N : ℕ) := (N:ℝ)^(0.499899:ℝ)

theorem delta (hn : threshold ≤ N) (he : Even N) :
    Book52.sift N 0.16675 ≤ price true N 1 0.16675 (radius N) (T09.X N) +
      0.000186000186 * H N +
      (1/10^8) * (T09.X N * Q11.density (small N 0.16675)) := by
  obtain ⟨a⟩ := exists_account hn he
  have hs : separated N 1 0.16675 := fun _ _ => Nat.coprime_one_left _
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hl : Kernel53.level N 0.16675 (radius N) ≤ radius N := by
    unfold Kernel53.level Core53.z radius
    exact max_le (rpow_le_rpow_of_exponent_le hN (by norm_num)) le_rfl
  obtain ⟨ht,hu⟩ := Article169.A85N11.Shift.injective_sum hn 0.16675 (by norm_num)
    (modulus a.B) a.Y true {1} (fun _ => radius N)
    (by simpa using And.intro (show 0 < (1:ℕ) by decide) (And.intro (Nat.coprime_one_left N) hs))
    (by simpa [radius] using hl)
  rw [sum_singleton] at ht
  change |change N (modulus a.B) a.Y true (radius N) 1| ≤ _ at ht
  have ht1 := ht.trans a.cost
  have ht2 : |Bias79.rest N (modulus a.B) a.Y 1| ≤ 0.000186 * H N :=
    le_trans (single_le_sum (f:=fun m => |Bias79.rest N (modulus a.B) a.Y m|)
      (fun _ _ => abs_nonneg _) (hu (mem_singleton_self _))) a.cost
  have ha : Book52.sift N 0.16675 ≤ test true N 1 0.16675 (radius N) (realAP N) := by
    refine le_trans (le_of_eq ?_) (Test53.tests hn he (by norm_num : (0:ℝ) < 0.16675) 1 (radius N)).2
    rw [← V04.sift_mark,Book52.sift]
    exact congrArg (sumAP N (small N 0.16675)) (show (fun _ => (1:ℝ)) = V04.mark N 1 (fun _ => 1) by funext p; simp [V04.mark])
  rcases a.spec with hy|⟨hm,_⟩
  · simp only [Bias79.rest,Bias79.bias,hy,zero_div,ite_self,sub_zero,change] at ht1 ht2
    rw [← test_eq hs] at ht1
    have hu' := mul_le_mul (A81N07.small_beta hn he (by norm_num : (0.01:ℝ) ≤ 0.16675)
      (by norm_num) true (radius N)) ht2 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hu'
    unfold Ux17.E at hu'
    rw [Ux17.center,T04.center] at ht1
    linarith only [ha,(abs_le.mp ht1).2,(abs_le.mp hu').2,
      mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.16675).le]
  have ht3 := test_price hn he hm true 1 (radius N) hs
  rw [Nat.totient_one,Nat.cast_one,div_one,mul_one] at ht3
  linarith only [ha,(abs_le.mp ht3).2,ht1,ht2]

theorem density (hn : threshold ≤ N) (he : Even N) :
    Q11.density (small N 0.16675) * Kernel53.factor true N 0.16675 (radius N) +
      (1/10^8) * Q11.density (small N 0.16675) ≤ 8.001617 * CN N / log N := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hl := log_pos hN
  have heq : log (Kernel53.level N 0.16675 (radius N)) / log (Core53.z N 0.16675) =
      0.499899/0.16675 := by
    rw [Kernel53.level,Core53.z,radius,max_eq_right
      (Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num : (0.16675:ℝ) ≤ 0.499899)),
      log_rpow hp,log_rpow hp,mul_div_mul_right _ _ hl.ne']
  have hf : Kernel53.factor true N 0.16675 (radius N) * 0.499899 ≤
      cBuchstab * 0.16675 + 1 / 10^22 := by
    have hε := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^22)
      (pow_le_pow_right₀ (by norm_num) (by decide : 22 ≤ 9995))
    simp only [Kernel53.factor,ite_true,heq]
    rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num),
      S12.preGen_error,add_mul,div_div_eq_mul_div,div_mul_cancel₀ _ (by norm_num : (0.499899:ℝ) ≠ 0)]
    exact add_le_add le_rfl ((mul_le_mul hε (by norm_num : (0.499899:ℝ) ≤ 1)
      (by norm_num) (by norm_num)).trans (by norm_num))
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (positive_density he 0.16675).le) hl.le
  have hd := BD10.density_upper hn he (by norm_num : (0.01:ℝ) ≤ 0.16675) (by norm_num)
  have hc := A86N10.paired_density hn he (by norm_num : (0.01:ℝ) ≤ 0.16675) (by norm_num)
  apply (le_div_iff₀ hl).mpr
  linarith only [h,hc,hd,Sector.cn N]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    Book52.sift N 0.16675 ≤ 8.001812 * H N := by
  have h0 : 0 ≤ 8.001617 * CN N / log N :=
    div_nonneg (mul_nonneg (by norm_num) (by linarith only [Sector.cn N])) (log_natCast_nonneg N)
  have ha := (mul_le_mul_of_nonneg_left (density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (BL01.mass_le hn) h0)
  have hx : 1.000001 * N / log N * (8.001617 * CN N / log N) =
      (1.000001 * 8.001617) * H N := by unfold H; ring
  rw [hx] at ha
  have hd := delta hn he
  rw [price,Nat.totient_one,Nat.cast_one,div_one] at hd
  linarith only [ha,hd,P13.hpos (above hn)]

end Root

#print axioms Root.delta
#print axioms Root.upper
#print axioms shift

/-- The first term charges exactly the prime divisors still present.
The second returns the entire unit for every excluded sieve survivor. -/
def returnHigh (N : ℕ) := (∑ p ∈ emptyBand N, Base57.cost N p) +
    0.178 * (offcut N 0.16675).card

theorem returnHigh_nn (N : ℕ) : 0 ≤ returnHigh N :=
  add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_left _ _) (by positivity)

theorem zero_bound (hn : threshold ≤ N) (he : Even N) :
    zeroCost N + returnHigh N ≤ 1.424322536 * H N := by
  have ha := sum_le_sum (s:=emptyBand N) fun _ hp => empty_price hn hp
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at ha
  have hb := Root.upper hn he
  rw [sift_eq,← card_sdiff_add_card_eq_card (high_sub hn),Nat.cast_add] at hb
  unfold zeroCost returnHigh offcut
  linarith only [ha,hb]

theorem rough_zero (hn : threshold ≤ N) (he : Even N) :
    0.178 * (A85N18.roughCost N + A85N18.edgeCost N) +
      zeroCost N + returnHigh N ≤ 1.760890505086 * H N := by
  have h := B86N18.residual_bound hn he
  change A85N18.roughCost N + A85N18.edgeCost N ≤ _ at h
  linarith only [h,zero_bound hn he]

theorem rough_zero_net (hn : threshold ≤ N) (he : Even N) :
    0.178 * (A85N18.roughCost N + A85N18.edgeCost N - Rank86.kept N +
      unclaimed N + 2.4 * Quartic70.fourth N + 0.7566492904015 * (H N / log N)) +
      zeroCost N + returnHigh N ≤ 1.722825410547573 * H N := by
  change 0.178 * (residual N - _ + _ + _ + _) + _ + _ ≤ _
  linarith only [residual_net hn he,zero_bound hn he]

/-- Only the one-mark bill remains on the right. The two disjoint
credits are kept as observed quantities, with no lower-bound hypothesis. -/
theorem single_margin (hn : threshold ≤ N) (he : Even N) :
    returnHigh N + B86N11.refund N + 1.236328165939524246232 * (H N / log N) +
      0.178 * (unclaimed N + 2.4 * Quartic70.fourth N) <
      oneCost N + 1.37358323222551357 * H N +
        0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [payment hn he,split_due N,zero_bound hn he]

#print axioms high_sub
#print axioms returnHigh_nn
#print axioms zero_bound
#print axioms rough_zero
#print axioms rough_zero_net
#print axioms single_margin
end Article169.C86N07
