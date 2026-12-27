import Rank86
import B86N11
import B86N18
import A85N15

/-! The pair reserve on rows with an anchor is distinct from all free
doubles. Use it on the single-anchor side pairs, and use only the
unspent high-multiplicity charge for the missed mixed incidence. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.C86N19
open Finset Real Sift Base59 Anchor57 Charge55
open BQ16 (countAt)
open Base60 (b)
open A85N11 (returned adjusted)
open private Article169.R70A15.budget from R70A15
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.B76N16.sides Article169.B76N16.js Article169.B76N16.bounds from B76N16
open private Article169.B81N14.excess_row from B81N14
variable {N p : ℕ}

def outside (N : ℕ) := V20.survivors N \ Unified77.free N
def pairs (N : ℕ) := ∑ p ∈ outside N, ((b N p).choose 2:ℝ)
def singlePairs (N : ℕ) := ∑ p ∈ single N, ((b N p).choose 2:ℝ)
def negative (N : ℕ) := ∑ p ∈ Unified77.free N, max (-adjusted N p) 0

theorem negative_nn (N : ℕ) : 0 ≤ negative N :=
  sum_nonneg fun _ _ ↦ le_max_right _ _

theorem singles_le (N : ℕ) : singlePairs N ≤ pairs N := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
  intro p hp
  obtain ⟨h,h1⟩ := mem_filter.mp hp
  refine mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun hf ↦ ?_⟩
  have h0 : (start N p).card = 0 := (mem_filter.mp hf).2
  omega

theorem returned_pairs (N : ℕ) :
    0.1559 * pairs N + negative N ≤ returned N := by
  unfold returned pairs negative outside
  rw [mul_sum]
  refine add_le_add (sum_le_sum fun p hp ↦ ?_) le_rfl
  rw [A85N11.paid_pair (mem_sdiff.mp hp).1]
  exact le_add_of_nonneg_right (by positivity)

private theorem pair_table : ∀ k ∈ range 12, ∀ m ∈ range 10,
    100*k + 120*m ≤ 1148 →
    2722 * (k * m.choose 2) ≤ (if k = 0 then 0 else 15590 * m.choose 2) +
      297 * k.choose 4 := by decide +kernel

/-- The 011 test counts a pair once per anchor. The fourth-order
correction prevents an unrestricted multiplicity charge. -/
theorem multiplicity :
    0.02722 * Fine66.tri N 0 1 ≤ 0.1559 * pairs N + 0.00297 * Quartic70.fourth N := by
  have h (p : ℕ) (hp : p ∈ V20.survivors N) :
      0.02722 * ((countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ)) ≤
      (if p ∈ outside N then 0.1559 * ((b N p).choose 2:ℝ) else 0) +
        0.00297 * ((start N p).card.choose 4:ℝ) := by
    have hb := Article169.R70A15.budget hp
    have heq : countAt N p 0 = (start N p).card := rfl
    have hm : countAt N p 1 ≤ b N p := by rw [Article169.BQ16.side_eq hp]; omega
    by_cases hf : (start N p).card = 0
    · rw [heq,hf,Nat.cast_zero,zero_mul,mul_zero]
      split <;> positivity
    have ho : p ∈ outside N := mem_sdiff.mpr ⟨hp,fun h ↦ hf (mem_filter.mp h).2⟩
    have ht := pair_table (start N p).card (mem_range.mpr (by omega)) (b N p)
      (mem_range.mpr (by omega)) hb
    rw [ite_eq_right hf] at ht
    have hu := (Nat.cast_le (α:=ℝ)).mpr ht
    have hv := (Nat.cast_le (α:=ℝ)).mpr
      (Nat.mul_le_mul_left (start N p).card (Nat.choose_le_choose 2 hm))
    push_cast at hu hv
    rw [heq,ite_eq_left ho]
    linarith only [hu,hv]
  have ht := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,← mul_sum,← mul_sum,← mul_sum] at ht
  rw [show (V20.survivors N).filter (fun p ↦ p ∈ outside N) = outside N from
    filter_mem_eq_inter.trans (inter_eq_right.mpr sdiff_subset)] at ht
  exact ht

theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.00004425206424 * H N + 0.00005469 * (H N / log N) < 0.1559 * pairs N := by
  obtain ⟨f,hf⟩ := A85N15.schedule hn he
  have hh := P13.hpos (above hn)
  linarith only [multiplicity (N:=N),A85N15.lower011 hn he hf,A85N15.fourth hn he hf,
    hf.cap,hf.nn 1,hf.nn 2,hf.nn 4,hh,div_nonneg hh.le (log_natCast_nonneg N)]

theorem returned_pos (hn : threshold ≤ N) (he : Even N) :
    0.00004425206424 * H N + 0.00005469 * (H N / log N) + negative N <
      A85N11.returned N := by
  linarith only [positive hn he,returned_pairs N]

theorem unused_pairs (hn : threshold ≤ N) :
    0.0221 * pairs N ≤ A86N11.unused N 0.0221 := by
  have hs : Unified77.free N ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (Support77.clean hn hp)).1
  have hd : ((A86N11.doubles N).card:ℝ) ≤
      ∑ p ∈ Unified77.free N, ((b N p).choose 2:ℝ) := by
    have ht : A86N11.doubles N ⊆ Unified77.free N := fun p hp ↦
      (mem_filter.mp (mem_filter.mp hp).1).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ ↦ Nat.cast_nonneg _))
    rw [show ((A86N11.doubles N).card:ℝ) = ∑ _ ∈ A86N11.doubles N, (1:ℝ) by simp]
    exact sum_le_sum fun _ hp ↦ by rw [(mem_filter.mp hp).2,Nat.choose_self,Nat.cast_one]
  unfold A86N11.unused pairs outside
  rw [A86N11.pair_count,← sum_sdiff hs]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ ↦ le_max_right _ _)
  linarith only [hd]

theorem refund_pairs (hn : threshold ≤ N) :
    0.178 * pairs N + negative N + 0.356 * A78N17.plus00 N + B86N11.spare N ≤
      B86N11.refund N := by
  unfold B86N11.refund
  linarith only [returned_pairs N,unused_pairs hn]

/- Reprice the missed side incidence. On two anchors, the unused
amount per member of the side set is 2*0.629604757 - 0.3948.
The signed isolation correction supplies the entire fourth moment
without a separate analytic upper bound in the joint account. -/
open B81N14 (rows deposit anchor demand excess)
local notation "sides" => Article169.B76N16.sides

private theorem schedule {k j m : ℕ} (hk : 2 ≤ k) (hm : m ≤ j)
    (hb : 100*k+120*j ≤ 1148) :
    demand true k j + 0.631340723 * ((k:ℝ)*m) +
      3 * (k.choose 4:ℝ) + 2 * (k.choose 2:ℝ) - k - 3 * (k.choose 3:ℝ) ≤
      (k:ℝ)*(k-2:ℝ) + 0.629604757*k*j + ((k-1).choose 3:ℝ) +
      0.398271932 * ((k.choose 2:ℝ)*m) := by
  have hm' := (Nat.cast_le (α:=ℝ)).mpr hm
  have hm0 := Nat.cast_nonneg (α:=ℝ) m
  have hu : k ≤ 11 := by omega
  have hj : j ≤ (1148-100*k)/120 := by omega
  interval_cases k <;>
    norm_num [demand,B81N14.third,B81N14.side,B81N14.fourth,Nat.choose] at hj ⊢ <;>
    (first
    | (have hh := (Nat.cast_le (α:=ℝ)).mpr hj; push_cast at hh; linarith only [hh,hm',hm0])
    | (have hh : (j:ℝ) ≤ 0 := by simp [hj]
       linarith only [hh,hm',hm0]))

private def atRow (N p : ℕ) :=
  0.631340723 * ((Base60.a N p:ℝ)*b N p) -
  0.398271932 * (((Base60.a N p).choose 2:ℝ)*b N p) +
  3 * ((Base60.a N p).choose 4:ℝ) + 2 * ((Base60.a N p).choose 2:ℝ) -
  Base60.a N p - 3 * ((Base60.a N p).choose 3:ℝ)

private theorem row (hn : threshold ≤ N) (hp : p ∈ rows N) :
    atRow N p ≤ R66A11.slack N p + deposit N p + anchor N p -
      demand true (start N p).card (sides N p).card := by
  obtain ⟨hc,hn1⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  have hm : b N p ≤ (sides N p).card := by rw [Article169.B76N16.js hv]; omega
  by_cases h2 : 2 ≤ (start N p).card
  · have h := B81N14.revenue hp
    dsimp only at h
    unfold atRow Base60.a anchor
    linarith only [h,schedule h2 hm (Article169.B76N16.bounds hn hv).1]
  have hne : (start N p).card ≠ 1 := fun h => hn1 (mem_filter.mpr ⟨hc,h⟩)
  have hz : (start N p).card = 0 := by omega
  have h : atRow N p = 0 := by simp [atRow,Base60.a,hz]
  rw [h]
  exact Article169.B81N14.excess_row true hn hp

theorem mixed (hn : threshold ≤ N) :
    0.631340723 * Base60.mixed N + 3 * Quartic70.fourth N + 2 * BQ16.diag N 0 +
      ((single N).card:ℝ) ≤ J12a.bandCount N 0 + 3 * Base58.triples N +
      0.631340723 * Base60.hitsOne N + 0.398271932 * Base60.missed N +
        excess true N + 2400 * (H N / 10^150) := by
  have hs : single N ⊆ Base57.clean N := filter_subset _ _
  have hc : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hr : (∑ p ∈ rows N, atRow N p) ≤ excess true N :=
    sum_le_sum fun p hp => row hn hp
  have ho : (∑ p ∈ V20.survivors N \ Base57.clean N, atRow N p) ≤
      ∑ _p ∈ V20.survivors N \ Base57.clean N, (1200:ℝ) := by
    refine sum_le_sum fun p hp ↦ ?_
    have hv := (mem_sdiff.mp hp).1
    have hb := Article169.R70A15.budget hv
    have ha : (Base60.a N p:ℝ) ≤ 11 := by unfold Base60.a; exact_mod_cast (show (start N p).card ≤ 11 by omega)
    have hm : (b N p:ℝ) ≤ 9 := by exact_mod_cast (show b N p ≤ 9 by omega)
    have h' := mul_le_mul ha hm (Nat.cast_nonneg _) (by norm_num)
    have hx : Base60.a N p ≤ 11 := by exact_mod_cast ha
    have hx4 := (Nat.cast_le (α:=ℝ)).mpr (Nat.choose_le_choose 4 hx)
    have hx2 := (Nat.cast_le (α:=ℝ)).mpr (Nat.choose_le_choose 2 hx)
    norm_num [Nat.choose] at hx2 hx4
    have hq : ((Base60.a N p).choose 4:ℝ) ≤ 330 := by exact_mod_cast hx4
    have hd : ((Base60.a N p).choose 2:ℝ) ≤ 55 := by exact_mod_cast hx2
    unfold atRow
    linarith only [h',hq,hd,Nat.cast_nonneg (α:=ℝ) (Base60.a N p),
      Nat.cast_nonneg (α:=ℝ) ((Base60.a N p).choose 3),mul_nonneg (Nat.cast_nonneg (α:=ℝ) ((Base60.a N p).choose 2))
      (Nat.cast_nonneg (α:=ℝ) (b N p))]
  have h1 : (∑ p ∈ single N, atRow N p) = 0.631340723 * Base60.hitsOne N - (single N).card := by
    rw [Base60.hitsOne,mul_sum,show ((single N).card:ℝ) = ∑ _ ∈ single N, (1:ℝ) by simp,
      ← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    norm_num [atRow,Base60.a,(mem_filter.mp hp).2,Nat.choose]
  have ht : (∑ p ∈ V20.survivors N, atRow N p) =
      0.631340723 * Base60.mixed N - 0.398271932 * Base60.missed N +
        3 * Quartic70.fourth N + 2 * BQ16.diag N 0 - J12a.bandCount N 0 -
        3 * Base58.triples N := by
    rw [← BM13.count]
    simp only [atRow,Base60.mixed,Base60.missed,sum_sub_distrib,sum_add_distrib,← mul_sum]
    rfl
  rw [rows,sum_sdiff_eq_sub hs] at hr
  rw [sum_sdiff_eq_sub hc,sum_const,nsmul_eq_mul] at ho
  linarith only [hr,ho,h1,ht,BN09.exceptional_card hn]

theorem pool (hn : threshold ≤ N) :
    A86N18.pool N + 3 * Quartic70.fourth N + 2 * BQ16.diag N 0 + 0.631340723 * Base60.mixed N ≤
      J12a.bandCount N 0 + 3 * Base58.triples N + 0.398271932 * Base60.missed N +
      0.298007390 * singlePairs N + excess true N + 2400 * (H N / 10^150) := by
  have hh := mixed hn
  unfold Base60.hitsOne at hh
  unfold A86N18.pool A86N18.tariff singlePairs
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,← mul_sum]
  linarith only [hh,P13.hpos (above hn)]


open A85N18 (live edgeCost roughCost relief rate base)
open A86N18 (unused spare)
open private Article169.A85N04.widened from A85N04
open private Article169.A79N03.first Article169.A79N03.pair_loss from A79N03
open private Article169.Next75A17.fee from Next75A17
open private Article169.Next75A17.base_id from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02 from A77N17
open private Article169.A79N03.mixed_upper Article169.A79N03.triple_loss from A79N03
open private Article169.R70A16.loss from R70A16

def rebate (N : ℕ) := 2 * B76N17.singleErr N + Next75A17.pairErr N +
    3 * (A80N17.wideErr N - Next75A17.pairErr N) +
    4 * A78N17.plus00 N +
    0.5428 * (H N / log N)

theorem rebate_nn (hn : threshold ≤ N) : 0 ≤ rebate N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold rebate
  linarith only [hs,hp,Article169.A85N04.widened N,
    A78N17.plus_nonneg N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

open Rank86 (kept)
open A85N12 (saved rankCredit)
open B81N14 (carry singles)
open A81N14 (shortfall)
open private Article169.A77N16.shared Article169.A77N16.shared_nn from A77N16
theorem kept_major (hn : threshold ≤ N) (he : Even N) :
    excess true N + 0.106 * Next75A15.singlePairs N + A81N14.returned N ≤ kept N := by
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
  unfold kept saved rankCredit B81N14.common carry Window79.extra singles
  linarith only [ht,hj,A79N16.orient_nn N,A79N08.early_nn N,hb,hs,
    A78N03.credit_nonneg N 0.222,A79N08.choice_nonneg N,A79N13.returned_nonneg N,
    A79N13.anchorErr_nonneg N,A79N13.gain_nonneg N,hr,A79N04.Estimate.fee_nonneg N,
    A80N13.uplift_nonneg hn he,Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card,
    B81N14.free_nn N,Article169.A77N16.shared_nn N,A81N18.Reserve.third_nn N,
    ho]


def reserve (N : ℕ) := B86N11.refund N - 0.178 * 0.298007390 * singlePairs N +
  0.178 * (kept N - excess true N + relief N + 1.39099 * unused N 0.001248 +
    spare N + rebate N)

theorem reserve_floor (hn : threshold ≤ N) (he : Even N) :
    0.0000354 * H N + 0.0000438 * (H N / log N) + negative N +
      B86N11.spare N + 0.356 * A78N17.plus00 N < reserve N := by
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  have hj : 0 ≤ Next75A15.singlePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold reserve
  linarith only [refund_pairs hn, positive hn he, singles_le N, kept_major hn he,
    A85N18.relief_nn N,A86N18.unused_nn N 0.001248,A86N18.spare_nn N,rebate_nn hn,
    ht,hj,P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/- In the joint inequality, keep the measured triples instead of their
lower bound. On the first two side bands count the entire incidence,
including the difference between its weight and the uniform maximum. -/
open B81N14 (draw)
open private Article169.Incidence75.item Article169.Incidence75.kept
  Article169.Incidence75.cap Article169.Incidence75.bound from Incidence75
local notation "item" => Article169.Incidence75.item

private theorem exact_row (hp : p ∈ rows N) :
    2.4 * ((start N p).card.choose 3:ℝ) - 3 * ((start N p).card.choose 4:ℝ) +
      0.3948 * (((start N p).card.choose 2:ℝ) * b N p) +
      0.3948 * (item N p 3 + item N p 4 + item N p 5) +
      (R66A11.slack N p + deposit N p + anchor N p -
        demand true (start N p).card (sides N p).card) =
      Recovery67.extra N p + deposit N p + anchor N p := by
  have hv := (mem_inter.mp (mem_sdiff.mp hp).1).1
  rw [Article169.B76N16.js hv]
  unfold Article169.Incidence75.item Recovery67.extra demand
  push_cast
  norm_num [B81N14.side,B81N14.third,B81N14.fourth]
  ring

def medium (N : ℕ) := Side75A13.missed003 N + Next75A02.missed004 N + A76N13.missed005 N

theorem direct (hn : threshold ≤ N) :
    2.4 * (Base58.triples N - 330 * (H N / 10^150)) - 3 * Quartic70.fourth N +
      0.3948 * (Base60.missed N + medium N - 4840 * (H N / 10^150)) +
      excess true N + B81N14.free N + singles N ≤
      Finish67.spill N + A81N14.unused N + draw N := by
  have hw : Base60.missed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 2:ℝ) * b N p := by
    refine Article169.Incidence75.kept hn (fun p => ((start N p).card.choose 2:ℝ) * b N p)
      (fun p hp => ?_) (fun p hp => by simp [(mem_filter.mp hp).2])
    have hc := Article169.R70A15.budget hp
    exact Article169.Incidence75.bound hp (show b N p ≤ 11 by omega)
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  change Side75A13.missed003 N - _ ≤ _ at h3
  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have ht := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at ht
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hv := sum_congr (s₁ := rows N) rfl fun p hp => exact_row hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  have hs := A76N16.single_refund hn
  unfold R70A15.outside at hs
  unfold rows at hv
  unfold B81N14.excess B81N14.free singles draw rows medium
  simp only [sum_sub_distrib,sum_add_distrib]

  linarith only [hw,h3,h04,h05,ht,h4,hv,hs]

open private Article169.A77N16.loss from A77N16
open A85N12 (exists_account grouped before balance)
theorem counted (hn : threshold ≤ N) (he : Even N) :
    2.39031990309891 * H N + 6.16827 * (H N / log N) + kept N +
      2 * Base58.triples N + 0.3948 * (Base60.missed N + medium N + Article169.A77N16.shared N) <
      A81N14.residual N + (500/89)*Rank86.openCost N + 3 * Quartic70.fourth N +
        ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  obtain ⟨a⟩ := exists_account hn he
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have h3 := A85N12.lower_error a hn he
  have ht := Article169.A77N16.shared_nn N
  have h0 : 0 ≤ Article169.A77N16.loss N (Triple67.window N) :=
    sum_nonneg fun _ _ => abs_nonneg _
  unfold kept saved rankCredit B81N14.common Rank86.openCost B81N20.margin
  linarith only [hp,hh,direct hn,grouped a hn,before a hn he,balance a hn he,
    Product86.off_diagonal hn he,A79N04.book hn,Balance78.separate hn,h3,ht,h0,
    A85N12.fee_nn a hn 4,A81N14.signed_eq N,A86N11.budget hn he]

theorem net_price (hn : threshold ≤ N) (he : Even N) :
    A86N18.pool N + rebate N + 3 * Quartic70.fourth N ≤ 1.690969868 * H N + 0.298007390 * singlePairs N + excess true N +
      2 * Base58.triples N + 0.3948 * Base60.missed N := by
  have h := pool hn
  rw [BQ16.mixed_eq] at h
  have hp := P13.hpos (above hn)
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  have hf (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ => abs_nonneg _
  have hl (f : ℕ → Prop) [DecidablePred f] : 0 ≤ Article169.R70A16.loss N f :=
    sum_nonneg fun _ _ => ite_nonneg (abs_nonneg _) le_rfl
  unfold rebate
  linarith only [h,Article169.Next75A17.base_id N,
    Article169.A79N03.first hn he,hp,A78N17.price00 hn he,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,ht,
    Article169.A79N03.pair_loss N,Article169.A79N03.triple_loss N,
    hf 1,hf 4,hf 16,hf 17,(le_max_left _ _).trans (Next75A17.pure_bounds hn he).1,hl (fun k => 8 ≤ k ∧ k ≤ 9),hl (fun k => 4 ≤ k ∧ k ≤ 6),
    A85N04.error_budget hn he,R71A08.base_tight hn he,Article169.A79N03.mixed_upper hn he,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem net_residual (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N + relief N + 1.39099 * unused N 0.001248 + spare N + rebate N + 3 * Quartic70.fourth N ≤
      1.691184834 * H N + 0.298007390 * singlePairs N + excess true N +
      2 * Base58.triples N + 0.3948 * Base60.missed N := by
  have h := A86N18.envelope hn he (by norm_num : (0:ℝ) ≤ 0.001248)
  unfold rate base ordinary at h
  change roughCost N + edgeCost N + _ + _ + _ + _ + _ ≤ _
  linarith only [h,A86N18.cost_split N,net_price hn he,P13.hpos (above hn),
    A86N18.unused_nn N 0.001248,Nat.cast_nonneg (α:=ℝ) (live N).card]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.04548786529960 * H N + 1.09795 * (H N / log N) + reserve N +
      0.0702744 * (medium N + Article169.A77N16.shared N) <
      B86N11.due N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := B86N11.paid hn he
  change Rank86.openCost N + B86N11.refund N ≤ _ at h
  unfold reserve
  linarith only [h,counted hn he,net_residual hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.R71A12.family from R71A12
open private Article169.A76N13.family from A76N13
open private Article169.A77N16.loss_nn from A77N16

theorem medium_price (hn : threshold ≤ N) (he : Even N) :
    0.0004016532033972 * (H N + 0.99999999999 * (H N / log N)) ≤
      medium N + Article169.A77N16.shared N := by
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold medium Article169.A77N16.shared
  linarith only [h3,h4,h5,Article169.A77N16.loss_nn N (Article169.R71A12.family N),
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem thin (hn : threshold ≤ N) (he : Even N) :
    0.04555149123747 * H N + 1.0980220259378 * (H N / log N) + negative N +
      B86N11.spare N + 0.356 * A78N17.plus00 N <
      B86N11.due N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [margin hn he,reserve_floor hn he,medium_price hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms negative_nn
#print axioms singles_le
#print axioms returned_pairs
#print axioms multiplicity
#print axioms positive
#print axioms returned_pos
#print axioms unused_pairs
#print axioms refund_pairs
#print axioms mixed
#print axioms pool
#print axioms rebate_nn
#print axioms kept_major
#print axioms reserve_floor
#print axioms direct
#print axioms counted
#print axioms net_price
#print axioms net_residual
#print axioms margin
#print axioms medium_price
#print axioms thin
end Article169.C86N19
