import A86N04
import Rank86
import B86N11
import B86N18

/-! Charge single-anchor side collisions against the quadratic tariff
before pricing the third moment. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000
open scoped Classical
namespace Article169.C86N06
open Finset Real Sift Base59 Anchor57 Charge55 A85N12
open A81N14 (rough edge residual row shortfall)
open A85N18 (live otherSingles outside edgeCost roughCost relief gap rate base)
open A86N18 (pool tariff spare refund unused)
open Rank86 (kept)
open B81N14 (carry free singles excess)
open private Article169.A77N16.shared Article169.A77N16.shared_nn from A77N16
open private Article169.A85N04.widened from A85N04
open private Article169.A85N01.small_card Article169.A85N01.cp_nn from A85N01
open private Article169.A79N03.first Article169.A79N03.pair_loss from A79N03
open private Article169.Next75A17.fee from Next75A17
open private Article169.Next75A17.base_id from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02 from A77N17
open private Article169.A79N03.mixed_upper Article169.A79N03.triple_loss from A79N03
open private Article169.Side75A17.side_explicit_local from Side75A17
open private Article169.R70A16.loss from R70A16
variable {N p : ℕ}

def collisionPay (N : ℕ) := 0.13074 * ((Side75A15.collisions N).card:ℝ)
def balanceLeft (N : ℕ) := kept N - collisionPay N

theorem unspent (hn : threshold ≤ N) :
    0.106 * Next75A15.singlePairs N + A81N14.returned N + shortfall N +
      free N + excess true N + A79N08.choice N + A78N03.credit N 0.222 +
      A80N13.uplift N + 2 * A81N18.Reserve.third N ≤ balanceLeft N := by
  unfold balanceLeft collisionPay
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
    Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card,
    B81N14.free_nn N,B81N14.excess_nn true hn,Article169.A77N16.shared_nn N,A81N18.Reserve.third_nn N,
    ho]

theorem balanceLeft_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ balanceLeft N := by
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  have hs : 0 ≤ shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hj : 0 ≤ Next75A15.singlePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [unspent hn,ht,hs,hj,B81N14.free_nn N,B81N14.excess_nn true hn,
    A79N08.choice_nonneg N,A78N03.credit_nonneg N 0.222,A80N13.uplift_nonneg hn he,
    A81N18.Reserve.third_nn N]

def mass (N : ℕ) := ∑ p ∈ single N, ((Base60.b N p).choose 2:ℝ)

private theorem discount (b : ℕ) :
    0.04358 * (b.choose 2:ℝ) ≤ tariff b + (if 2 ≤ b then 0.13074 else 0) := by
  by_cases h : b < 4
  · interval_cases b <;> norm_num [tariff,Nat.choose]
  have hb : (4:ℝ) ≤ b := by exact_mod_cast (le_of_not_gt h)
  rw [tariff,Nat.cast_choose_two,ite_eq_left (by omega : 2 ≤ b)]
  nlinarith only [hb,sq_nonneg ((b:ℝ) - 4)]

private theorem low (hp : p ∈ A85N01.support N) : Base60.b N p ≤ 1 := by
  rcases mem_union.mp hp with h|h
  · obtain ⟨hc,h0⟩ := mem_filter.mp (mem_filter.mp h).1
    have hb := Article169.A85N01.small_card hc
    omega
  · obtain ⟨hc,h1,_⟩ := mem_filter.mp (mem_filter.mp h).1
    have hb := Article169.A85N01.small_card hc
    omega

theorem collision (N : ℕ) : 0.04358 * mass N ≤ spare N + collisionPay N := by
  have h : 0.04358 * mass N ≤
      ∑ p ∈ single N, ((if p ∉ A85N01.support N then tariff (Base60.b N p) else 0) +
        (if 2 ≤ Base60.b N p then 0.13074 else 0)) := by
    rw [mass,mul_sum]
    refine sum_le_sum fun p _ => ?_
    by_cases hp : p ∈ A85N01.support N
    · have hb := low hp
      rw [ite_eq_right (not_not.mpr hp),ite_eq_right (by omega : ¬ 2 ≤ Base60.b N p),
        Nat.choose_eq_zero_of_lt (by omega : Base60.b N p < 2)]
      norm_num
    rw [ite_eq_left hp]
    exact discount _
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,nsmul_eq_mul,
    show (single N).filter (fun p => p ∉ A85N01.support N) = single N \ A85N01.support N by ext p; simp] at h
  have hp : 0 ≤ ∑ p ∈ A85N01.positiveRough N, A85N01.coPay N p :=
    sum_nonneg fun _ _ => Article169.A85N01.cp_nn _ _
  unfold spare collisionPay Side75A15.collisions
  linarith only [h,hp,Nat.cast_nonneg (α:=ℝ) (A85N01.late N).card]

theorem mass_le (N : ℕ) : mass N ≤ BQ14.sideTriples N := by
  have hs : (∑ p ∈ single N, ((Base60.b N p).choose 2:ℝ)) ≤ BQ14.sideTriples N := by
    have sub : single N ⊆ V20.survivors N :=
      fun p hp => (mem_inter.mp (mem_filter.mp hp).1).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity)
    exact sum_le_sum fun p hp => by rw [Base60.a,(mem_filter.mp hp).2,Nat.cast_one,one_mul]
  exact hs

theorem exact_moments (hn : threshold ≤ N) :
    A86N18.pool N + 2 * BQ16.diag N 0 + 0.631340723 * (Base60.mixed N + BQ14.correction N) ≤
      J12a.bandCount N 0 + 3 * Base58.triples N +
      1.262681446 * Base60.missed N + 0.298007390 * mass N +
      14 * (H N / 10^150) := by
  have hh := BQ14.corrected hn
  unfold Base60.hitsOne at hh
  rw [show BQ16.diag N 0 = (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) by rfl]
  unfold A86N18.pool tariff mass
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,← mul_sum]
  linarith only [hh,Window59.isolate hn,P13.hpos (above hn)]

theorem discounted_price (hn : threshold ≤ N) (he : Even N) :
    A86N18.pool N - 0.04358 * mass N + refund N ≤ 1.884531870 * H N := by
  have h := exact_moments hn
  rw [BQ16.mixed_eq] at h
  have hp := P13.hpos (above hn)
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  have hf (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ => abs_nonneg _
  have hl (f : ℕ → Prop) [DecidablePred f] : 0 ≤ Article169.R70A16.loss N f :=
    sum_nonneg fun _ _ => ite_nonneg (abs_nonneg _) le_rfl
  unfold refund
  linarith only [mass_le N,h,Article169.Next75A17.base_id N,
    Article169.A79N03.first hn he,hp,A78N17.price00 hn he,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,ht,
    Article169.A79N03.pair_loss N,Article169.A79N03.triple_loss N,
    hf 1,hf 4,hf 16,hf 17,hl (fun k => 8 ≤ k ∧ k ≤ 9),hl (fun k => 4 ≤ k ∧ k ≤ 6),
    A85N04.error_budget hn he,R71A08.base_tight hn he,Article169.A79N03.mixed_upper hn he,
    Article169.Side75A17.side_explicit_local hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem adjusted (hn : threshold ≤ N) (he : Even N) :
    residual N + relief N + 1.39099 * unused N 0.001248 + refund N + balanceLeft N ≤
      1.884746836 * H N + kept N := by
  have h := A86N18.envelope hn he (by norm_num : (0:ℝ) ≤ 0.001248)
  unfold rate base ordinary at h
  unfold balanceLeft
  change roughCost N + edgeCost N + _ + _ + _ + _ ≤ _
  linarith only [h,A86N18.cost_split N,discounted_price hn he,collision N,P13.hpos (above hn),
    A86N18.unused_nn N 0.001248,Nat.cast_nonneg (α:=ℝ) (live N).card]


/-! The rank-free account already returns both pair fees on every
single-anchor row.  Spend only 0.10324 of the returned 0.1559 per pair.
This eliminates the entire side-triple upper bound. -/
open A86N04 (slot multi middle unusedRows)
open R66A13 (both)
open private Article169.B76N16.sides Article169.B76N16.bounds Article169.B76N16.js from B76N16
open private Article169.B81N14.excess_row from B81N14
open private Article169.A86N04.price Article169.A86N04.restrict from A86N04
open private Article169.A81N14.surv from A81N14
local notation "sides" => Article169.B76N16.sides

theorem pair_cash (N : ℕ) : 0.1559 * mass N ≤ A85N11.returned N := by
  have hs : single N ⊆ V20.survivors N \ Unified77.free N := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_filter.mp hp).1).1,fun h => ?_⟩
    exact Nat.zero_ne_one ((mem_filter.mp h).2.symm.trans (mem_filter.mp hp).2)
  unfold mass A85N11.returned
  rw [mul_sum]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => le_max_right _ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun p hp _ => ?_)
  · refine sum_le_sum fun p hp => ?_
    rw [A85N11.paid_pair (mem_sdiff.mp (hs hp)).1]
    exact le_add_of_nonneg_right (by positivity)
  rw [A85N11.paid_pair (mem_sdiff.mp hp).1]
  positivity


open private Article169.A76N16.hit Article169.A76N16.sides Article169.A76N16.d12
  Article169.A76N16.d34 from A76N16
open private Article169.B76N16.d5 from B76N16
open private Article169.Next75A18.limits from Next75A18
open B81N14 (deposit)
open BQ16 (countAt)

def supplement (N p : ℕ) : ℝ := 0.0258 * countAt N p 3 + 0.0569 * countAt N p 4 +
    0.0909 * countAt N p 5

private theorem residue {i r q : ℕ} (hn : threshold ≤ N) (hr : r ∈ start N p)
    (hi : i ∈ Ico 3 6) (hq : q ∈ Article169.A76N16.hit N p i) :
    (if i = 3 then 0.0258 else if i = 4 then 0.0569 else 0.0909) ≤ Panel74.residue N (r,q) := by
  have hv := (BM19.start_size hr).1
  unfold ordinary at hv
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  obtain ⟨hl,hu⟩ := Article169.Next75A18.limits hn (by omega : i < 16) (mem_filter.mp hq).1
  have hd : 0 < 0.178 + V04.size N r := by linarith only [hv]
  have hs : V04.size N q ≤ 0.2945 := by
    interval_cases i <;> norm_num [Range52.edge,Tables.edges,List.getD] at hu <;> linarith
  refine le_trans ?_ (le_max_right _ _)
  unfold R70A01.fee R70A04.price R70A04.share R66A12.high BN11.price Base57.pay Base57.y
  dsimp only
  rw [max_eq_left (sub_nonpos.mpr hs),max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0),
      max_eq_right (sub_nonneg.mpr hs),← sub_div,le_div_iff₀ hd]
  interval_cases i <;> norm_num [Range52.edge,Tables.edges,List.getD] at hl ⊢ <;>
    linarith only [hl,hv]

theorem deposit_floor (hn : threshold ≤ N) (hp : p ∈ single N) :
    supplement N p ≤ deposit N p := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hp).2
  have h (i : ℕ) (hi : i ∈ Ico 3 6) := sum_le_sum (s := Article169.A76N16.hit N p i)
    fun _ hq => residue hn (show r ∈ start N p by simp [hr]) hi hq
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  norm_num [sum_const,nsmul_eq_mul] at h3 h4 h5
  have h0 : 0 ≤ ∑ q ∈ Base60.off N p, Panel74.residue N (r,q) := sum_nonneg fun _ _ => le_max_left _ _
  unfold supplement deposit
  rw [hr,sum_singleton]
  change _ ≤ ∑ q ∈ sides N p, Panel74.residue N (r,q)
  rw [Article169.B76N16.sides,sum_union (Article169.B76N16.d5 N p),
    Article169.A76N16.sides,sum_union (Article169.A76N16.d12 N p),sum_union (Article169.A76N16.d34 N p)]
  simp only [countAt,Article169.A76N16.hit] at h3 h4 h5 ⊢
  linarith only [h0,h3,h4,h5]

def back (N : ℕ) := single N \ both N
def prepay (N : ℕ) := ∑ p ∈ back N, deposit N p
theorem back_sub (N : ℕ) : back N ⊆ V20.survivors N \ both N :=
  fun _ hp => mem_sdiff.mpr ⟨(mem_inter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1,
    (mem_sdiff.mp hp).2⟩

open A86N04 (late lateRow disjoint_charge)
open A81N14 (incidence)
open private Article169.A86N04.one from A86N04
open private Article169.B81N14.row_sub from B81N14

theorem late_bound (hn : threshold ≤ N) :
    residual N + late N + unusedRows N + prepay N ≤ A86N04.mass N + A81N14.returned N + B81N14.free N := by
  have hs : both N ⊆ V20.survivors N := fun _ hp => Article169.A81N14.surv hp
  have ha : A81N14.signed N + (∑ p ∈ both N, lateRow N p) + (∑ p ∈ both N, middle N p) ≤
      ∑ p ∈ both N, slot (Base60.a N p) (Base60.b N p) := by
    rw [A81N14.signed,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have h := disjoint_charge hn (hs hp)
    refine le_trans (by linarith only [h] :
      A81N14.row N p + lateRow N p + middle N p ≤
        A81N14.row N p + incidence N p - deposit N p + middle N p) ?_
    exact (mem_union.mp hp).elim (Article169.A86N04.one hn) (Article169.A86N04.one hn)
  have hb := sum_le_sum (s := V20.survivors N \ both N)
    fun _ hp => disjoint_charge hn (mem_sdiff.mp hp).1
  rw [sum_add_distrib] at hb
  have hd : (∑ p ∈ B81N14.rows N, deposit N p) + prepay N ≤
      ∑ p ∈ V20.survivors N \ both N, deposit N p := by
    have hh : Disjoint (B81N14.rows N) (back N) :=
      disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
    rw [prepay,← sum_union hh]
    exact sum_le_sum_of_subset_of_nonneg
      (union_subset (fun _ hp => Article169.B81N14.row_sub hp) (back_sub N))
      (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_left _ _)
  rw [← A81N14.signed_eq,late,← sum_sdiff hs,B81N14.free,A81N14.unused,unusedRows,A86N04.mass,← sum_sdiff hs (f := fun p => slot (Base60.a N p) (Base60.b N p))]
  linarith only [ha,hb,hd]

def bill (k b j : ℕ) : ℝ :=
  slot k b + 2*(k.choose 2:ℝ) + 0.629604757*((k:ℝ)*b) +
    0.05291*((k:ℝ)*((j:ℝ)-b)) - k - 3*(k.choose 3:ℝ) - 0.3948*((k.choose 2:ℝ)*b)

private theorem many {k b j : ℕ} (hk : 2 ≤ k) (hb : b ≤ j) (hu : 100*k+120*j ≤ 1148) :
    bill k b j + 0.1 * k * ((j:ℝ)-b) ≤ (k:ℝ)*(k-2:ℝ) + 0.629604757*k*j +
      (((k-1).choose 3):ℝ) - B81N14.demand true k j := by
  have hl : k ≤ 11 := by omega
  have h0 := Nat.cast_nonneg (α := ℝ) b
  have h1 : (b:ℝ) ≤ j := Nat.cast_le.mpr hb
  have h3 : 100*(k:ℝ) + 120*j ≤ 1148 := by exact_mod_cast hu
  unfold bill
  interval_cases k <;>
    norm_num [slot,B81N14.demand,B81N14.third,B81N14.side,B81N14.fourth,
      Nat.choose_zero_right] at h3 ⊢ <;>
    norm_num [Nat.choose] <;> linarith only [h0,h1,h3]

private theorem single_bill {b j : ℕ} (hb : b ≤ j) (hj : j ≤ 8) :
    bill 1 b j ≤ min (slot 1 b) (0.529604757*((j:ℝ)-b)) + 0.58*(b.choose 2:ℝ) := by
  have h0 : (b:ℝ) ≤ j := Nat.cast_le.mpr hb
  have h1 : (j:ℝ) ≤ 8 := by exact_mod_cast hj
  have h2 := hb.trans hj
  rw [← min_add_add_right]; apply le_min <;>
    interval_cases b <;> norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h0 <;> norm_num [bill,slot,Nat.choose] <;> linarith only [h0,h1]

def released (N p : ℕ) :=
  if p ∈ both N then middle N p else slot (Base60.a N p) (Base60.b N p)

private theorem released_nn (hp : p ∈ V20.survivors N) : 0 ≤ released N p := by
  unfold released
  split
  · unfold middle
    refine mul_nonneg (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr ?_))
    rw [Article169.B76N16.js hp]
    omega
  unfold slot
  split_ifs <;> norm_num

theorem released_sum (N : ℕ) :
    ∑ p ∈ V20.survivors N, released N p = unusedRows N := by
  have hs : both N ⊆ V20.survivors N := fun _ hp => Article169.A81N14.surv hp
  rw [← sum_sdiff hs,A86N04.unusedRows]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun p hp => ite_eq_right (mem_sdiff.mp hp).2)
    (sum_congr rfl fun p hp => ite_eq_left hp)

theorem row_bill (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    bill (Base60.a N p) (Base60.b N p) (sides N p).card + (Base60.a N p:ℝ) * supplement N p ≤
      (if p ∈ B81N14.rows N then multi N p else 0) +
      (if p ∈ single N then 0.58 * ((Base60.b N p).choose 2:ℝ) else 0) +
      released N p + (if p ∈ back N then deposit N p else 0) + (if p ∉ Base57.clean N then 2000 else 0) := by
  have hj : Base60.b N p ≤ (sides N p).card := by
    rw [Article169.B76N16.js hp]
    omega
  have h := (Article169.B76N16.bounds hn hp).1
  have hr := released_nn hp
  have hupp : supplement N p ≤ 0.1 * (((sides N p).card:ℝ)-Base60.b N p) := by
    rw [Article169.B76N16.js hp]
    unfold supplement
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) (countAt N p 3),Nat.cast_nonneg (α:=ℝ) (countAt N p 4),
      Nat.cast_nonneg (α:=ℝ) (countAt N p 5)]
  have hsupp := mul_le_mul_of_nonneg_left hupp (Nat.cast_nonneg (α:=ℝ) (start N p).card)
  have hback : 0 ≤ (if p ∈ back N then deposit N p else 0) := by
    split
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_left _ _
    exact le_rfl
  unfold Base60.a
  by_cases hc : p ∈ Base57.clean N
  · rw [ite_eq_right (not_not.mpr hc),add_zero]
    by_cases ha : (start N p).card = 1
    · have hs : p ∈ single N := mem_filter.mpr ⟨hc,ha⟩
      have hm : p ∉ B81N14.rows N := fun hm => (mem_sdiff.mp hm).2 hs
      rw [ite_eq_right hm,zero_add,ite_eq_left hs,ha,Nat.cast_one,one_mul]
      have ht := single_bill hj (by omega)
      unfold released middle Base60.a
      rw [ha]
      by_cases ht' : p ∈ both N
      · rw [ite_eq_left ht']
        linarith only [hupp,hback,ht.trans (add_le_add_left (min_le_right _ _) _)]
      rw [ite_eq_right ht', ite_eq_left (show p ∈ back N from mem_sdiff.mpr ⟨hs,ht'⟩)]
      linarith only [deposit_floor hn hs,ht.trans (add_le_add_left (min_le_left _ _) _)]
    have hs : p ∉ single N := fun hs => ha (mem_filter.mp hs).2
    have hm : p ∈ B81N14.rows N := mem_sdiff.mpr ⟨hc,hs⟩
    rw [ite_eq_left hm,ite_eq_right hs,add_zero]
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ hr) hback
    by_cases hz : (start N p).card = 0
    · rw [hz,Nat.cast_zero,zero_mul,add_zero]
      rw [show bill 0 (Base60.b N p) (sides N p).card = 0 by simp [bill,slot,Nat.choose]]
      exact (show 0 ≤ multi N p from Article169.B81N14.excess_row true hn hm)
    refine le_trans ?_ ((many (by omega : 2 ≤ (start N p).card) hj h).trans
      (sub_le_sub (add_le_add (B81N14.revenue hm) le_rfl) le_rfl))
    linarith only [hsupp]
  rw [ite_eq_left hc,ite_eq_right (show p ∉ B81N14.rows N from fun hm => hc (mem_sdiff.mp hm).1),
    ite_eq_right (show p ∉ single N from fun hs => hc (mem_filter.mp hs).1),zero_add,zero_add]
  refine le_add_of_nonneg_of_le (add_nonneg hr hback) ?_
  have hk : (start N p).card ≤ 11 := by omega
  have hb : (Base60.b N p:ℝ) ≤ 9 := by exact_mod_cast (show Base60.b N p ≤ 9 by omega)
  have hu : ((sides N p).card:ℝ) ≤ 9 := by exact_mod_cast (show (sides N p).card ≤ 9 by omega)
  have hs : slot (start N p).card (Base60.b N p) ≤ 1 := by unfold slot; split_ifs <;> norm_num
  have h0 := Nat.cast_nonneg (α:=ℝ) (Base60.b N p)
  unfold bill
  interval_cases (start N p).card <;> norm_num [Nat.choose] at hs hsupp ⊢ <;>
    linarith only [hs,h0,hb,hu,hsupp]

def bandCash (N : ℕ) := 0.07871 * BQ16.cross N 0 3 + 0.10981 * BQ16.cross N 0 4 + 0.14381 * BQ16.cross N 0 5

theorem grouped (hn : threshold ≤ N) :
    A86N04.mass N + bandCash N + 2 * BQ16.diag N 0 + 0.629604757 * Base60.mixed N ≤
      J12a.bandCount N 0 + 3 * Base58.triples N + 0.3948 * Base60.missed N +
        excess true N + 0.58 * mass N + unusedRows N + prepay N + 4000 * (H N / 10^150) := by
  have hs : B81N14.rows N ⊆ V20.survivors N := sdiff_subset.trans inter_subset_left
  have hc : single N ⊆ V20.survivors N := (filter_subset _ _).trans inter_subset_left
  have h := sum_le_sum (s := V20.survivors N) fun _ hp => row_bill hn hp
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,Article169.A86N04.restrict _ hs (multi N),
    Article169.A86N04.restrict _ hc (fun p => 0.58 * ((Base60.b N p).choose 2:ℝ)),
    released_sum,Article169.A86N04.restrict _ ((back_sub N).trans sdiff_subset) (deposit N),← sum_filter,filter_notMem_eq_sdiff,sum_const,nsmul_eq_mul,← mul_sum] at h
  have hm : (∑ p ∈ V20.survivors N, (Base60.a N p:ℝ) *
      (((sides N p).card:ℝ) - Base60.b N p)) =
      BQ16.cross N 0 3 + BQ16.cross N 0 4 + BQ16.cross N 0 5 := by
    rw [BQ16.cross,BQ16.cross,BQ16.cross,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [Article169.B76N16.js hp]
    change ((Base60.a N p):ℝ) * _ = (Base60.a N p:ℝ) * _ + (Base60.a N p:ℝ) * _ +
      (Base60.a N p:ℝ) * _
    push_cast
    ring
  have hbon : (∑ p ∈ V20.survivors N, (Base60.a N p:ℝ)*supplement N p) =
      0.0258 * BQ16.cross N 0 3 + 0.0569 * BQ16.cross N 0 4 + 0.0909 * BQ16.cross N 0 5 := by
    simp only [BQ16.cross,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    change (Base60.a N p:ℝ) * _ = 0.0258 * ((Base60.a N p:ℝ) * _) + 0.0569 * ((Base60.a N p:ℝ) * _) + 0.0909 * ((Base60.a N p:ℝ) * _)
    unfold supplement
    ring
  simp only [bill,sum_sub_distrib,sum_add_distrib,← mul_sum] at h
  rw [hm,hbon] at h
  unfold prepay
  rw [← BM13.count,show BQ16.diag N 0 =
    (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) by rfl]
  change _ ≤ _ + _ + _ + (∑ p ∈ B81N14.rows N, multi N p) + _ + _ + _ + _
  unfold A86N04.mass bandCash Base60.mixed Base58.triples Base60.missed mass
  unfold Base60.a at h ⊢
  linarith only [h,BN09.exceptional_card hn]

theorem price (hn : threshold ≤ N) (he : Even N) :
    A86N04.mass N + bandCash N + A86N04.kept N + 0.664004020292 * (H N / log N) ≤
      1.769627711387 * H N + excess true N + 0.58 * mass N + unusedRows N + prepay N := by
  have hp := P13.hpos (above hn)
  have h := Article169.A86N04.price hn he
    (x := A86N04.mass N + bandCash N - excess true N - 0.58 * mass N - unusedRows N - prepay N -
      4000 * (H N / 10^150)) (c := 0.3948) (d := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [grouped hn])
  linarith only [h,hp,R71A08.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]

open private Article169.A77N17.new04 Article169.A77N17.new05 from A77N17
open private Article169.A78N06.block_cross from A78N06

def bandFee (N : ℕ) := 0.10981 * Article169.Next75A17.fee N 14 + 0.14381 * Article169.Next75A17.fee N 15

theorem window (hn : threshold ≤ N) (he : Even N) :
    0.0378015804651 * H N + 0.0378015804650 * (H N / log N) + 0.07871 * BQ16.cross N 0 3 ≤
      bandCash N + bandFee N := by
  have ha := Article169.A77N17.new04 hn he
  have hb := Article169.A77N17.new05 hn he
  rw [Article169.A78N06.block_cross (by decide : 4 ∈ Ico 3 12)] at ha
  rw [Article169.A78N06.block_cross (by decide : 5 ∈ Ico 3 12)] at hb
  have hp := P13.hpos (above hn)
  unfold bandCash bandFee
  linarith only [ha,hb,hp,Article169.Next75A17.base_id N,R71A08.base_tight hn he,
    div_nonneg hp.le (log_natCast_nonneg N)]

open private Article169.A81N17.off Article169.A81N17.rate from A81N17
open private Article169.A80N17.cellErr Article169.A80N17.expanded from A80N17
open private Article169.A77N06.grid Article169.A77N06.fibers Article169.A77N06.blocks from A77N06
open private Article169.Next75A17.base from Next75A17

private theorem num03 : 0.11 ≤ Article169.A81N17.rate 0 3 := by decide +kernel

theorem mix03 (hn : threshold ≤ N) (he : Even N) :
    0.11 * Article169.Next75A17.base N - Article169.A80N17.cellErr N 0 3 ≤ BQ16.cross N 0 3 := by
  rw [show (0.11:ℝ) = ((0.11:ℚ):ℝ) by norm_num]
  exact Article169.A81N17.off (i := 0) (j := 3) hn he
    (by decide) (by decide) (by decide +kernel) (by decide) num03

theorem fees (N : ℕ) : A86N04.stripFee N + bandFee N +
    0.07871 * Article169.A80N17.cellErr N 0 3 ≤ A86N04.kept N := by
  have hh : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hf (i : ℕ) : Article169.Next75A17.fee N i ≤ Next75A17.pairErr N :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  have hw : Article169.A80N17.cellErr N 0 3 ≤ A80N17.wideErr N := by
    unfold Article169.A80N17.cellErr A80N17.wideErr Article169.A80N17.expanded
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
    intro t ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨(0,3),by decide,ht⟩)
  unfold bandFee
  linarith only [A86N04.fee_le N,hh,hp,hf 14,hf 15,hw,Article169.A85N04.widened N,
    A78N17.plus_nonneg N]

/-- The part of the retained rank credit not used in the joint estimate. -/
def rest (N : ℕ) := kept N - (excess true N + A81N14.returned N + free N)

theorem rest_ge (hn : threshold ≤ N) :
    singles N + shortfall N + A79N08.choice N + A78N03.credit N 0.222 +
      A80N13.uplift N + 2 * A81N18.Reserve.third N ≤ rest N := by
  have h := unspent hn
  unfold rest B81N14.singles
  unfold balanceLeft collisionPay at h
  linarith only [h]

theorem rest_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ rest N := by
  have hs : 0 ≤ shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hj : 0 ≤ Next75A15.singlePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h1 : 0 ≤ singles N := by unfold B81N14.singles; positivity
  linarith only [rest_ge hn,h1,hs,A79N08.choice_nonneg N,A78N03.credit_nonneg N 0.222,
    A80N13.uplift_nonneg hn he,A81N18.Reserve.third_nn N]

theorem net (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N + rest N + 0.815956193664 * (H N / log N) ≤
      1.617675538014 * H N + kept N + 0.58 * mass N := by
  have hp := P13.hpos (above hn)
  unfold rest
  linarith only [hp,price hn he,window hn he,mix03 hn he,fees N,
    late_bound hn,A86N04.late_lower hn he,Article169.Next75A17.base_id N,
    R71A08.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]

def remainder (N : ℕ) := B86N11.refund N - 0.10324 * mass N

theorem remainder_ge (N : ℕ) :
    0.05266 * mass N + 0.356 * A78N17.plus00 N + B86N11.spare N +
      A86N11.unused N 0.0221 ≤ remainder N := by
  unfold remainder B86N11.refund
  linarith only [pair_cash N]

theorem remainder_nn (hn : threshold ≤ N) : 0 ≤ remainder N := by
  have hm : 0 ≤ mass N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [remainder_ge N,hm,A78N17.plus_nonneg N,B86N11.spare_nn hn,
    A86N11.unused_nn hn (by norm_num : (0:ℝ) ≤ 0.0221)]

theorem thin (hn : threshold ≤ N) (he : Even N) :
    0.06129593255556 * H N + 1.24688479472 * (H N / log N) + 0.178 * rest N + remainder N <
      B86N11.due N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := B86N11.paid hn he
  change Rank86.openCost N + _ ≤ _ at h
  unfold remainder
  linarith only [net hn he,Rank86.joint hn he,h,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hc : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.06129593255556 * H N < B86N11.due N := by
  linarith only [hc,thin hn he,rest_nn hn he,remainder_nn hn,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- Alternatively pay the quadratic term by the upper sieve.  This
preserves the complete returned fee in B86N11, including the pair part. -/
theorem absolute (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N + rest N + 0.734979101061 * (H N / log N) ≤
      1.698652630617 * H N + kept N := by
  have hp := P13.hpos (above hn)
  have h := Article169.A86N04.price hn he
    (x := A86N04.mass N + bandCash N - excess true N - unusedRows N - prepay N -
      4000 * (H N / 10^150)) (c := 0.3948) (d := 0.58)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [grouped hn,mass_le N])
  unfold rest
  linarith only [hp,h,window hn he,mix03 hn he,fees N,
    late_bound hn,A86N04.late_lower hn he,Article169.Next75A17.base_id N,
    R71A08.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]

theorem full_refund (hn : threshold ≤ N) (he : Even N) :
    0.0468820100722 * H N + 1.23247 * (H N / log N) + 0.178 * rest N <
      B86N11.due N - B86N11.refund N +
        0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := B86N11.paid hn he
  change Rank86.openCost N + _ ≤ _ at h
  linarith only [absolute hn he,Rank86.joint hn he,h,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms adjusted
#print axioms price
#print axioms net
#print axioms thin
#print axioms obstruction
#print axioms absolute
#print axioms full_refund
end Article169.C86N06
