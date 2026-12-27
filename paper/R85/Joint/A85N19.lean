import Close84
import B81N06
import Merge83

/-! Charge only rows without a main divisor.  The two methods below are
alternatives: one keeps the ninth-band rebate, the other reprices the
unswitched rows directly using the size of the largest prime. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000
open scoped Classical
namespace Article169.A85N19

open Finset Real Sift Angle Pricing Tables Charge55 GoldbachBelowTwo.Sieve
open A80N10 (pending deficit expense toll reimburse)
open A81N10 (openRows allowance excess)
open B76N10 (debit wt window)
open B76N17 (singleErr)
open Next75A17 (pairErr tripleErr)
open A79N10 (shortCount)
open B81N06 (extra extra_nonneg strip_price errorReturn overlap back)
open A81N06.Split (outside boost)
open B81N19 (remain)
open A81N19 (survivors)
open private Article169.A80N10.singleton Article169.A80N10.balance_raw from A80N10
open private Article169.A81N10.settle9 Article169.A81N10.double_cap from A81N10
open private Article169.A79N10.surv Article169.A79N10.ticket Article169.A79N10.scale from A79N10
open private Article169.A78N10.hit from A78N10
open private Article169.B76N10.facts from B76N10
open private Article169.B81N06.geometry Article169.B81N06.floor_strip
  Article169.B81N06.map_sum Article169.B81N06.price_upper Article169.B81N06.shared
  Article169.B81N06.pooled from B81N06
open private Article169.B81N19.prices Article169.B81N19.tariff_total from B81N19
open private Article169.B81N10.early from B81N10
attribute [local irreducible] Mertens52.eps
variable {N p q u v r i : ℕ}

def book (N : ℕ) := min (B81N10.cost N) (B81N19.book N)

theorem pay (hn : threshold ≤ N) (he : Even N) :
    expense N + 18 * ((OffDiagonal.count N:ℝ) + survivors N) + A81N10.excess N ≤
      book N + remain N := by
  unfold book
  rw [← min_add_add_right]
  exact le_min (by linarith only [B81N10.joint hn he,B81N19.settlement hn he])
    (B81N19.expense_paid hn he)

theorem ninth (hn : threshold ≤ N) (he : Even N) :
    remain N + A81N10.other9 N + B81N10.ninthSave N =
    A81N10.reduced N + 8.7169811 * J12a.bandCount N 9 ∧ 0 ≤ B81N10.ninthSave N := by
  unfold B81N10.ninthSave
  rw [← B81N19.residual_eq hn he]
  constructor
  · ring
  · linarith only [Article169.A81N10.settle9 hn]

/-- All the prices for pending rows not present in the open-row sum. -/
def idle (N : ℕ) : ℝ :=
  ∑ p ∈ pending N \ openRows N, (B81N06.lowPay N p + extra N p)

theorem idle_nonneg (N : ℕ) : 0 ≤ idle N :=
  sum_nonneg fun p _ ↦ add_nonneg (by unfold B81N06.lowPay; positivity) (extra_nonneg _ _)

private theorem open_price (hn : threshold ≤ N) (he : Even N) :
    A81N10.reduced N + B81N06.untouched N + idle N ≤
    (∑ p ∈ V20.survivors N, B81N06.lowPay N p) +
      (∑ p ∈ V20.survivors N, extra N p) := by
  have hs : pending N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.A79N10.surv hn)
  have ho : openRows N ⊆ pending N := filter_subset _ _
  have ht := sum_le_sum (s:=openRows N) fun p hp ↦ B81N06.row hn he hp
  rw [B81N06.untouched,idle,sum_sdiff_eq_sub hs,sum_sdiff_eq_sub ho,← sum_add_distrib]
  unfold A81N10.reduced
  linarith only [ht]

/-- The direct tariff table has no separate band-nine charge. -/
def fee (i : ℕ) : ℕ :=
  [0,0,0,133018870,172641510,251886790,179743824,0,0,0,0,0,0,0,0,583018870].getD i 0

def lowPay (N p : ℕ) := (((V20.low N (N-p)).map fee).sum : ℝ) / 10^8

def price (i : ℕ) := 10 * Article169.B81N19.prices i + fee i


/- The double-row estimate only charges label 15. -/
private theorem double (hn : threshold ≤ N) (hh : p ∈ pending N)
    (ht : 15 ∈ V20.low N (N-p)) (h2 : (V20.low N (N-p)).length = 2) :
    deficit N p ≤ lowPay N p := by
  have h := (A80N10.shape hn hh).2.2
  have hb : A80N10.net N p - A80N10.toll N p ≤ 11.6603774 := by
    rcases h with ⟨_,⟨h,_⟩|⟨_,h⟩⟩|⟨_,_,_,h,_⟩
    · simp [h] at h2
    · exact h
    · simp [h] at h2
  by_cases hd : V20.low N (N-p) = [15,15]
  · norm_num [lowPay,hd,fee,List.getD]
    unfold deficit
    linarith only [hb,A78N10.debit_nonneg N p]
  have hm := Article169.A81N10.double_cap hh h2 ht hd
  have hle : fee 15 ≤ ((V20.low N (N-p)).map fee).sum :=
    List.single_le_sum (fun _ _ ↦ Nat.zero_le _) (fee 15) (List.mem_map_of_mem ht)
  rw [show fee 15 = 583018870 by decide] at hle
  have hz := (Nat.cast_le (α:=ℝ)).mpr hle
  norm_num only [Nat.cast_ofNat] at hz
  unfold lowPay
  linarith only [hm,hz]


/- The unswitched singleton has two alternatives.  Below the switching
sector, both upper factors pay the strip floor.  Above it, the middle
factor pays at least the larger of the floor and its linear debit. -/
private theorem single (hn : threshold ≤ N) (hp : p ∈ B81N19.untouched N)
    (hi : V20.low N (N-p) = [i]) (hil : 3 ≤ i) (hiu : i ≤ 15) :
    deficit N p ≤ lowPay N p + extra N p := by
  unfold deficit
  have hh := (mem_filter.mp hp).1
  have hs := Article169.A79N10.surv hn (mem_filter.mp hh).1
  obtain ⟨u,v,r,hu,hu',hv,hr,hvr,hl,hle,_,huv⟩ := Article169.B81N06.geometry hn hh hi
  have hu3 : 0.1345 ≤ V04.size N u := by
    have h := Top.edge_le (by decide : 2 < 24) (show 2 < level N u by omega)
    norm_num [edges,List.getD] at h
    unfold V04.size
    linarith only [h]
  have hd := Article169.A80N10.singleton (mem_filter.mp hh).1 hi
  have hb : A80N10.net N p - A80N10.toll N p ≤ lowPay N p + 9 := by
    interval_cases i <;> norm_num [lowPay,hi,fee,List.getD,
      Article169.A79N10.ticket,A80N10.tariff,V20.debits] at hd ⊢ <;> linarith only [hd]
  by_cases hsec : V04.size N r < 0.411765
  · have ht := Article169.B81N06.floor_strip hs (s := {v,r}) (fun q hq ↦ by
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨hv,hl,hle.trans_lt hsec⟩
      · rw [mem_singleton.mp hq]
        exact ⟨hr,hl.trans hle,hsec⟩)
    simp only [card_insert_of_notMem (by simp [hvr] : v ∉ ({r} : Finset ℕ)),
      card_singleton,Nat.cast_add,Nat.cast_one] at ht
    linarith only [ht,hb]
  have hrlo := le_of_not_gt hsec
  by_cases hhalf : V04.size N r < 0.5
  · exact False.elim ((mem_filter.mp hp).2 r
      (A81N10.sector hn (Nat.prime_of_mem_primeFactors hr) hrlo hhalf)
      (Nat.dvd_of_mem_primeFactors hr))
  have hvlt : V04.size N v < 0.3655 := by linarith only [hu3,huv,le_of_not_gt hhalf]
  have hw := Article169.A78N10.hit hs hv hl (by linarith only [hvlt])
  have hvb := single_le_sum (f:=wt N)
    (fun _ h ↦ sub_nonneg.mpr (Article169.B76N10.facts (mem_filter.mp h).1).2.2.2.le) hw
  have hgt : V04.size N v - 0.36935 + (0.10805/18) * debit N p ≥ 0 := by
    unfold debit wt
    unfold wt at hvb
    linarith only [hvb]

  have hbnd : 18 * (V04.size N u - 0.13065) ≤ 0.10805 * debit N p := by
    linarith only [hgt,huv,le_of_not_gt hhalf]
  by_cases h5 : i ≤ 5
  · have ht := Article169.B81N06.floor_strip hs (s := {v}) (fun q hq ↦ by
      rw [mem_singleton.mp hq]
      exact ⟨hv,hl,by linarith only [hvlt]⟩)
    rw [card_singleton,Nat.cast_one] at ht
    interval_cases i <;>
      norm_num [lowPay,hi,fee,List.getD,Article169.A79N10.ticket,A80N10.tariff,V20.debits] at hd ⊢ <;>
      linarith only [hd,ht]
  unfold V04.size at hbnd
  by_cases h6 : i = 6
  · subst h6
    have hx := Top.edge_le (by decide : 5 < 24) (show 5 < level N u by omega)
    norm_num [edges,List.getD] at hx
    norm_num [lowPay,hi,fee,List.getD,Article169.A79N10.ticket,A80N10.tariff,V20.debits] at hd ⊢
    linarith only [hd,hx,hbnd,extra_nonneg N p]
  by_cases h7 : i = 7
  · subst h7
    have hx := Top.edge_le (by decide : 6 < 24) (show 6 < level N u by omega)
    norm_num [edges,List.getD] at hx
    norm_num [lowPay,hi,fee,List.getD,Article169.A79N10.ticket,A80N10.tariff,V20.debits] at hd ⊢
    linarith only [hd,hx,hbnd,extra_nonneg N p]

  have hx := Top.edge_le (by decide : 7 < 24) (show 7 < level N u by omega)
  norm_num [edges,List.getD] at hx
  linarith only [hb,hx,hbnd,extra_nonneg N p]

theorem row (hn : threshold ≤ N) (hp : p ∈ B81N19.untouched N) :
    deficit N p ≤ lowPay N p + extra N p := by
  have hh := (mem_filter.mp hp).1
  rcases (A80N10.shape hn hh).2.2 with ⟨ht,⟨hi,_⟩|⟨h2,_⟩⟩|⟨i,hl,hu,hi,_⟩
  · exact single hn hp hi (by decide) le_rfl
  · exact (double hn hh ht h2).trans (le_add_of_nonneg_right (extra_nonneg _ _))
  · exact single hn hp hi hl hu.le

/-- The credit is taken on the entire complement, including switched
pending rows. No price for a switched row is used in the residual. -/
def unspent (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N \ B81N19.untouched N, (lowPay N p + extra N p)

theorem unspent_nonneg (N : ℕ) : 0 ≤ unspent N :=
  sum_nonneg fun p _ ↦ add_nonneg (by unfold lowPay; positivity) (extra_nonneg _ _)

theorem aggregate (hn : threshold ≤ N) :
    remain N + unspent N ≤
      (∑ p ∈ V20.survivors N, lowPay N p) + (∑ p ∈ V20.survivors N, extra N p) := by
  have hs : B81N19.untouched N ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans (Article169.A79N10.surv hn))
  rw [← sum_add_distrib,← sum_sdiff hs,add_comm]
  exact add_le_add le_rfl (sum_le_sum fun p hp ↦ row hn hp)

theorem pooled (hn : threshold ≤ N) (he : Even N) :
    A79N10.singles N + (∑ p ∈ V20.survivors N, toll N p) +
      (∑ p ∈ V20.survivors N, lowPay N p) ≤
    3.679281081168971 * (T09.X N * Q11.density (small N ordinary)) + 8.7169811 * singleErr N := by
  unfold lowPay
  rw [Article169.B81N19.tariff_total hn,Article169.B81N06.map_sum fee hn,← sum_add_distrib]
  have h := Article169.B81N06.price_upper hn he price 3.679281081168971 871698110 8.7169811
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  unfold Article169.A79N10.scale at h
  push_cast at h
  refine le_trans ?_ h
  refine sum_le_sum fun i _ ↦ le_of_eq ?_
  unfold price
  push_cast
  ring

/-- The non-main residual has a separate unconditional upper bound. -/
theorem residual_budget (hn : threshold ≤ N) (he : Even N) :
    remain N + unspent N + 5.8301887 * (pairErr N + tripleErr N) +
      1.330188700000013301887 * B81N06.Extended.windowErr N ≤
    43.029026978806 * H N + 5.830188700000058301887 * totalErr N := by
  have hl : (∑ p ∈ V20.survivors N, lowPay N p) ≤
      1.548868475917928 * (T09.X N * Q11.density (small N ordinary)) +
      5.8301887 * singleErr N := by
    unfold lowPay
    rw [Article169.B81N06.map_sum fee hn]
    have h := Article169.B81N06.price_upper hn he fee 1.548868475917928 583018870 5.8301887
      (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    unfold Article169.A79N10.scale at h
    push_cast at h
    exact h
  linarith only [aggregate hn,hl,strip_price hn he,B81N06.Extended.joint_error hn he,
    B81N06.Extended.partition N,R70A12.marked_le N,R66A10.scale hn he,P13.hpos (above hn)]

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    -(40.730562567621 * H N) - 55.065440500000730654405 * totalErr N -
      book N + A81N10.excess N + 18 * survivors N +
      18 * shortCount N + A80N06.Early.gain N + 12.679245 * singleErr N +
      9.5094336 * pairErr N + reimburse N + unspent N + errorReturn N +
      (B81N10.premium N + B81N10.spare N - B81N10.outside N) <
      18 * (Article169.D b170 N:ℝ) := by
  have ht := Article169.B81N10.early hn he
  unfold A80N06.Early.bandSlack at ht
  unfold reimburse
  linarith only [ht,pooled hn he,aggregate hn,strip_price hn he,
    Article169.A80N10.balance_raw hn,pay hn he,R66A10.scale hn he,
    P13.hpos (above hn),Article169.B81N06.shared hn he]

/-- Alternative settlement retaining the ninth-band credit. -/
theorem all_levels (hn : threshold ≤ N) (he : Even N) :
    A79N10.bill N + outside N + reimburse N + A81N10.excess N + A81N10.other9 N +
      18 * survivors N + back N + 3.1698114 * singleErr N + idle N + B81N10.ninthSave N ≤
    72.223080543 * H N + book N + A80N06.Early.bandSlack N + boost N +
      4.500000000000045 * B81N06.Extended.windowErr N + 1.9433962 * pairErr N := by
  have h := Article169.B81N06.pooled hn he
  unfold Article169.A79N10.scale at h
  unfold A80N06.Early.bandSlack reimburse
  linarith only [h,open_price hn he,strip_price hn he,overlap hn he,Article169.A80N10.balance_raw hn,
    (ninth hn he).1,pay hn he,R66A10.scale hn he,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) :
    -(63.530401817737766621363 * H N) - 55.065440500000730654405 * totalErr N -
      book N + A81N10.excess N + A81N10.other9 N + 18 * survivors N +
      18 * shortCount N + A80N06.Early.gain N + 12.679245 * singleErr N +
      7.5660374 * pairErr N + reimburse N + A81N06.saved N + back N + errorReturn N +
      idle N + B81N10.ninthSave N <
      18 * (Article169.D b170 N:ℝ) := by
  linarith only [all_levels hn he,A81N06.settled hn he,Article169.B81N06.shared hn he]


/- Spend 22.815% of the early reserve, retaining the complementary share of
the switched estimate.  For each mixed pair only the excess over the
allocated rate uses the multiplicity bound. -/
open BQ16 (countAt)
open A79N10 (rest)
open private Article169.B81N10.mass from B81N10
open private Article169.B81N06.reserve from B81N06
open private Article169.A78N06.block_cross Article169.A78N06.fee_nonneg from A78N06
open private Article169.A77N17.new04 Article169.A77N17.new05
  Article169.A77N17.new06 Article169.A77N17.new07 from A77N17
open private Article169.Next75A17.fee Article169.Next75A17.tag
  Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17

private def middle (N p : ℕ) : ℝ :=
  (countAt N p 4:ℝ) + countAt N p 5 + countAt N p 6

private def weighted (N p : ℕ) : ℝ :=
  0.479 * countAt N p 4 + 0.551 * countAt N p 5 + 0.485 * countAt N p 6

private def more (N p : ℕ) : ℝ :=
  0.22815 * (1.2955974 * (countAt N p 1:ℝ) + 1.0796645 * countAt N p 2) * middle N p +
    5.8301887 * countAt N p 15

private theorem list_floor (s : List ℕ) :
    133018870*s.count 3 + 172641510*s.count 4 + 251886790*s.count 5 +
      179743824*s.count 6 + 583018870*s.count 15 ≤ (s.map fee).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.count_cons,beq_iff_eq,List.map_cons,List.sum_cons]
    by_cases h : i = 3
    · subst i; norm_num [show fee 3 = 133018870 by decide]; omega
    by_cases h' : i = 4
    · subst i; norm_num [show fee 4 = 172641510 by decide]; omega
    by_cases h'' : i = 5
    · subst i; norm_num [show fee 5 = 251886790 by decide]; omega
    by_cases h6 : i = 6
    · subst i; norm_num [show fee 6 = 179743824 by decide]; omega
    by_cases h7 : i = 15
    · subst i; norm_num [show fee 15 = 583018870 by decide]; omega
    simp [h,h',h'',h6,h7]
    omega


private theorem reclaim (hp : p ∈ V20.survivors N) :
    0.22815 * (5.8301887 * (countAt N p 3:ℝ)) + (countAt N p 0:ℝ) * weighted N p +
      more N p ≤ lowPay N p + 0.22815 * Article169.B81N06.reserve N p := by
  have hl := (Nat.cast_le (α:=ℝ)).mpr (list_floor (V20.low N (N-p)))
  have hz (i : ℕ) (hi : i < 16) : countAt N p i = (V20.low N (N-p)).count i :=
    BN01.band_card hp hi
  rw [← hz 3 (by decide),← hz 4 (by decide),← hz 5 (by decide),← hz 6 (by decide),
      ← hz 15 (by decide)] at hl
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hl

  have hc : (countAt N p 0:ℝ) ≤ 11 := by
    rw [hz 0 (by decide)]
    obtain ⟨hu,hr⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
    have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
    have h := (Article169.B81N10.mass (V20.low N (N-p))).trans
      (Nat.le_of_lt_succ (BD16.low_cost hm hr))
    exact_mod_cast (show (V20.low N (N-p)).count 0 ≤ 11 by omega)
  let x : ℝ := 1.9433962 * countAt N p 0 + 1.2955974 * countAt N p 1 +
      1.0796645 * countAt N p 2 - 5.8301887
  have hx : x * middle N p ≤ Article169.B81N06.reserve N p := by
    rcases le_total x 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (by unfold middle; positivity)).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    apply mul_le_mul_of_nonneg_left _ h
    unfold middle
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) (countAt N p 7)]
  unfold x middle at hx

  have hc' (j : ℕ) := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (countAt N p j))
  unfold more middle weighted lowPay
  linarith only [hl,hx,hc' 4,hc' 5,hc' 6,Nat.cast_nonneg (α:=ℝ) (countAt N p 3),
    Nat.cast_nonneg (α:=ℝ) (countAt N p 4),Nat.cast_nonneg (α:=ℝ) (countAt N p 5),
    Nat.cast_nonneg (α:=ℝ) (countAt N p 6)]

def unused (N : ℕ) : ℝ :=
  (∑ p ∈ V20.survivors N \ B81N19.untouched N, extra N p) +
  (∑ p ∈ rest N \ B81N19.untouched N, lowPay N p) +
  ∑ p ∈ V20.survivors N \ rest N, more N p

theorem unused_nonneg (N : ℕ) : 0 ≤ unused N := by
  refine add_nonneg (add_nonneg (sum_nonneg fun _ _ ↦ extra_nonneg _ _)
    (sum_nonneg fun _ _ ↦ by unfold lowPay; positivity)) (sum_nonneg fun _ _ ↦ ?_)
  unfold more middle
  positivity

private def mixed (N : ℕ) := 0.479 * BQ16.cross N 0 4 + 0.551 * BQ16.cross N 0 5 +
  0.485 * BQ16.cross N 0 6

private theorem reclaim_sum (hn : threshold ≤ N) :
    0.22815 * outside N + mixed N + unused N ≤ unspent N + 0.22815 * boost N := by
  let S := V20.survivors N \ rest N
  have hh : mixed N = ∑ p ∈ S, (countAt N p 0:ℝ) * weighted N p := by
    have hm : mixed N = ∑ p ∈ V20.survivors N, (countAt N p 0:ℝ) * weighted N p := by
      simp only [mixed,BQ16.cross,weighted,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [hm]
    symm
    refine sum_subset sdiff_subset fun p hp hn' ↦ ?_
    have hr : p ∈ rest N := by by_contra h; exact hn' (mem_sdiff.mpr ⟨hp,h⟩)
    have hz : countAt N p 0 = 0 := by
      rw [countAt,BN01.band_card hp (by decide : 0 < 16),List.count_eq_zero]
      exact fun h ↦ (by have := ((A79N10.rest_labels hr).2 0 h).1; omega)
    rw [hz,Nat.cast_zero,zero_mul]

  have h : 0.22815 * outside N + mixed N + (∑ p ∈ S, more N p) ≤
      (∑ p ∈ S, lowPay N p) + 0.22815 * boost N := by
    rw [hh,A81N06.Split.outside,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine le_trans (sum_le_sum fun p hp ↦ reclaim (mem_sdiff.mp hp).1) ?_
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ le_max_left _ _) (by norm_num))
  have hs : B81N19.untouched N ⊆ rest N :=
    (filter_subset _ _).trans (filter_subset _ _)
  have ht := Article169.A79N10.surv hn
  unfold S at h
  rw [sum_sdiff_eq_sub ht (f:=lowPay N)] at h
  unfold unused unspent
  rw [sum_add_distrib,sum_sdiff_eq_sub hs,sum_sdiff_eq_sub (hs.trans ht) (f:=lowPay N)]
  linarith only [h]

/-- Analytic rebate paid by the actual (0,4), (0,5), (0,6) moments.
No contribution from (0,7) is used. -/
theorem recoup (hn : threshold ≤ N) (he : Even N) :
    0.22815 * outside N + 0.22698966955 * (H N + H N / log N) + unused N ≤
      unspent N + 0.22815 * boost N + 0.551 * pairErr N := by
  have hf : (∑ k ∈ ({14,15,16} : Finset ℕ), Article169.Next75A17.fee N k)
      ≤ pairErr N := by
    unfold Article169.Next75A17.fee pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at hf

  have h := reclaim_sum hn
  rw [mixed,← Article169.A78N06.block_cross (by decide : 4 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 5 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 6 ∈ Ico 3 12)] at h
  have h0 := P13.hpos (above hn)
  linarith only [h,hf,Article169.A78N06.fee_nonneg N 14,Article169.A78N06.fee_nonneg N 16,
    Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,Article169.A77N17.new06 hn he,
    Article169.Next75A17.base_id N,R71A08.base_tight hn he,h0,div_nonneg h0.le (Real.log_natCast_nonneg N)]

theorem net_count (hn : threshold ≤ N) (he : Even N) :
    -(40.362437543376 * H N) + 0.22698966955 * (H N / log N) -
      55.065440500000730654405 * totalErr N - book N + A81N10.excess N + 18 * survivors N +
      18 * shortCount N + A80N06.Early.gain N + 12.679245 * singleErr N +
      8.9584336 * pairErr N + reimburse N + unused N + errorReturn N +
      0.22815 * A81N06.saved N +
      0.77185 * (B81N10.premium N + B81N10.spare N - B81N10.outside N) <
      18 * (Article169.D b170 N:ℝ) := by
  have ht := Article169.B81N10.early hn he
  have hs := A81N06.settled hn he
  unfold A80N06.Early.bandSlack at ht hs
  unfold reimburse
  linarith only [ht,hs,recoup hn he,pooled hn he,aggregate hn,strip_price hn he,
    Article169.A80N10.balance_raw hn,pay hn he,R66A10.scale hn he,
    P13.hpos (above hn),Article169.B81N06.shared hn he]


/-- One quarter of the simultaneous error estimate covers the three
early intersections with band 8. The other three quarters cover the
strip, leaving credit on each of the two window errors. -/
def errorCredit (N : ℕ) :=
  7.429312900000074293129 * A77N10.windowErr N +
  2.632075200000026320752 * B81N06.Extended.windowErr N +
  0.134624497445 * B81N10.extraErr N

private theorem share (hn : threshold ≤ N) (he : Even N) :
    40.504052400000585040524 * totalErr N + 5.051954500000050519545 * A77N10.restErr N +
      9.5094336 * (singleErr N + pairErr N + tripleErr N) +
      4.500000000000045 * B81N06.Extended.windowErr N + errorCredit N +
      2.242733902555 * B81N10.extraErr N ≤ 55.065440500000730654405 * totalErr N := by
  unfold errorCredit
  linarith only [B81N10.joint_error hn he,B81N06.Extended.joint_error hn he,
    B81N06.Extended.partition N,A77N10.partition N,R70A12.marked_le N]

/-- The switched, low-label and strip estimates in a single net count.
Only the 0.77185 share of the outside toll is converted to a numerical
saving, so the rest of that toll remains in the credit. -/
def credit (N : ℕ) : ℝ :=
  A81N10.excess N + 18 * survivors N + 18 * shortCount N + A80N06.Early.gain N +
  12.679245 * singleErr N + 8.9584336 * pairErr N +
  A79N10.deductions N + A80N10.returned N + A80N10.otherDebit N +
  0.22815 * A80N10.otherToll N + unused N + errorCredit N + 0.22815 * A81N06.saved N

theorem effective (hn : threshold ≤ N) (he : Even N) :
    -(40.311455928112 * H N) + 0.277971284814 * (H N / log N) -
      55.065440500000730654405 * totalErr N - book N + credit N <
      18 * (Article169.D b170 N:ℝ) := by
  have ht := Article169.B81N10.early hn he
  have hs := A81N06.settled hn he
  have hh := P13.hpos (above hn)
  have h8 : 0.050981615264 * (H N + H N / log N) ≤
      0.77185 * (B81N10.premium N + B81N10.spare N - B81N10.outside N +
        A80N10.otherToll N) + 2.242733902555 * B81N10.extraErr N := by
    linarith only [Merge83.lower8 hn he,Merge83.transfer8 N,R71A08.base_tight hn he,
      hh,div_nonneg hh.le (Real.log_natCast_nonneg N)]
  unfold A80N06.Early.bandSlack at ht hs
  unfold credit
  linarith only [ht,hs,h8,recoup hn he,pooled hn he,aggregate hn,strip_price hn he,
    Article169.A80N10.balance_raw hn,pay hn he,R66A10.scale hn he,hh,share hn he]

#print axioms pay
#print axioms ninth
#print axioms idle_nonneg
#print axioms row
#print axioms unspent_nonneg
#print axioms aggregate
#print axioms pooled
#print axioms residual_budget
#print axioms sharp
#print axioms all_levels
#print axioms count
#print axioms unused_nonneg
#print axioms recoup
#print axioms net_count
#print axioms effective
end Article169.A85N19
