import A76N15
import A76N16
import Positive76

/-! A quarter of each ordered additional anchor is charged to a narrow 011.
The nonnegative remainder is supported on one through four anchors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.B76N15
open Finset Sift Anchor57 Base59 Charge55 R70A15 A76N15
open BQ16 (countAt)
open Base60 (b missed off)
open Side75A15 (collisions positive_at_most_one)
open private Article169.A76N15.scale Article169.A76N15.scale_pos
  Article169.A76N15.localCount Article169.A76N15.local_eq Article169.A76N15.extra_eq from A76N15
open private Article169.BD11.inside from Route55.D11
open private Article169.R70A15.budget from R70A15
open private Article169.Incidence75.paid_rows Article169.Incidence75.paid_exact
  Article169.Incidence75.margin Article169.Incidence75.price Article169.Incidence75.item
  Article169.Incidence75.core Article169.Incidence75.kept Article169.Incidence75.bound
  Article169.Incidence75.cap Article169.Incidence75.separate from Incidence75
open private Article169.A76N16.point Article169.A76N16.singleton_fee
  Article169.A76N16.pair11 Article169.A76N16.bill Article169.A76N16.kept11 from A76N16
open private Article169.Side75A15.sub Article169.Side75A15.clean Article169.Side75A15.pos from Side75A15
open private Article169.Next75A16.fee from Next75A16
open private Article169.R66A11.spent from R66A11
local notation "core" => Article169.Incidence75.core
local notation "item" => Article169.Incidence75.item
local notation "pairs" => Article169.A76N16.pair11
local notation "payrow" => Article169.A76N16.bill
local notation "lc" => Article169.A76N15.localCount
variable {N p r : ℕ}

def taper (k : ℕ) : ℝ := max 0 (1 - ((k:ℝ)-1)/4)
def addend (N p : ℕ) := 0.04122 * taper (start N p).card * (lc N p:ℝ)
def bonus (N : ℕ) := ∑ p ∈ Base57.clean N, addend N p

theorem raw_quarter (hn : threshold ≤ N) (he : Even N) :
    0.000004778 * H N - 4.95 * totalErr N <
      raw N - A76N15.extra N (J12a.band N 0) / 4 := by
  have hp := P13.hpos (above hn)
  have hm := mass_lower hn
  have hs := mul_le_mul (BG08.base_lower hn he) hm (by norm_num)
    (Article169.A76N15.scale_pos hn he)
  change 12.9023388 * H N * 0.0000016823 ≤ Article169.A76N15.scale N * mass3 N at hs
  have ha : Z10.mass (J12a.band N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hk : 0 ≤ 3.32 * Article169.A76N15.scale N * mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (Article169.A76N15.scale_pos hn he))
      (by linarith only [hm])
  linarith only [hp,hs,raw_lower hn he,extra_upper hn he (Subset.refl (J12a.band N 0)),
    mul_le_mul_of_nonneg_left ha hk]

private theorem low_le (hn : threshold ≤ N) (p : ℕ) :
    smallCount N p ≤ (start N p).card := card_le_card (filter_subset_filter _ (low_sub hn))

private theorem side_le_one (hn : threshold ≤ N) (p : ℕ) :
    sideCount N p ≤ countAt N p 1 := card_le_card (filter_subset_filter _ (side_sub hn))

private theorem lc_le (hn : threshold ≤ N) (p : ℕ) : (lc N p:ℝ) ≤ pairs N p := by
  rw [Article169.A76N15.local_eq hn,Article169.A76N16.pair11]
  exact_mod_cast Nat.mul_le_mul (low_le hn p) (Nat.choose_le_choose 2 (side_le_one hn p))

theorem bonus_lower (hn : threshold ≤ N) (he : Even N) :
    0.00000019694 * H N - 0.204039 * totalErr N < bonus N := by
  have hs : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hx : (∑ p ∈ V20.survivors N \ Base57.clean N, addend N p) ≤
      ((V20.survivors N \ Base57.clean N).card:ℝ) * 32 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    have hv := (mem_sdiff.mp hp).1
    have hl := Article169.R70A15.budget hv
    have ht := Nat.choose_le_choose 2 (Article169.Incidence75.cap hv 1 (by decide))
    have h : pairs N p ≤ 605 := by
      unfold Article169.A76N16.pair11
      exact_mod_cast (show (start N p).card * (countAt N p 1).choose 2 ≤ 605 from
        Nat.mul_le_mul (show (start N p).card ≤ 11 by omega) ht)
    have hk : taper (start N p).card ≤ 1.25 :=
      max_le (by norm_num) (by linarith only [Nat.cast_nonneg (α:=ℝ) (start N p).card])
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 0.04122))
      ((lc_le hn p).trans h) (Nat.cast_nonneg _) (by norm_num)).trans (by norm_num)
  rw [sum_sdiff_eq_sub hs] at hx
  have h : 0.04122 * (raw N - A76N15.extra N (J12a.band N 0) / 4) ≤
      ∑ p ∈ V20.survivors N, addend N p := by
    have ha : raw N = ∑ p ∈ V20.survivors N, (lc N p:ℝ) := by
      simp only [raw,A76N15.actual,← Prime55.count_eq,S14.count,Article169.A76N15.localCount,← sum_boole]
      rw [sum_comm]
    rw [ha,Article169.A76N15.extra_eq hn (low_sub hn) (Subset.refl _),
      Finset.sum_div,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun p _ ↦ ?_
    change 0.04122 * (_ - (((start N p).card:ℝ)-1) * _ / 4) ≤ _
    unfold addend taper
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 0.04122)) (Nat.cast_nonneg _))
    ring
  unfold bonus
  linarith only [hx,h,raw_quarter hn he,BN09.exceptional_card hn,P13.hpos (above hn)]

open private Article169.BQ14.first from Route60.Q14
open private Article169.A76N16.bounds Article169.A76N16.margin Article169.A76N16.js
  Article169.A76N16.choose_cap Article169.A76N16.mass Article169.A76N16.sides
  Article169.A76N16.revenue Article169.A76N16.actual Article169.A76N16.paid
  Article169.A76N16.panel from A76N16
open A76N16 (demand)

private theorem short_poly {k j v w u : ℕ} (hk : 2 ≤ k) (hu : k ≤ 4)
    (hb : 100*k+120*j ≤ 1148) (hc : v+w+u ≤ j) :
    0.283 * (demand k j v w u + 0.04122 * taper k * ((k:ℝ) * (v.choose 2 : ℝ))) ≤
      (k:ℝ) * (589/1500*j - (0.1345*j - 0.015*v + 0.00825*w + 0.01725*u)) := by
  have hv : (v:ℝ) + w + u ≤ j := by exact_mod_cast hc
  have h0 := Nat.cast_nonneg (α := ℝ) v
  have h3 := Nat.cast_nonneg (α := ℝ) w
  have h4 := Nat.cast_nonneg (α := ℝ) u
  have ht := Article169.A76N16.choose_cap (show v ≤ 11 by omega)
  interval_cases k <;> norm_num [demand,taper,Nat.choose] <;>
    linarith only [hv,h0,h3,h4,ht]

private theorem cover_bonus (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : 2 ≤ (start N p).card) (hu : (start N p).card ≤ 4) :
    demand (start N p).card (Article169.A76N16.sides N p).card (countAt N p 1)
      (countAt N p 3) (countAt N p 4) + 0.04122 * taper (start N p).card * pairs N p ≤
      Article169.A76N16.revenue N p := by
  obtain ⟨hb,_,hm⟩ := Article169.A76N16.bounds hn hp
  have hv := Next75A15.one_le_side hp
  have hc : countAt N p 1 + countAt N p 3 + countAt N p 4 ≤
      (Article169.A76N16.sides N p).card := by rw [Article169.A76N16.js hp]; omega
  have hf := Article169.A76N16.margin hp
  have hm0 : 0 ≤ Article169.A76N16.mass N p := le_trans (by positivity) hm
  have h := sum_le_sum (s := start N p) fun r hr ↦
    div_le_div_of_nonneg_left hm0
      (show 0 < 0.178 + V04.size N r by
        have hh := (BM19.start_size hr).1
        unfold ordinary at hh
        linarith only [hh])
      (show 0.178 + V04.size N r ≤ 0.283 by linarith only [(BM19.start_size hr).2])
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at h
  refine le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.283)).mpr ?_) h
  rw [mul_comm _ (0.283:ℝ)]
  exact (short_poly hk hu hb hc).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hf _) (Nat.cast_nonneg _))

private theorem multi (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    (9773/16224) * core N p + 0.00625 * item N p 1 + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + 0.00003 * pairs N p +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) +
      addend N p ≤ Recovery67.extra N p + payrow N p := by
  have base := Article169.A76N16.point hn hp
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  by_cases hu : (start N p).card ≤ 4
  · by_cases hk : 2 ≤ (start N p).card
    · have hr := cover_bonus hn hv hk hu
      have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
      have hz := mul_le_mul_of_nonneg_left (lc_le hn p)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.04122) (le_max_left (0:ℝ)
          (1 - (((start N p).card:ℝ)-1)/4)))
      change addend N p ≤ 0.04122 * taper (start N p).card * pairs N p at hz
      rw [Article169.A76N16.js hv,demand,Article169.A76N16.revenue] at hr
      push_cast at hr
      simp only [← Article169.A76N16.actual,sum_add_distrib] at hr
      have h := sum_le_sum (s := start N p) fun r hq ↦
        sub_le_sub_left (Article169.A76N16.paid hq) (1:ℝ)
      rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
        nsmul_eq_mul,nsmul_eq_mul] at h
      rw [Recovery67.extra,R66A11.slack]
      unfold Article169.Incidence75.core Article169.Incidence75.item
        Article169.A76N16.pair11 Article169.A76N16.bill Article169.Incidence75.price
      linarith only [hr,hi,h,Article169.A76N16.panel hv,hz]
    · have hn1 : (start N p).card ≠ 1 := fun h ↦ hs (mem_filter.mpr ⟨hc,h⟩)
      have he := low_le hn p
      have hl : smallCount N p = 0 := by omega
      rw [addend,Article169.A76N15.local_eq hn,hl,zero_mul,Nat.cast_zero,mul_zero,add_zero]
      exact base
  · have hh : (5:ℝ) ≤ (start N p).card := by exact_mod_cast
      (show 5 ≤ (start N p).card by omega)
    rw [addend,taper,max_eq_left (by linarith only [hh]),mul_zero,zero_mul,add_zero]
    exact base

private theorem small_fee {j v : ℕ} (hj : 2 ≤ j) (hv : v ≤ j) (hu : j ≤ 8) :
    0.13074 + 0.14722*(v.choose 2:ℝ) ≤ (160/266.5)*(j:ℝ) + (15/266.5)*v - 1 := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hv' : (v:ℝ) ≤ j := by exact_mod_cast hv
  have hv8 : v ≤ 8 := by omega
  interval_cases v <;> norm_num [Nat.choose] <;> push_cast at hv' <;> linarith only [hj',hv']

private theorem small_price (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hr : r ∈ start N p) (hx : r ∈ low N) :
    (160/266.5) * (b N p:ℝ) + (15/266.5) * countAt N p 1 ≤
      ∑ q ∈ off N p, Article169.Next75A16.fee N r q := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hr0 : (0:ℝ) < r := by exact_mod_cast
    (BD05.early_prime N r (Article169.BQ14.first N (mem_filter.mp hr).1)).pos
  have hr1 : (r:ℝ) < (N:ℝ)^(0.0885:ℝ) := Nat.lt_ceil.mp
    (Article169.BD11.inside (mem_filter.mp hx).1).2.2
  have hr2 : V04.size N r ≤ 0.0885 := by
    rw [V04.size,div_le_iff₀ (Real.log_pos hN)]
    have h := Real.log_lt_log hr0 hr1
    rw [Real.log_rpow (zero_lt_one.trans hN)] at h
    exact h.le
  have hh := (BM19.start_size hr).1
  unfold ordinary at hh
  have hd : 0 < 0.178 + V04.size N r := by linarith only [hh]
  have hm := sum_le_sum (s := off N p) fun q _ ↦
    (le_max_right (0:ℝ) (Base57.y - V04.size N q))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← BQ01.card hp,Base57.y] at hm
  rw [show (∑ q ∈ off N p, Article169.Next75A16.fee N r q) =
      (∑ q ∈ off N p, Base57.pay N q) / (0.178 + V04.size N r) by rw [sum_div]; rfl]
  refine le_trans ?_ (div_le_div_of_nonneg_left (sum_nonneg fun q _ ↦ BG01.pay_nonneg N q)
    hd (show 0.178 + V04.size N r ≤ 0.2665 by linarith only [hr2]))
  change (b N p:ℝ)*0.2945 - _ ≤ ∑ q ∈ off N p, Base57.pay N q at hm
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.2665)]
  linarith only [hm,Article169.Incidence75.margin hp]

private theorem singleton (hn : threshold ≤ N) (hp : p ∈ collisions N) :
    0.13074 + 0.106 * ((countAt N p 1).choose 2:ℝ) + addend N p ≤
      Recovery67.extra N p := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  have hv := (mem_inter.mp (mem_filter.mp ha).1).1
  have hk := (mem_filter.mp ha).2
  have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
  by_cases hx : smallCount N p = 0
  · rw [addend,Article169.A76N15.local_eq hn,hx,zero_mul,Nat.cast_zero,mul_zero,add_zero]
    have hu := sum_le_sum (s := start N p) fun r hr ↦
      sub_le_sub_left (Article169.Incidence75.paid_rows hv hr) (1:ℝ)
    rw [← R66A11.net,sum_const,nsmul_eq_mul,hk] at hu
    have ht := Article169.A76N16.singleton_fee hb (Next75A15.one_le_side hv) (BQ04.side_cap hv hk)
    rw [Recovery67.extra,R66A11.slack,hk]
    norm_num [Nat.choose] at hu ⊢
    linarith only [hu,hi,ht,Nat.cast_nonneg (α := ℝ) (countAt N p 3),
      Nat.cast_nonneg (α := ℝ) (countAt N p 4)]
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < ((low N).filter fun r ↦ r ∣ N-p).card
    from Nat.pos_of_ne_zero hx)
  obtain ⟨hrx,hrd⟩ := mem_filter.mp hr
  have hr' : r ∈ start N p := mem_filter.mpr ⟨low_sub hn hrx,hrd⟩
  have eq : start N p = {r} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hr')
    (by rw [hk,card_singleton])).symm
  have hu := Article169.Incidence75.paid_exact hr'
  rw [hk] at hu
  have ht := small_fee hb (Next75A15.one_le_side hv) (BQ04.side_cap hv hk)
  have hb' := lc_le hn p
  rw [Article169.A76N16.pair11,hk,Nat.cast_one,one_mul] at hb'
  rw [Recovery67.extra,R66A11.slack,R66A11.net,hk,eq,sum_singleton,addend,hk]
  norm_num [Nat.choose,taper] at hu ⊢
  linarith only [hu,hi,ht,small_price hn hv hr' hrx,hb',Nat.cast_nonneg (α := ℝ) (countAt N p 3),
    Nat.cast_nonneg (α := ℝ) (countAt N p 4)]

theorem single_refund (hn : threshold ≤ N) :
    outside N + (0.13074 * ((collisions N).card:ℝ) + 0.106 * Next75A15.singlePairs N + ∑ p ∈ single N, addend N p)
      ≤ Finish67.spill N := by
  have hs : collisions N ⊆ single N \ R66A13.both N := by
    intro p hp
    obtain ⟨h,hb⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨h,fun ha ↦ (not_le.mpr hb)
      (positive_at_most_one hn (Article169.Side75A15.pos ha))⟩
  have he : Next75A15.singlePairs N =
      ∑ p ∈ collisions N, ((countAt N p 1).choose 2:ℝ) := by
    rw [Next75A15.singlePairs,collisions,sum_filter]
    refine sum_congr rfl fun p hp ↦ ?_
    split
    · rfl
    · rename_i hb
      have hv := Next75A15.one_le_side (mem_inter.mp (mem_filter.mp hp).1).1
      rw [Nat.choose_eq_zero_of_lt (by omega : countAt N p 1 < 2),Nat.cast_zero]
  have hz : (∑ p ∈ single N, addend N p) = ∑ p ∈ collisions N, addend N p := by
    rw [collisions,sum_filter]
    refine sum_congr rfl fun p hp ↦ ?_
    split
    · rfl
    · next h =>
      have hv := A76N15.side_le hn (mem_inter.mp (mem_filter.mp hp).1).1
      rw [addend,Article169.A76N15.local_eq hn,
        Nat.choose_eq_zero_of_lt (by omega : sideCount N p < 2),mul_zero,Nat.cast_zero,mul_zero]
  have hc : 0.13074 * ((collisions N).card:ℝ) + 0.106 * Next75A15.singlePairs N +
      (∑ p ∈ single N, addend N p) ≤ ∑ p ∈ collisions N, Recovery67.extra N p := by
    rw [he,hz,mul_comm (0.13074:ℝ),← nsmul_eq_mul,← sum_const,mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun _ hp ↦ singleton hn hp
  have ha := Article169.Side75A15.sub N
  have hb := Article169.Side75A15.clean N
  have hx : Finish67.spill N = outside N +
      ∑ p ∈ single N \ R66A13.both N, Recovery67.extra N p := by
    rw [Finish67.spill,R70A15.outside,← R66A13.both,
      sum_sdiff_eq_sub (ha.trans hb),sum_sdiff_eq_sub hb,sum_sdiff_eq_sub ha]
    ring
  rw [hx]
  exact add_le_add le_rfl (hc.trans (sum_le_sum_of_subset_of_nonneg hs
    fun _ hp _ ↦ Recovery67.nonnegative hn (hb (mem_sdiff.mp hp).1)))

theorem aggregate (hn : threshold ≤ N) :
    (9773/16224) * (missed N - 1210 * (H N / 10^150)) +
      0.00625 * (Fine66.tri N 1 0 - 1210 * (H N / 10^150)) +
      (2999/5094) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + bonus N ≤
      Finish67.spill N + Panel74.unused N := by
  have hw : missed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, core N p := by
    refine Article169.Incidence75.kept hn (core N) (fun p hp ↦ Article169.Incidence75.bound hp ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      omega
    · simp [Article169.Incidence75.core,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h1 := hi 1 (by decide)
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  change Next75A02.missed004 N - _ ≤ _ at h04
  have h01 : (∑ p ∈ V20.survivors N, item N p 1) = Fine66.tri N 1 0 :=
    sum_congr rfl (fun p _ ↦ mul_comm _ _)
  rw [h01] at h1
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
  have hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hp).1).1,fun hb ↦ ?_⟩
    have hv : p ∈ BQ19.positive N :=
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive
    exact (mem_sdiff.mp hp).2 (mem_filter.mp hv).1
  have hp := Article169.Incidence75.separate N hs
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    multi hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold Article169.A76N16.bill at hv
  rw [sum_sdiff_eq_sub (Article169.Side75A15.clean N) (f := addend N)] at hv
  unfold bonus
  have hs' := single_refund hn
  unfold outside at hs'
  linarith only [hw,h1,h3,h04,ht,h4,hp,hv,Article169.A76N16.kept11 hn,hs']

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.6061143218738124 * H N + 0.6059543107430979 * (H N / Real.log N) +
      3 * Base58.triples N - (429972418829/14348100000) * totalErr N -
      Reduction74.cost N + Rank75.credit N + 0.10597 * Next75A15.singlePairs N + bonus N <
      ((Band59.short N).card:ℝ) := by
  have ha := Next75A14.short_raw hn he
  unfold Finish67.charge at ha
  unfold Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ha,aggregate hn,R71A12.mixed_lower hn he,Moment75.mixed_lower hn he,
    Next75A13.mixed_lower hn he,Next75A02.lower004 hn he,Next75A19.mixed_lower_log hn he,
    QuarticEnvelope74.bound hn he,Rank75.priced hn he,P13.hpos (above hn),hq]

theorem floor_count (hn : threshold ≤ N) (he : Even N) :
    0.6286138936099824 * H N + 0.6284538824790428 * (H N / Real.log N) -
      (429972418829/14348100000 + 9) * totalErr N -
      Reduction74.cost N + Rank75.credit N + 0.10597 * Next75A15.singlePairs N + bonus N <
      (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [before hn he,R71A13.triples_with_log_finer hn he,hq]



#print axioms bonus_lower
#print axioms floor_count

theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.6286140905499824 * H N + 0.6284538824790428 * (H N / Real.log N) -
      (429972418829/14348100000 + 9.204039) * totalErr N -
      Reduction74.cost N + Rank75.credit N + 0.10597 * Next75A15.singlePairs N <
      (D b170 N:ℝ) := by
  linarith only [floor_count hn he,bonus_lower hn he]

open Filter
theorem eventual_floor : ∀ᶠ N : ℕ in atTop, Even N →
    0.6286140905499823 * H N - Reduction74.cost N + Rank75.credit N +
      0.10597 * Next75A15.singlePairs N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  linarith only [improved hn he, Band55.small_error hn hb,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms improved
#print axioms eventual_floor

theorem eventual_bonus : ∀ᶠ N : ℕ in atTop, Even N →
    0.00000019693 * H N < bonus N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  linarith only [bonus_lower hn he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms eventual_bonus
end Article169.B76N15
