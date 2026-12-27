import Side75A13
import Side75A16
import Moment75
import Next75A16
import Next75A02
import Side75A15

/-! Account for side labels 1, 3 and 4 at their actual endpoints, and charge
each anchor row before we sum over the unspent part of the panel. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.Incidence75
open Finset Sift Anchor57 Base59 Charge55 R70A15
open Base60 (b missed off)
open private Article169.R70A15.budget from R70A15
open private Article169.Refund74.incidence from Refund74
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
variable {N p r : ℕ}


open BQ16 (countAt)
open private Article169.BQ04.low_floor from Route60.Q04

private theorem cap (hp : p ∈ V20.survivors N) (i : ℕ) (hi : i < 16) :
    countAt N p i ≤ 11 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨hm,pp⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hc := BD16.low_cost (Nat.sub_lt (pp.pos.trans (mem_range.mp hm)) pp.pos) hr
  have hf := Article169.BQ04.low_floor (V20.low N (N-p))
    (fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2)
  have ha : (V20.low N (N-p)).count 0 ≤ (V20.low N (N-p)).length := List.count_le_length
  rw [countAt, BN01.band_card hp hi]
  exact List.count_le_length.trans (by omega)

private theorem finite (k j v w u : ℕ) (hk : 2 ≤ k) (hc : 100*k + 120*j ≤ 1148)
    (hv : v ≤ j) (hn : ¬ (k = 5 ∧ 4 ≤ j)) :
    (9773/16224) * ((k.choose 2:ℝ) * j) +
      (0.00529) * ((k.choose 2:ℝ) * v) +
      (607/5660) * ((k.choose 2:ℝ) * w) + (571/5660) * ((k.choose 2:ℝ) * u) +
      3 * (k.choose 3:ℝ) - 4 * (k.choose 4:ℝ) ≤
      (k:ℝ) * ((k:ℝ) - 2 + (1549/1698) * j + (15/283) * v + (607/1132) * w + (571/1132) * u) := by
  have hk' : k ≤ 11 := by omega
  have hu : 100 * (k:ℝ) + 120 * j ≤ 1148 := by exact_mod_cast hc
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hv' : (v:ℝ) ≤ j := by exact_mod_cast hv
  have hv0 : 0 ≤ (v:ℝ) := Nat.cast_nonneg _
  have hw : 0 ≤ (w:ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ (u:ℝ) := Nat.cast_nonneg _
  have hf : k = 5 → (j:ℝ) ≤ 3 := fun he ↦ by exact_mod_cast (show j ≤ 3 by omega)
  interval_cases k <;> norm_num [Nat.choose] at hu ⊢ <;>
    (first | linarith only [hj,hv',hv0,hw,ht,hu] | linarith only [hj,hv',hv0,hw,ht,hf rfl])

open private Article169.R66A11.spent Article169.R66A11.term_nonneg from R66A11
open private Article169.BQ13.off_split from Route60.Q13

/-- The same off-band divisor pays in every anchor row. -/
private theorem paid_rows (hp : p ∈ V20.survivors N) (hr : r ∈ start N p) :
    ((start N p).card : ℝ) - 1 + (160/283:ℝ) * (Base60.b N p:ℝ) +
      (15/283:ℝ) * countAt N p 1 + (607/1132:ℝ) * countAt N p 3 + (571/1132:ℝ) * countAt N p 4 ≤
      Article169.R66A11.spent N p r := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i,
    if r ≠ q ∧ q ∣ N-p then R66A11.fee N i r q else 0
  have pos (i : ℕ) : 0 ≤ row i := sum_nonneg fun q _ ↦
    Article169.R66A11.term_nonneg hr i q
  have h0 : row 0 = ((start N p).card:ℝ) - 1 := by
    have eq : ((J12a.band N 0).filter fun q ↦ r ≠ q ∧ q ∣ N-p) = (start N p).erase r := by
      ext q
      simp only [start,mem_filter,mem_erase]
      tauto
    simp only [row,R66A11.fee,ite_true,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,
      card_erase_of_mem hr,Nat.cast_sub (card_pos.mpr ⟨r,hr⟩),Nat.cast_one]
  have side (i : ℕ) (hi : i ≠ 0) (hi' : i < 5)
      (c : ℝ) (hc : c * 0.283 ≤ 0.2945 - Range52.edge (i+1)) (hc0 : 0 ≤ c) :
      c * (((J12a.band N i).filter fun q ↦ q ∣ N-p).card:ℝ) ≤ row i := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_le_sum fun q hq ↦ ?_
    have hq0 : q ∉ J12a.band N 0 :=
      fun h ↦ hi ((mem_filter.mp hq).2.symm.trans (mem_filter.mp h).2)
    have hne : r ≠ q := fun e ↦ hq0 (e ▸ (mem_filter.mp hr).1)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd,ite_eq_left ⟨hne,hd⟩,R66A11.fee,ite_eq_right hi]
      have huq : V04.size N q < Range52.edge (i+1) := by
        apply lt_of_not_ge
        intro ha
        have h := (V18.le_level_iff (N := N) (q := q) (j := i+1)
          (by omega) (by omega)).mpr ha
        have hiq := (mem_filter.mp hq).2
        omega
      obtain ⟨hl,hu⟩ := BM19.start_size hr
      unfold ordinary at hl
      rw [le_div_iff₀ (by linarith only [hl] : 0 < 0.178 + V04.size N r)]
      unfold Base57.pay Base57.y
      exact le_trans (by linarith only [hc,huq,mul_le_mul_of_nonneg_left hu.le hc0])
        (le_max_right _ _)
    · simp only [hd,and_false,ite_false,le_refl]
  refine le_trans (b := ∑ i ∈ range 5, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 5 ≤ 16)) (fun i _ _ ↦ pos i))
  rw [BQ01.card hp,Article169.BQ13.off_split,Nat.cast_add]
  simp only [sum_range_succ,sum_range_zero,zero_add,h0,countAt]
  have h1 := side 1 (by decide) (by decide) (175/283)
    (by change _ ≤ 0.2945 - ((239/2000:ℚ):ℝ); norm_num) (by norm_num)
  have h2 := side 2 (by decide) (by decide) (160/283)
    (by change _ ≤ 0.2945 - ((269/2000:ℚ):ℝ); norm_num) (by norm_num)
  have h3 := side 3 (by decide) (by decide) (607/1132)
    (by change _ ≤ 0.2945 - ((571/4000:ℚ):ℝ); norm_num) (by norm_num)
  have h4 := side 4 (by decide) (by decide) (571/1132)
    (by change _ ≤ 0.2945 - ((607/4000:ℚ):ℝ); norm_num) (by norm_num)
  linarith only [h1,h2,h3,h4]



open private Article169.Next75A16.fee Article169.Next75A16.pair_tangent
  Article169.Next75A16.receipts Article169.Next75A16.panel from Next75A16
open private Article169.BQ01.other_eq from Route60.Q01

private theorem paid_exact (hr : r ∈ start N p) :
    ((start N p).card : ℝ) - 1 + (∑ q ∈ off N p, Article169.Next75A16.fee N r q) +
      (607/1132:ℝ) * countAt N p 3 + (571/1132:ℝ) * countAt N p 4 ≤
      Article169.R66A11.spent N p r := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i,
    if r ≠ q ∧ q ∣ N-p then R66A11.fee N i r q else 0
  have pos (i : ℕ) : 0 ≤ row i := sum_nonneg fun q _ ↦
    Article169.R66A11.term_nonneg hr i q
  have h0 : row 0 = ((start N p).card:ℝ) - 1 := by
    have eq : ((J12a.band N 0).filter fun q ↦ r ≠ q ∧ q ∣ N-p) = (start N p).erase r := by
      ext q
      simp only [start,mem_filter,mem_erase]
      tauto
    simp only [row,R66A11.fee,ite_true,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,
      card_erase_of_mem hr,Nat.cast_sub (card_pos.mpr ⟨r,hr⟩),Nat.cast_one]
  have side (i : ℕ) (hi : i ≠ 0) :
      (∑ q ∈ (J12a.band N i).filter (fun q ↦ q ∣ N-p), Article169.Next75A16.fee N r q) ≤ row i := by
    rw [sum_filter]
    refine sum_le_sum fun q hq ↦ ?_
    have hq0 : q ∉ J12a.band N 0 :=
      fun h ↦ hi ((mem_filter.mp hq).2.symm.trans (mem_filter.mp h).2)
    have hne : r ≠ q := fun e ↦ hq0 (e ▸ (mem_filter.mp hr).1)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd,ite_eq_left ⟨hne,hd⟩,R66A11.fee,ite_eq_right hi]
      exact le_rfl
    · simp only [hd,and_false,ite_false,le_refl]
  have late (i : ℕ) (hi : i ≠ 0) (hi' : i < 5)
      (c : ℝ) (hc : c * 0.283 ≤ 0.2945 - Range52.edge (i+1)) (hc0 : 0 ≤ c) :
      c * (((J12a.band N i).filter fun q ↦ q ∣ N-p).card:ℝ) ≤ row i := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_le_sum fun q hq ↦ ?_
    have hq0 : q ∉ J12a.band N 0 :=
      fun h ↦ hi ((mem_filter.mp hq).2.symm.trans (mem_filter.mp h).2)
    have hne : r ≠ q := fun e ↦ hq0 (e ▸ (mem_filter.mp hr).1)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd,ite_eq_left ⟨hne,hd⟩,R66A11.fee,ite_eq_right hi]
      have huq : V04.size N q < Range52.edge (i+1) := by
        apply lt_of_not_ge
        intro ha
        have h := (V18.le_level_iff (N := N) (q := q) (j := i+1)
          (by omega) (by omega)).mpr ha
        have hiq := (mem_filter.mp hq).2
        omega
      obtain ⟨hl,hu⟩ := BM19.start_size hr
      unfold ordinary at hl
      rw [le_div_iff₀ (by linarith only [hl] : 0 < 0.178 + V04.size N r)]
      unfold Base57.pay Base57.y
      exact le_trans (by linarith only [hc,huq,mul_le_mul_of_nonneg_left hu.le hc0])
        (le_max_right _ _)
    · simp only [hd,and_false,ite_false,le_refl]
  refine le_trans (b := ∑ i ∈ range 5, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 5 ≤ 16)) (fun i _ _ ↦ pos i))
  have hd : Disjoint (J12a.band N 1) (J12a.band N 2) :=
    disjoint_left.mpr fun _ hx hy ↦ (by decide : (1 : ℕ) ≠ 2)
      ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [Base60.off,Article169.BQ01.other_eq,filter_union,sum_union (disjoint_filter_filter hd)]
  simp only [sum_range_succ,sum_range_zero,zero_add,h0]
  have h3 := late 3 (by decide) (by decide) (607/1132)
    (by change _ ≤ 0.2945 - ((571/4000:ℚ):ℝ); norm_num) (by norm_num)
  have h4 := late 4 (by decide) (by decide) (571/1132)
    (by change _ ≤ 0.2945 - ((607/4000:ℚ):ℝ); norm_num) (by norm_num)
  unfold countAt
  linarith only [side 1 (by decide),side 2 (by decide),h3,h4]


private theorem margin (hp : p ∈ V20.survivors N) :
    (∑ q ∈ off N p, V04.size N q) + 0.015 * countAt N p 1 ≤ 0.1345 * b N p := by
  have h : 0.015 * countAt N p 1 ≤ ∑ q ∈ off N p, (0.1345 - V04.size N q) := by
    rw [countAt,mul_comm,← nsmul_eq_mul,← sum_const]
    have hs : ((J12a.band N 1).filter fun q ↦ q ∣ N-p) ⊆ off N p := by
      rw [off,Article169.BQ01.other_eq,filter_union]
      exact subset_union_left
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
      (fun _ hq _ ↦ sub_nonneg.mpr (BQ03.off_size hq).le))
    refine sum_le_sum fun q hq ↦ ?_
    have hu : V04.size N q < ((239/2000:ℚ):ℝ) := by
      apply lt_of_not_ge
      intro hh
      have h := (V18.le_level_iff (N := N) (q := q) (j := 2) (by decide) (by decide)).mpr hh
      have hiq := (mem_filter.mp (mem_filter.mp hq).1).2
      omega
    norm_num at hu
    linarith only [hu]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← BQ01.card hp] at h
  linarith only [h]

private theorem dense (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : (start N p).card = 5) (hj : 4 ≤ b N p) :
    (9773/16224) * (10 * (b N p:ℝ)) + 0.0529 * countAt N p 1 - 5 ≤ Article169.Next75A16.receipts N p := by
  have ht := sum_le_sum (s := start N p) fun r hr ↦
    sum_le_sum (s := off N p) fun q hq ↦ Article169.Next75A16.pair_tangent hr hq
  have hs := Next75A16.sizes hn hp
  have hy := margin hp
  have hv : (countAt N p 1:ℝ) ≤ 11 := by exact_mod_cast cap hp 1 (by decide)
  have hz := Nat.cast_nonneg (α := ℝ) (countAt N p 1)
  have ho := (BQ01.card hp).symm
  have hb := Article169.R70A15.budget hp
  have cases' : b N p = 4 ∨ b N p = 5 := by omega
  unfold Article169.Next75A16.receipts
  refine le_trans ?_ ht
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    hk,ho,Nat.cast_ofNat] at ⊢
  rcases cases' with hj'|hj' <;> rw [hj'] at hy ⊢ <;> push_cast at hy ⊢ <;>
    linarith only [hs,hy,hz,hv]

private def item (N p i : ℕ) : ℝ := ((start N p).card.choose 2:ℝ) * countAt N p i
private def core (N p : ℕ) : ℝ := ((start N p).card.choose 2:ℝ) * b N p
private def price (N p : ℕ) : ℝ := Article169.R66A12.row N p (R70A04.price N)

private theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    (9773/16224) * core N p + (0.00529) * item N p 1 + (607/5660) * item N p 3 +
      (571/5660) * item N p 4 +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) ≤
        Recovery67.extra N p + price N p := by
  unfold core item price
  have hv := (mem_inter.mp hp).1
  by_cases hk : 2 ≤ (start N p).card
  · have h := sum_le_sum (s := start N p) fun r hr ↦
      sub_le_sub_left (paid_rows hv hr) (1:ℝ)
    rw [← R66A11.net,sum_const,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    have hv1 : countAt N p 1 ≤ b N p := by
      rw [BQ01.card hv,Article169.BQ13.off_split]
      exact Nat.le_add_right _ _
    rw [Recovery67.extra,R66A11.slack]
    by_cases hx : (start N p).card = 5 ∧ 4 ≤ b N p
    · have he := sum_le_sum (s := start N p) fun r hr ↦ sub_le_sub_left (paid_exact hr) (1:ℝ)
      rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
        sum_const,sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,hx.1] at he
      have ht := dense hn hv hx.1 hx.2
      simp only [Article169.Next75A16.receipts,sum_add_distrib] at ht
      norm_num [hx.1,Nat.choose] at he ⊢
      linarith only [he,hi,ht,Article169.Next75A16.panel hv,
        Nat.cast_nonneg (α := ℝ) (countAt N p 3),Nat.cast_nonneg (α := ℝ) (countAt N p 4)]
    · have hf := finite _ _ _ (countAt N p 3) (countAt N p 4) hk (Article169.R70A15.budget hv) hv1 hx
      linarith only [hf,hi,h,Article169.Refund74.incidence hv]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 3),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 4)]
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero]
    exact add_nonneg (Recovery67.nonnegative hn hp) (Article169.R66A12.row_nonneg _ _ _)

private theorem kept (hn : threshold ≤ N) (f : ℕ → ℝ)
    (hf : ∀ p ∈ V20.survivors N, f p ≤ 605)
    (hz : ∀ p ∈ single N, f p = 0) :
    (∑ p ∈ V20.survivors N, f p) - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, f p := by
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have he : (∑ p ∈ V20.survivors N, f p) - (∑ p ∈ Base57.clean N, f p) ≤
      ((V20.survivors N \ Base57.clean N).card:ℝ) * 605 := by
    rw [← sum_sdiff_eq_sub sub]
    refine le_trans (sum_le_sum (s := V20.survivors N \ Base57.clean N)
      (g := fun _ ↦ (605:ℝ)) fun p hp ↦ hf p (mem_sdiff.mp hp).1) ?_
    simp only [sum_const,nsmul_eq_mul,le_refl]
  rw [sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _),
    sum_eq_zero hz]
  linarith only [he, BN09.exceptional_card hn]

private theorem bound (hp : p ∈ V20.survivors N) {j : ℕ} (hj : j ≤ 11) :
    ((start N p).card.choose 2:ℝ) * j ≤ 605 := by
  have hc := Article169.R70A15.budget hp
  have ha := Nat.choose_le_choose 2 (show (start N p).card ≤ 11 by omega)
  exact_mod_cast (show (start N p).card.choose 2 * j ≤ 605 from Nat.mul_le_mul ha hj)

private theorem separate (N : ℕ) (hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N) :
    (∑ p ∈ Base57.clean N \ single N, price N p) + (589/1698) * Side75A15.unusedHits N ≤
      Panel74.unused N := by
  let s := single N \ R66A13.both N
  have ht : s ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1,
      (mem_sdiff.mp hp).2⟩
  have hd : Disjoint (Base57.clean N \ single N) s :=
    disjoint_left.mpr fun _ hp hq ↦ (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1
  have hu : (589/1698) * Side75A15.unusedHits N ≤ ∑ p ∈ s, price N p := by
    rw [Side75A15.unusedHits,mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    have h := Article169.Refund74.incidence (mem_sdiff.mp (ht hp)).1
    rw [(mem_filter.mp (mem_sdiff.mp hp).1).2,Nat.cast_one,one_mul] at h
    exact h
  refine (add_le_add le_rfl hu).trans ?_
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg (union_subset hs ht)
    (fun _ _ _ ↦ Article169.R66A12.row_nonneg _ _ _)

theorem aggregate (hn : threshold ≤ N) :
    (9773/16224) * (missed N - 1210 * (H N / 10^150)) +
      (0.00529) * (Fine66.tri N 1 0 - 1210 * (H N / 10^150)) +
      (607/5660) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (571/5660) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N ≤ outside N + Panel74.unused N - (589/1698) * Side75A15.unusedHits N := by
  have hw : missed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, core N p := by
    refine kept hn (core N) (fun p hp ↦ bound hp ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      omega
    · simp [core,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := kept hn (fun p ↦ item N p i)
    (fun p hp ↦ bound hp (cap hp i hi))
    (fun p hp ↦ by simp [item,(mem_filter.mp hp).2])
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
  have hp := separate N hs
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    point hn (mem_sdiff.mp hp).1
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold outside
  linarith only [hw,h1,h3,h04,ht,h4,hp,hv]

#print axioms aggregate
end Article169.Incidence75
