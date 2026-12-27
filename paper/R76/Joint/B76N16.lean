import A76N16
import A76N13
import A76N04

/-! Five side bands, with one denominator per actual anchor. The
multiplicity-four check keeps the distinct endpoints of all five labels.
The singleton calculation is imported once, with its collision refund. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.B76N16
open Finset Sift Anchor57 Base59 Charge55 R70A15
open BQ16 (countAt)
open Base60 (b missed off)
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
open private Article169.R66A11.spent Article169.R66A11.term_nonneg from R66A11
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.Incidence75.cap Article169.Incidence75.kept
  Article169.Incidence75.bound Article169.Incidence75.separate Article169.Incidence75.margin
  Article169.Incidence75.paid_rows Article169.Incidence75.item Article169.Incidence75.core
  Article169.Incidence75.price from Incidence75
open private Article169.R70A15.budget from R70A15
variable {N p r q s : ℕ}

open private Article169.A76N16.sides Article169.A76N16.hit Article169.A76N16.Y
  Article169.A76N16.js Article169.A76N16.data Article169.A76N16.limits
  Article169.A76N16.d12 Article169.A76N16.d34 Article169.A76N16.pair
  Article169.A76N16.margin Article169.A76N16.pair11 Article169.A76N16.kept11
  Article169.A76N16.choose_cap from A76N16
open private Article169.A76N13.late_pair Article169.A76N13.late from A76N13
open Side75A15 (collisions)
local notation "prior" => Article169.A76N16.sides
local notation "hit" => Article169.A76N16.hit

private def sides (N p : ℕ) := prior N p ∪ hit N p 5
private def Y (N p : ℕ) := ∑ q ∈ sides N p, V04.size N q

private theorem d5 (N p : ℕ) : Disjoint (prior N p) (hit N p 5) := by
  refine disjoint_left.mpr fun q h h' ↦ ?_
  have a := (Article169.A76N16.data h).2.2.2
  have b' := (mem_filter.mp (mem_filter.mp h').1).2
  omega

private theorem js (hp : p ∈ V20.survivors N) :
    (sides N p).card = b N p + countAt N p 3 + countAt N p 4 + countAt N p 5 := by
  rw [sides,card_union_of_disjoint (d5 N p),Article169.A76N16.js hp]
  rfl

private theorem data (hs : s ∈ sides N p) : s ∈ G19.late N ∧ s ∣ N-p ∧
    1 ≤ Tables.level N s ∧ Tables.level N s < 6 := by
  rcases mem_union.mp hs with h|h
  · obtain ⟨ha,hb,hc,hd⟩ := Article169.A76N16.data h
    exact ⟨ha,hb,hc,by omega⟩
  obtain ⟨ha,hd⟩ := mem_filter.mp h
  obtain ⟨hl,hi⟩ := mem_filter.mp ha
  exact ⟨hl,hd,by omega,by omega⟩

private theorem limits (hs : s ∈ sides N p) :
    0.105 ≤ V04.size N s ∧ V04.size N s < 0.16675 := by
  obtain ⟨_,_,hj,hi⟩ := data hs
  have h1 := (V18.le_level_iff (N := N) (q := s) (j := 1) (by decide) (by decide)).mp hj
  have h5 := lt_of_not_ge (fun h ↦ hi.not_ge
    ((V18.le_level_iff (N := N) (q := s) (j := 6) (by decide) (by decide)).mpr h))
  change (((21/200:ℚ):ℝ)) ≤ V04.size N s at h1
  change V04.size N s < ((667/4000:ℚ):ℝ) at h5
  norm_num at h1 h5
  exact ⟨by linarith only [h1],by linarith only [h5]⟩

private theorem pair (hp : p ∈ V20.survivors N) (hr : r ∈ start N p)
    (hs : s ∈ sides N p) :
    (r,s) ∈ R66A12.panel N (R70A04.price N) ∧ modulus {r,s} ∣ N-p ∧
      (589/1698:ℝ) ≤ R70A04.price N (r,s) := by
  rcases mem_union.mp hs with h|h
  · exact Article169.A76N16.pair hp hr h
  exact Article169.A76N13.late_pair hp hr (mem_filter.mpr
    ⟨mem_union_right _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩)

private def fee (N r q : ℕ) := Base57.pay N q / (0.178 + V04.size N r)

private theorem paid (hr : r ∈ start N p) :
    ((start N p).card : ℝ) - 1 + (∑ q ∈ sides N p, fee N r q) ≤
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
      (∑ q ∈ (J12a.band N i).filter (fun q ↦ q ∣ N-p), fee N r q) ≤ row i := by
    rw [sum_filter]
    refine sum_le_sum fun q hq ↦ ?_
    have hq0 : q ∉ J12a.band N 0 :=
      fun h ↦ hi ((mem_filter.mp hq).2.symm.trans (mem_filter.mp h).2)
    have hne : r ≠ q := fun e ↦ hq0 (e ▸ (mem_filter.mp hr).1)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd,ite_eq_left ⟨hne,hd⟩,R66A11.fee,ite_eq_right hi]
      exact le_rfl
    · simp only [hd,and_false,ite_false,le_refl]
  refine le_trans (b := ∑ i ∈ range 6, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 6 ≤ 16)) (fun i _ _ ↦ pos i))
  have hd : Disjoint (J12a.band N 1) (J12a.band N 2) :=
    disjoint_left.mpr fun _ hx hy ↦ (by decide : (1 : ℕ) ≠ 2)
      ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [sides,sum_union (d5 N p),Article169.A76N16.sides,sum_union (Article169.A76N16.d12 N p),
      sum_union (Article169.A76N16.d34 N p),Article169.A76N16.hit,Article169.A76N16.hit,
      Article169.A76N16.hit,Base60.off,Article169.BQ01.other_eq,filter_union,sum_union (disjoint_filter_filter hd)]
  simp only [sum_range_succ,sum_range_zero,zero_add,h0]
  linarith only [side 1 (by decide),side 2 (by decide),side 3 (by decide),side 4 (by decide),side 5 (by decide)]

private theorem panel (hp : p ∈ V20.survivors N) :
    (∑ r ∈ start N p, ∑ q ∈ sides N p, R70A04.price N (r,q)) ≤
      Article169.R66A12.row N p (R70A04.price N) := by
  let t := start N p ×ˢ sides N p
  have ht (x : ℕ × ℕ) (hx : x ∈ t) :=
    pair hp (mem_product.mp hx).1 (mem_product.mp hx).2
  have hs : t ⊆ R66A12.panel N (R70A04.price N) := fun x hx ↦ (ht x hx).1
  have he : (∑ r ∈ start N p, ∑ q ∈ sides N p, R70A04.price N (r,q)) =
      ∑ x ∈ t, R70A04.price N x := by rw [show t = start N p ×ˢ sides N p from rfl, sum_product]
  rw [he, Article169.R66A12.row]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ hx _ ↦ ite_nonneg (mem_filter.mp hx).2.le le_rfl))
  refine sum_le_sum fun x hx ↦ ?_
  rw [ite_eq_left (ht x hx).2.1]

private theorem sizes (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (∑ r ∈ start N p, V04.size N r) + Y N p ≤ 1 := by
  have hlt : p < N := by have h := (mem_filter.mp hp).2.1; omega
  have hs := BM19.start_subset hlt
  have ho : sides N p ⊆ rest N p := by
    intro q hq
    obtain ⟨hl,hd,hi,_⟩ := data hq
    refine mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp (mem_filter.mp hl).1).1,
      hd,Nat.sub_ne_zero_of_lt hlt⟩,fun h ↦ ?_⟩
    have hz := (mem_filter.mp (mem_filter.mp h).1).2
    omega
  have h : Y N p ≤ ∑ q ∈ rest N p, V04.size N q :=
    sum_le_sum_of_subset_of_nonneg ho fun q _ _ ↦ div_nonneg (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg N)
  rw [rest,sum_sdiff_eq_sub hs] at h
  linarith only [h,BG02.sum_size (above hn) (Nat.sub_le N p)]

private theorem margin (hp : p ∈ V20.survivors N) :
    Y N p ≤ 0.1345 * (sides N p).card - 0.015 * countAt N p 1 +
      0.00825 * countAt N p 3 + 0.01725 * countAt N p 4 + 0.03225 * countAt N p 5 := by
  have h5 : (∑ q ∈ hit N p 5, V04.size N q) ≤ (countAt N p 5:ℝ) * 0.16675 := by
    rw [countAt,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq ↦ (limits (mem_union_right _ hq : q ∈ sides N p)).2.le
  have h := Article169.A76N16.margin hp
  unfold Article169.A76N16.Y at h
  rw [Y,sides,sum_union (d5 N p),card_union_of_disjoint (d5 N p),Nat.cast_add]
  change _ ≤ _ * (_ + (countAt N p 5:ℝ)) - _ + _ + _ + _
  linarith only [h,h5]

private def mass (N p : ℕ) : ℝ := (589/1500)*(sides N p).card - Y N p
private def revenue (N p : ℕ) := ∑ r ∈ start N p, mass N p / (0.178 + V04.size N r)

private theorem actual (N p r : ℕ) :
    (∑ q ∈ sides N p, (fee N r q + R70A04.price N (r,q))) =
      mass N p / (0.178 + V04.size N r) := by
  unfold mass Y
  rw [mul_comm (589/1500:ℝ),← nsmul_eq_mul,← sum_const,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun q hq ↦ ?_
  have hs : V04.size N q ≤ 0.2945 := by linarith only [(limits hq).2]
  unfold fee Base57.pay Base57.y R70A04.price R70A04.share R66A12.high
  dsimp only
  rw [max_eq_right (sub_nonneg.mpr hs),max_eq_left (sub_nonpos.mpr hs),
    max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945 / 3 - 0),← add_div]
  congr 1
  ring

private theorem bounds (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    100*(start N p).card + 120*(sides N p).card ≤ 1148 ∧
    0 ≤ Y N p ∧ 0.225*(sides N p).card ≤ mass N p := by
  have h0 := sum_le_sum (s := start N p) fun r hr ↦ (BM19.start_size hr).1
  have h1 := sum_le_sum (s := sides N p) fun q hq ↦ (limits hq).1
  have h2 := sum_le_sum (s := sides N p) fun q hq ↦ (limits hq).2.le
  simp only [sum_const,nsmul_eq_mul,ordinary] at h0 h1 h2
  have hs := sizes hn hp
  unfold mass Y at *
  have hz := Nat.cast_nonneg (α := ℝ) (sides N p).card
  have hr : 100*((start N p).card:ℝ) + 120*(sides N p).card ≤ 1149 := by
    linarith only [hs,h0,h1,hz]
  have h : 100*(start N p).card + 120*(sides N p).card ≤ 1149 := by exact_mod_cast hr
  exact ⟨by omega,by linarith only [h1,hz],by linarith only [h2,hz]⟩

/-- Net demand after charging the anchor pairs. Here j counts all five bands. -/
def demand (k j v w u z : ℕ) : ℝ :=
  ((k.choose 2):ℝ) * ((9773/16224)*((j:ℝ)-w-u-z) + (149150587/23862800000)*v +
    (2999/5094)*w + (2891/5094)*u + (2711/5094)*z) + 0.00003*k*((v.choose 2):ℝ) +
    3*(k.choose 3:ℝ) - 4*(k.choose 4:ℝ) - k*((k:ℝ)-2)

set_option maxHeartbeats 5500000 in
theorem finite {k j v w u z : ℕ} (hk : 2 ≤ k) (hb : 100*k+120*j ≤ 1148)
    (hc : v+w+u+z ≤ j) (he : ¬ (k = 5 ∧ 4 ≤ j)) :
    0.283 * demand k j v w u z ≤ (k:ℝ) *
      (589/1500*j - (0.1345*j - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z)) := by
  have hk' : k ≤ 11 := by omega
  have hu : 100 * (k:ℝ) + 120 * j ≤ 1148 := by exact_mod_cast hb
  have hv : (v:ℝ) + w + u + z ≤ j := by exact_mod_cast hc
  have h0 := Nat.cast_nonneg (α := ℝ) v
  have h3 := Nat.cast_nonneg (α := ℝ) w
  have h4 := Nat.cast_nonneg (α := ℝ) u
  have h5 := Nat.cast_nonneg (α := ℝ) z
  have hf : k = 5 → (j:ℝ) ≤ 3 := fun _ ↦ by exact_mod_cast (show j ≤ 3 by omega)
  have ht := Article169.A76N16.choose_cap (show v ≤ 11 by omega)
  interval_cases k <;> norm_num [demand,Nat.choose] at hu ⊢ <;>
    (first | linarith only [hu,hv,h0,h3,h4,h5,ht] | linarith only [hf rfl,hv,h0,h3,h4,h5,ht])

private def q4 (v w u z : ℕ) : ℚ :=
  10 * ((9773/16224)*((4:ℚ)-w-u-z) + (149150587/23862800000)*v + (2999/5094)*w + (2891/5094)*u + (2711/5094)*z) +
    0.00015*((v.choose 2):ℚ) - 5

private def y4 (v w u z : ℕ) : ℚ := 0.538 - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z

set_option maxHeartbeats 23000000 in
private theorem table4 : ∀ v w u z : Fin 5, v.val+w.val+u.val+z.val ≤ 4 →
    0 ≤ q4 v w u z ∧ q4 v w u z ≤ 25 ∧
    q4 v w u z * (1.89 - y4 v w u z) ≤ 25 * (589/1500*4 - y4 v w u z) := by
  decide +kernel

private theorem dense4 {v w u z : ℕ} {y : ℝ} (hc : v+w+u+z ≤ 4)
    (hy : y ≤ 0.1345*4 - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z) :
    0 ≤ demand 5 4 v w u z ∧ demand 5 4 v w u z * (1.89-y) ≤ 25*(589/1500*4-y) := by
  obtain ⟨ha,hb,hd⟩ := table4 ⟨v,by omega⟩ ⟨w,by omega⟩ ⟨u,by omega⟩ ⟨z,by omega⟩ hc
  have h0 : (0:ℝ) ≤ q4 v w u z := by exact_mod_cast ha
  have h1 : (q4 v w u z:ℝ) ≤ 25 := by exact_mod_cast hb
  have h2 : (q4 v w u z:ℝ) * (1.89 - y4 v w u z) ≤ 25*(589/1500*4 - y4 v w u z) := by
    have e := (Rat.cast_le (K := ℝ)).mpr hd
    push_cast at e
    exact e
  have e : demand 5 4 v w u z = (q4 v w u z:ℝ) := by
    norm_num [demand,q4,Nat.choose]
    ring
  have h3 : y ≤ (y4 v w u z:ℝ) := by
    unfold y4
    push_cast
    linarith only [hy]
  rw [e]
  exact ⟨h0,by linarith only [h2,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3)]⟩

private theorem engel (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : (start N p).card = 5) {t : ℝ} (ht : 0 ≤ t) (hw : 0 < mass N p)
    (hb : t * (1.89-Y N p) ≤ 25*mass N p) : t ≤ revenue N p := by
  have aux (r : ℕ) (hr : r ∈ start N p) :
      10*t*mass N p ≤ 25*mass N p*(mass N p / (0.178 + V04.size N r)) +
      t^2 * (0.178 + V04.size N r) := by
    have h := (BM19.start_size hr).1
    unfold ordinary at h
    have hd : 0 < 0.178 + V04.size N r := by linarith only [h]
    rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ hd]
    linarith only [sq_nonneg (5*mass N p - t*(0.178 + V04.size N r))]
  have h := sum_le_sum aux
  rw [sum_add_distrib,sum_const,← mul_sum,← mul_sum,sum_add_distrib,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,hk] at h
  push_cast at h
  unfold revenue
  apply le_of_mul_le_mul_left _ hw
  linarith only [h,mul_le_mul_of_nonneg_left hb ht,
    mul_le_mul_of_nonneg_left (sizes hn hp) (sq_nonneg t)]

private theorem cover (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : 2 ≤ (start N p).card) :
    demand (start N p).card (sides N p).card (countAt N p 1) (countAt N p 3) (countAt N p 4) (countAt N p 5) ≤
      revenue N p := by
  obtain ⟨hb,hy,hm⟩ := bounds hn hp
  have hv := Next75A15.one_le_side hp
  have hc : countAt N p 1 + countAt N p 3 + countAt N p 4 + countAt N p 5 ≤ (sides N p).card := by
    rw [js hp]; omega
  have hf := margin hp
  by_cases he : (start N p).card = 5 ∧ 4 ≤ (sides N p).card
  · obtain ⟨h5,hj⟩ := he
    rw [h5]
    have hw : 0 < mass N p := lt_of_lt_of_le (by
      have hx : (4:ℝ) ≤ (sides N p).card := by exact_mod_cast hj
      linarith only [hx]) hm
    rcases (show (sides N p).card = 4 ∨ (sides N p).card = 5 by omega) with h4|hj5
    · rw [h4] at hc hf ⊢
      push_cast at hf
      obtain ⟨h0,h1⟩ := dense4 hc hf
      refine engel hn hp h5 h0 hw ?_
      rw [mass,h4]
      push_cast
      exact h1
    · rw [hj5] at hc ⊢
      have hu := Article169.A76N16.choose_cap (show countAt N p 1 ≤ 11 by omega)
      have hx : (countAt N p 1:ℝ) ≤ 5 := by exact_mod_cast (show countAt N p 1 ≤ 5 by omega)
      refine le_trans (b := (25.9:ℝ)) ?_ (engel hn hp h5 (by norm_num) hw ?_)
      · norm_num [demand,Nat.choose]
        linarith only [hu,hx,Nat.cast_nonneg (α := ℝ) (countAt N p 3),
          Nat.cast_nonneg (α := ℝ) (countAt N p 4),Nat.cast_nonneg (α := ℝ) (countAt N p 5)]
      · rw [mass,hj5]
        push_cast
        linarith only [hy]
  · have hm0 : 0 ≤ mass N p := le_trans (by positivity) hm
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
    exact (finite hk hb hc he).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hf _) (Nat.cast_nonneg _))

local notation "pair11" => Article169.A76N16.pair11
private def bill (N p : ℕ) : ℝ := Article169.Incidence75.price N p
local notation "item" => Article169.Incidence75.item
local notation "core" => Article169.Incidence75.core

private theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    (9773/16224) * core N p + (149150587/23862800000) * item N p 1 + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) ≤
        Recovery67.extra N p + bill N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  unfold Article169.Incidence75.core Article169.Incidence75.item Article169.A76N16.pair11 bill Article169.Incidence75.price
  by_cases hk : 2 ≤ (start N p).card
  · have hr := cover hn hv hk
    rw [js hv,demand,revenue] at hr
    push_cast at hr
    simp only [← actual,sum_add_distrib] at hr
    have h := sum_le_sum (s := start N p) fun r hq ↦ sub_le_sub_left (paid hq) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [hr,hi,h,panel hv]
  · have hn1 : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
    have hz : (start N p).card = 0 := by omega
    norm_num [hz,Nat.choose]
    exact add_nonneg (Recovery67.nonnegative hn hc) (Article169.R66A12.row_nonneg _ _ _)

/-- A single charge on each of 001, 003, 004, 005 and 011. The 011 coefficient
on a singleton is 0.106, of which 0.00003 funds the unrestricted moment. -/
theorem aggregate (hn : threshold ≤ N) :
    (9773/16224) * (missed N - 1210 * (H N / 10^150)) +
      (149150587/23862800000) * (Fine66.tri N 1 0 - 1210 * (H N / 10^150)) +
      (2999/5094) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/5094) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N ≤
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
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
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
    point hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold bill at hv
  have hs' := A76N16.single_refund hn
  unfold outside at hs'
  linarith only [hw,h1,h3,h04,h05,ht,h4,hp,hv,Article169.A76N16.kept11 hn,hs']


open Filter Real Duo55 GoldbachBelowTwo.Sieve
open Base60 (other)
open private Article169.BQ14.mainSum Article169.BQ14.rows Article169.BQ14.pack
  Article169.BQ14.unique Article169.BQ14.apart Article169.BQ14.missed_eq
  Article169.BQ14.transpose Article169.BQ14.side_sub Article169.BQ14.first
  Article169.BQ14.moment from Route60.Q14
open private Article169.R70A16.cover Article169.R70A16.rectangle
  Article169.R70A16.num10 Article169.R70A16.num20 from R70A16
open private Article169.R71A12.family Article169.R71A12.subset Article169.R71A12.reciprocal
  Article169.R71A12.level_range Article169.R71A12.dual from R71A12
open private Article169.Moment75.marked Article169.Moment75.subset Article169.Moment75.incl
  Article169.Moment75.reciprocal Article169.Moment75.dis Article169.Moment75.sub from Moment75
open private Article169.BG17.fits from Route57.G17
open private Article169.Next75A13.scale Article169.Next75A13.estimate
  Article169.Next75A13.sum_cost from Next75A13
open private Article169.R66A14.X from R66A14
attribute [local irreducible] Mertens52.eps

private theorem upper1 (hn : threshold ≤ N) (he : Even N) :
    2 * Article169.BQ14.mainSum N (J12a.band N 1) (J12a.band N 0) ≤
      (T09.X N * Q11.density (small N ordinary)) * 0.0072083525201592 := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine (Article169.R70A16.rectangle hn he (Article169.R70A16.cover hn (by decide : 1 < 3))
    (Article169.R70A16.cover hn (by decide : 0 < 3)) (Article169.Moment75.dis N)).trans
    (mul_le_mul_of_nonneg_left ?_ hx)
  convert (Rat.cast_le (K:=ℝ)).mpr Article169.R70A16.num10 using 1

/-- Split the two rectangles only for the main term. -/
private theorem upper12 (hn : threshold ≤ N) (he : Even N) :
    2 * Article169.BQ14.mainSum N (other N) (J12a.band N 0) ≤
      (T09.X N * Q11.density (small N ordinary)) * 0.0143358093283841 := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hd := (Article169.BQ14.apart N).symm
  have hs : J12a.band N 2 ⊆ other N := by rw [Article169.BQ01.other_eq]; exact subset_union_right
  have h2 := hd.mono_left hs
  have hu : 2 * Article169.BQ14.mainSum N (J12a.band N 2) (J12a.band N 0) ≤
      (T09.X N * Q11.density (small N ordinary)) * 0.0071274568082249 := by
    refine (Article169.R70A16.rectangle hn he (Article169.R70A16.cover hn (by decide : 2 < 3))
      (Article169.R70A16.cover hn (by decide : 0 < 3)) h2).trans
      (mul_le_mul_of_nonneg_left ?_ hx)
    convert (Rat.cast_le (K:=ℝ)).mpr Article169.R70A16.num20 using 1
  have dis : Disjoint (J12a.band N 1) (J12a.band N 2) := by
    refine disjoint_left.mpr fun q h₁ h₂ ↦ ?_
    exact (by decide : (1:ℕ) ≠ 2) ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have hh : Article169.BQ14.mainSum N (other N) (J12a.band N 0) =
      Article169.BQ14.mainSum N (J12a.band N 1) (J12a.band N 0) +
      Article169.BQ14.mainSum N (J12a.band N 2) (J12a.band N 0) := by
    unfold Article169.BQ14.mainSum
    rw [sum_image (Article169.BQ14.unique hd),sum_image (Article169.BQ14.unique
      (Article169.Moment75.dis N)),sum_image (Article169.BQ14.unique h2)]
    simp only [Article169.BQ14.rows,sum_product]
    rw [Article169.BQ01.other_eq,sum_union dis]
  linarith only [upper1 hn he,hu,hh]

open private Article169.R66A01.constant_lower from R66A01

private theorem chord {s : ℝ} (hl : 2 ≤ s) (hu : s ≤ 2.5374) :
    0.80032132105 * s - 1.60064264210 ≤ log (s-1) := by
  have he : 0.430092677932270 ≤ log (1.5374:ℝ) := by
    let x := (0.5374:ℝ) / 2.5374
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 9
    rw [show (1+x)/(1-x) = 1.5374 by norm_num [x]] at h
    norm_num [x,sum_range_succ] at h
    linarith only [h]
  let a := (s-2)/0.5374
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have hb : 0 ≤ 1-a := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 0.5374)).mpr (by linarith only [hu])
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1.5374:ℝ) ∈ Set.Ioi 0 by norm_num) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    ha hb (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,add_zero] at h
  rw [show a * 1.5374 + (1-a) * 1 = s-1 by unfold a; ring] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he ha).trans h)
  unfold a
  exact le_of_eq (by ring)

private theorem dual {s : ℝ} (hs : 0 < s) (hu : s ≤ 2.5374) :
    2.8508603840881087770 ≤ buchstabf cBuchstab s - 25000 * Mertens52.eps +
      1.60064264210 * (buchstabF cBuchstab s + 25000 * Mertens52.eps) := by
  have hp : 0 ≤ 25000 * Mertens52.eps := by rw [S12.preGen_error]; positivity
  rw [buchstabF_on_zero_three _ hs (by linarith only [hu])]
  suffices h : 2.8508603840881087770 ≤ buchstabf cBuchstab s + 1.60064264210 * (cBuchstab / s) by
    linarith only [h,hp]
  have hK : (2.8508603840881087770 : ℝ) ≤ 0.80032132105 * 3.56214474 := by norm_num
  by_cases hl : 2 ≤ s
  · rw [buchstabf_eq_on_2_4 _ hl (by linarith only [hu]),← mul_div_assoc,← add_div,
      le_div_iff₀ hs]
    have hKs := mul_le_mul_of_nonneg_right hK hs.le
    linarith only [mul_le_mul_of_nonneg_left (chord hl hu) cBuchstab_pos.le,
      mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower hs.le,hKs]
  · rw [buchstabf_le_two _ (le_of_not_ge hl),zero_add,← mul_div_assoc,le_div_iff₀ hs]
    have hsprime : s < 2 := lt_of_not_ge hl
    have hlt := mul_lt_mul_of_pos_left hsprime (by norm_num : (0:ℝ) < 2.8508603840881087770)
    have hc := mul_le_mul_of_nonneg_left Article169.R66A01.constant_lower
      (by norm_num : (0:ℝ) ≤ 1.60064264210)
    have hK2 : (2.8508603840881087770 : ℝ) * 2 ≤ 1.60064264210 * 3.56214474 := by norm_num
    linarith only [hlt,hc,hK2]

private theorem prices12 (hn : threshold ≤ N) (he : Even N) :
    0.01237314493096137 * (H N + 0.99999999999 * (H N / log N)) ≤ ∑ t ∈ Article169.R71A12.family N, Dual69.lowerPrice N t := by
  have hprice : 2.8508603840881087770 * (T09.X N * Q11.density (small N ordinary)) *
      (∑ t ∈ Article169.R71A12.family N, 1 / ((modulus t).totient : ℝ)) ≤
      (∑ t ∈ Article169.R71A12.family N, Dual69.lowerPrice N t) + 1.60064264210 * ∑ t ∈ Article169.R71A12.family N, BG17.main N t := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun t ht ↦ ?_
    have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
    have hf : 2.8508603840881087770 ≤ Kernel53.factor false N ordinary (BE07.radius N t) +
        1.60064264210 * Kernel53.factor true N ordinary (BE07.radius N t) := by
      obtain ⟨hl,hu⟩ := Article169.R71A12.level_range hn ht
      simp only [Kernel53.factor,Bool.false_eq_true,ite_false,ite_true]
      exact dual hl hu
    have h := mul_le_mul_of_nonneg_left hf hc
    unfold Dual69.lowerPrice BG17.main Ideal53.price
    convert h using 1 <;> ring
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_left (Article169.R71A12.reciprocal hn)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2.8508603840881087770) hx)
  have hu := upper12 hn he
  change 2 * (∑ t ∈ Article169.R71A12.family N, BG17.main N t) ≤ _ at hu
  have hp := P13.hpos (above hn)
  linarith only [h,hprice,hu,R66A01.base_lower hn he,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem mixed12 (hn : threshold ≤ N) (he : Even N) :
    0.01237314493096137 * (H N + 0.99999999999 * (H N / log N)) - 3 * totalErr N ≤ missed N := by
  have herr : (∑ t ∈ Article169.R71A12.family N, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_
      (fun _ ht ↦ BG17.support hn (Article169.R71A12.subset N ht)) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    intro t ht
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (Article169.R71A12.subset N ht)
    exact ⟨l,hl⟩
  rw [Article169.BQ14.missed_eq hn,Article169.BQ14.transpose (Article169.BQ14.side_sub N)
    (Article169.BQ14.first N) (Article169.BQ14.apart N).symm]
  refine le_trans (sub_le_sub (prices12 hn he) herr) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem prices1 (hn : threshold ≤ N) (he : Even N) :
    0.00936701239089479 * (H N + 0.99999999999 * (H N / log N)) ≤ ∑ t ∈ Article169.Moment75.marked N, Dual69.lowerPrice N t := by
  have hprice : 2.8508603840881087770 * (T09.X N * Q11.density (small N ordinary)) *
      (∑ t ∈ Article169.Moment75.marked N, 1 / ((modulus t).totient : ℝ)) ≤
      (∑ t ∈ Article169.Moment75.marked N, Dual69.lowerPrice N t) + 1.60064264210 * ∑ t ∈ Article169.Moment75.marked N, BG17.main N t := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun t ht ↦ ?_
    have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
    have hf : 2.8508603840881087770 ≤ Kernel53.factor false N ordinary (BE07.radius N t) +
        1.60064264210 * Kernel53.factor true N ordinary (BE07.radius N t) := by
      obtain ⟨hl,hu⟩ := Article169.R71A12.level_range hn (Article169.Moment75.incl N ht)
      simp only [Kernel53.factor,Bool.false_eq_true,ite_false,ite_true]
      exact dual hl hu
    have h := mul_le_mul_of_nonneg_left hf hc
    unfold Dual69.lowerPrice BG17.main Ideal53.price
    convert h using 1 <;> ring
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_left (Article169.Moment75.reciprocal hn)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2.8508603840881087770) hx)
  have hu := upper1 hn he
  change 2 * (∑ t ∈ Article169.Moment75.marked N, BG17.main N t) ≤ _ at hu
  have hp := P13.hpos (above hn)
  linarith only [h,hprice,hu,R66A01.base_lower hn he,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem mixed1 (hn : threshold ≤ N) (he : Even N) :
    0.00936701239089479 * (H N + 0.99999999999 * (H N / log N)) - 3 * totalErr N ≤ Fine66.tri N 1 0 := by
  have herr : (∑ t ∈ Article169.Moment75.marked N, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_
      (fun _ ht ↦ BG17.support hn (Article169.Moment75.subset N ht)) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    intro t ht
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (Article169.Moment75.subset N ht)
    exact ⟨l,hl⟩
  change _ ≤ Article169.BQ14.moment N (J12a.band N 1) (J12a.band N 0)
  rw [Article169.BQ14.transpose ((Article169.Moment75.sub N).trans (Article169.BQ14.side_sub N))
    (Article169.BQ14.first N) (Article169.Moment75.dis N)]
  refine le_trans (sub_le_sub (prices1 hn he) herr) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _


theorem mixed3 (hn : threshold ≤ N) (he : Even N) :
    0.00033337898605950 * (H N + 0.99999999999 * (H N / log N)) - 3 * totalErr N ≤
      Side75A13.missed003 N := by
  have h := Article169.Next75A13.estimate hn he
  unfold Article169.Next75A13.scale Article169.R66A14.X at h
  have hp := P13.hpos (above hn)
  linarith only [h,Article169.Next75A13.sum_cost hn he,R66A01.base_lower hn he,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.60626295705926330 * H N + 0.61375823879480864 * (H N / Real.log N) +
      3 * Base58.triples N - (3592432402273/119878800000) * totalErr N -
      Reduction74.cost N + Rank75.credit N + 0.10597 * Next75A15.singlePairs N <
      ((Band59.short N).card:ℝ) := by
  have ha := A76N04.short_raw hn he
  unfold Finish67.charge at ha
  unfold Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ha,aggregate hn,mixed12 hn he,mixed1 hn he,
    mixed3 hn he,A76N13.joint45 hn he,Next75A19.mixed_lower_log hn he,
    QuarticEnvelope74.bound hn he,Rank75.priced hn he,P13.hpos (above hn),hq]

theorem floor_count (hn : threshold ≤ N) (he : Even N) :
    0.62876252879543330 * H N + 0.63625781053075364 * (H N / Real.log N) -
      (3592432402273/119878800000 + 9) * totalErr N -
      Reduction74.cost N + Rank75.credit N + 0.10597 * Next75A15.singlePairs N <
      (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [before hn he,R71A13.triples_with_log_finer hn he,hq]



/-- The closed endpoint tests for the linear payment model. They do not
assert the existence of primes at an endpoint. The 011 rate is preserved. -/
def Endpoints (a f c d e g t r : ℝ) : Prop :=
  0.00003 ≤ g ∧ t ≤ 3 ∧ 4*t-r ≤ 8 ∧
  40*a + 10*t - 5*r ≤ 15 + 20*(589/1500-0.1345)/0.2704 ∧
  40*(a+f) + 30*g + 10*t - 5*r ≤ 15 + 20*(589/1500-0.1195)/0.2824 ∧
  6*c + 4*t-r ≤ 8 + 4*(589/1500-0.14275)/0.283 ∧
  6*d + 4*t-r ≤ 8 + 4*(589/1500-0.15175)/0.283 ∧
  6*e + 4*t-r ≤ 8 + 4*(589/1500-0.16675)/0.283

def objective (a f c d e g t r : ℝ) : ℝ :=
  0.01237314493096137*a + 0.00936701239089479*f + 0.00033337898605950*c +
  0.000028823651*d + 0.00000000000000069961*e + 0.002009511266547*g +
  0.00749985724539*t - 0.0018127252336441469372391*r

/-- Exact optimality for these endpoint constraints and moment weights. -/
theorem optimal :
    Endpoints (9773/16224) (149150587/23862800000) (2999/5094) (2891/5094)
      (2711/5094) 0.00003 3 4 ∧
    ∀ a f c d e g t r : ℝ, Endpoints a f c d e g t r →
      objective a f c d e g t r ≤ objective (9773/16224) (149150587/23862800000)
        (2999/5094) (2891/5094) (2711/5094) 0.00003 3 4 := by
  constructor
  · norm_num [Endpoints]
  · intro a f c d e g t r h
    obtain ⟨hg,ht,hr,h2,h1,h3,h4,h5⟩ := h
    unfold objective
    linarith only [hg,ht,hr,h2,h1,h3,h4,h5]

#print axioms optimal
#print axioms finite
#print axioms aggregate
#print axioms before
#print axioms floor_count
end Article169.B76N16
