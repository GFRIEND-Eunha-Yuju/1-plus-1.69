import Rank75
import Next75A19
import Next75A15

/-! Four side bands priced with the same anchor denominator. For five
anchors, sum over these anchors before relaxing the denominator. The
singleton 011 payment is the residual after the collision refund. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.A76N16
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

private def hit (N p i : ℕ) := (J12a.band N i).filter fun q ↦ q ∣ N-p
private def sides (N p : ℕ) := off N p ∪ (hit N p 3 ∪ hit N p 4)
private def Y (N p : ℕ) := ∑ q ∈ sides N p, V04.size N q

private theorem d34 (N p : ℕ) : Disjoint (hit N p 3) (hit N p 4) := by
  refine disjoint_left.mpr fun q h h' ↦ ?_
  have a := (mem_filter.mp (mem_filter.mp h).1).2
  have b' := (mem_filter.mp (mem_filter.mp h').1).2
  omega

private theorem d12 (N p : ℕ) : Disjoint (off N p) (hit N p 3 ∪ hit N p 4) := by
  refine disjoint_left.mpr fun q h h' ↦ ?_
  have a := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2
  rcases mem_union.mp h' with h'|h' <;>
    have c := (mem_filter.mp (mem_filter.mp h').1).2 <;> omega

private theorem js (hp : p ∈ V20.survivors N) :
    (sides N p).card = b N p + countAt N p 3 + countAt N p 4 := by
  rw [sides,card_union_of_disjoint (d12 N p),card_union_of_disjoint (d34 N p),
    BQ01.card hp,add_assoc]
  rfl

private theorem data (hs : s ∈ sides N p) : s ∈ G19.late N ∧ s ∣ N-p ∧
    1 ≤ Tables.level N s ∧ Tables.level N s < 5 := by
  rcases mem_union.mp hs with h|h
  · obtain ⟨ho,hd⟩ := mem_filter.mp h
    obtain ⟨he,hz⟩ := mem_sdiff.mp ho
    obtain ⟨hl,hi⟩ := mem_filter.mp he
    exact ⟨hl,hd,Nat.one_le_iff_ne_zero.mpr (fun e ↦ hz (mem_filter.mpr ⟨hl,e⟩)),by omega⟩
  rcases mem_union.mp h with h|h <;> obtain ⟨ha,hd⟩ := mem_filter.mp h <;>
    obtain ⟨hl,hi⟩ := mem_filter.mp ha <;> exact ⟨hl,hd,by omega,by omega⟩

private theorem limits (hs : s ∈ sides N p) :
    0.105 ≤ V04.size N s ∧ V04.size N s < 0.15175 := by
  obtain ⟨_,_,hj,hi⟩ := data hs
  have h1 := (V18.le_level_iff (N := N) (q := s) (j := 1) (by decide) (by decide)).mp hj
  have h5 := lt_of_not_ge (fun h ↦ hi.not_ge
    ((V18.le_level_iff (N := N) (q := s) (j := 5) (by decide) (by decide)).mpr h))
  change (((21/200:ℚ):ℝ)) ≤ V04.size N s at h1
  change V04.size N s < ((607/4000:ℚ):ℝ) at h5
  norm_num at h1 h5
  exact ⟨by linarith only [h1],by linarith only [h5]⟩

private theorem partner (hp : p ∈ V20.survivors N) (hs : s ∈ sides N p) :
    s ∈ V04.band N shifted (0.311545 + 0.089) ∧ V04.size N s < 0.2945 := by
  obtain ⟨hl,hd,_⟩ := data hs
  obtain ⟨h1,h3⟩ := limits hs
  obtain ⟨hm,ha⟩ := mem_filter.mp hp
  have hpp := (mem_filter.mp (mem_filter.mp hm).1).2
  have hN : s < N := (Nat.le_of_dvd (zero_lt_one.trans ha.1) hd).trans_lt
    (Nat.sub_lt (zero_lt_one.trans (ha.1.trans_le (Nat.sub_le N p))) hpp.pos)
  refine ⟨V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hN,(F18.mem_late.mp (mem_filter.mp hl).1).1⟩,
    (mem_filter.mp hl).2,?_,?_⟩,?_⟩
  · unfold shifted
    linarith only [h1]
  · linarith only [h3]
  · linarith only [h3]

private theorem pair (hp : p ∈ V20.survivors N) (hr : r ∈ start N p)
    (hs : s ∈ sides N p) :
    (r,s) ∈ R66A12.panel N (R70A04.price N) ∧ modulus {r,s} ∣ N-p ∧
      (589/1698:ℝ) ≤ R70A04.price N (r,s) := by
  obtain ⟨hb,hu⟩ := partner hp hs
  obtain ⟨h0,hd⟩ := mem_filter.mp hr
  have hne : r ≠ s := by
    rintro rfl
    have hi := (data hs).2.2.1
    have hz := (mem_filter.mp h0).2
    omega
  have hpr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp h0).1).1).1
  have hps := (mem_filter.mp (V04.mem_band.mp hb).1).2
  have h := BM19.band_size h0
  unfold ordinary at h
  have hpos : 0 < 0.178 + V04.size N r := by linarith only [h.1]
  have hf : (589/1698:ℝ) ≤ R70A04.price N (r,s) := by
    unfold R70A04.price R70A04.share R66A12.high
    dsimp only
    rw [max_eq_left (sub_nonpos.mpr hu.le),le_div_iff₀ hpos]
    exact le_max_of_le_right (by linarith only [h.2])
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h0,hb⟩,hne⟩,
    lt_of_lt_of_le (by norm_num) hf⟩,?_,hf⟩
  rw [modulus,prod_pair hne]
  exact ((Nat.coprime_primes hpr hps).mpr hne).mul_dvd_of_dvd_of_dvd hd (data hs).2.1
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
  refine le_trans (b := ∑ i ∈ range 5, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 5 ≤ 16)) (fun i _ _ ↦ pos i))
  have hd : Disjoint (J12a.band N 1) (J12a.band N 2) :=
    disjoint_left.mpr fun _ hx hy ↦ (by decide : (1 : ℕ) ≠ 2)
      ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [sides,sum_union (d12 N p),sum_union (d34 N p),hit,hit,Base60.off,Article169.BQ01.other_eq,filter_union,sum_union (disjoint_filter_filter hd)]
  simp only [sum_range_succ,sum_range_zero,zero_add,h0]
  linarith only [side 1 (by decide),side 2 (by decide),side 3 (by decide),side 4 (by decide)]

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
      0.00825 * countAt N p 3 + 0.01725 * countAt N p 4 := by
  have h3 : (∑ q ∈ hit N p 3, V04.size N q) ≤ (countAt N p 3:ℝ) * 0.14275 := by
    rw [countAt,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq ↦ ?_
    have hv := (mem_filter.mp (mem_filter.mp hq).1).2
    have ha := lt_of_not_ge (fun h ↦ (show Tables.level N q < 4 by omega).not_ge
      ((V18.le_level_iff (N := N) (q := q) (j := 4) (by decide) (by decide)).mpr h))
    change V04.size N q < ((571/4000:ℚ):ℝ) at ha
    norm_num at ha
    linarith only [ha]
  have h4 : (∑ q ∈ hit N p 4, V04.size N q) ≤ (countAt N p 4:ℝ) * 0.15175 := by
    rw [countAt,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq ↦ (limits (mem_union_right _ (mem_union_right _ hq) :
      q ∈ sides N p)).2.le
  rw [js hp,Y,sides,sum_union (d12 N p),sum_union (d34 N p)]
  push_cast
  linarith only [h3,h4,Article169.Incidence75.margin hp]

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
    0 ≤ Y N p ∧ 0.24*(sides N p).card ≤ mass N p := by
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

/-- Net demand after charging the anchor pairs. Here j counts all four bands. -/
def demand (k j v w u : ℕ) : ℝ :=
  ((k.choose 2):ℝ) * ((9773/16224)*((j:ℝ)-w-u) + 0.00625*v +
    (2999/5094)*w + (2891/5094)*u) + 0.00003*k*((v.choose 2):ℝ) +
    3*(k.choose 3:ℝ) - 4*(k.choose 4:ℝ) - k*((k:ℝ)-2)

private theorem choose_cap {v : ℕ} (hv : v ≤ 11) : (v.choose 2:ℝ) ≤ 5*v := by
  interval_cases v <;> norm_num [Nat.choose]

set_option maxHeartbeats 5500000 in
theorem finite {k j v w u : ℕ} (hk : 2 ≤ k) (hb : 100*k+120*j ≤ 1148)
    (hc : v+w+u ≤ j) (he : ¬ (k = 5 ∧ 4 ≤ j)) :
    0.283 * demand k j v w u ≤ (k:ℝ) *
      (589/1500*j - (0.1345*j - 0.015*v + 0.00825*w + 0.01725*u)) := by
  have hk' : k ≤ 11 := by omega
  have hu : 100 * (k:ℝ) + 120 * j ≤ 1148 := by exact_mod_cast hb
  have hv : (v:ℝ) + w + u ≤ j := by exact_mod_cast hc
  have h0 := Nat.cast_nonneg (α := ℝ) v
  have h3 := Nat.cast_nonneg (α := ℝ) w
  have h4 := Nat.cast_nonneg (α := ℝ) u
  have hf : k = 5 → (j:ℝ) ≤ 3 := fun _ ↦ by exact_mod_cast (show j ≤ 3 by omega)
  have ht := choose_cap (show v ≤ 11 by omega)
  interval_cases k <;> norm_num [demand,Nat.choose] at hu ⊢ <;>
    (first | linarith only [hu,hv,h0,h3,h4,ht] | linarith only [hf rfl,hv,h0,h3,h4,ht])

private def q4 (v w u : ℕ) : ℚ :=
  10 * ((9773/16224)*((4:ℚ)-w-u) + 0.00625*v + (2999/5094)*w + (2891/5094)*u) +
    0.00015*((v.choose 2):ℚ) - 5

private def y4 (v w u : ℕ) : ℚ := 0.538 - 0.015*v + 0.00825*w + 0.01725*u

set_option maxHeartbeats 6000000 in
private theorem table4 : ∀ v w u : Fin 5, v.val+w.val+u.val ≤ 4 →
    0 ≤ q4 v w u ∧ q4 v w u ≤ 25 ∧
    q4 v w u * (1.89 - y4 v w u) ≤ 25 * (589/1500*4 - y4 v w u) := by
  decide +kernel

private theorem dense4 {v w u : ℕ} {y : ℝ} (hc : v+w+u ≤ 4)
    (hy : y ≤ 0.1345*4 - 0.015*v + 0.00825*w + 0.01725*u) :
    0 ≤ demand 5 4 v w u ∧ demand 5 4 v w u * (1.89-y) ≤ 25*(589/1500*4-y) := by
  obtain ⟨ha,hb,hd⟩ := table4 ⟨v,by omega⟩ ⟨w,by omega⟩ ⟨u,by omega⟩ hc
  have h0 : (0:ℝ) ≤ q4 v w u := by exact_mod_cast ha
  have h1 : (q4 v w u:ℝ) ≤ 25 := by exact_mod_cast hb
  have h2 : (q4 v w u:ℝ) * (1.89 - y4 v w u) ≤ 25*(589/1500*4 - y4 v w u) := by
    have e := (Rat.cast_le (K := ℝ)).mpr hd
    push_cast at e
    exact e
  have e : demand 5 4 v w u = (q4 v w u:ℝ) := by
    norm_num [demand,q4,Nat.choose]
    ring
  have h3 : y ≤ (y4 v w u:ℝ) := by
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
    demand (start N p).card (sides N p).card (countAt N p 1) (countAt N p 3) (countAt N p 4) ≤
      revenue N p := by
  obtain ⟨hb,hy,hm⟩ := bounds hn hp
  have hv := Next75A15.one_le_side hp
  have hc : countAt N p 1 + countAt N p 3 + countAt N p 4 ≤ (sides N p).card := by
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
      have hu := choose_cap (show countAt N p 1 ≤ 11 by omega)
      have hx : (countAt N p 1:ℝ) ≤ 5 := by exact_mod_cast (show countAt N p 1 ≤ 5 by omega)
      refine le_trans (b := (25.9:ℝ)) ?_ (engel hn hp h5 (by norm_num) hw ?_)
      · norm_num [demand,Nat.choose]
        linarith only [hu,hx,Nat.cast_nonneg (α := ℝ) (countAt N p 3),
          Nat.cast_nonneg (α := ℝ) (countAt N p 4)]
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

private def pair11 (N p : ℕ) : ℝ := (start N p).card * ((countAt N p 1).choose 2:ℝ)
private def bill (N p : ℕ) : ℝ := Article169.Incidence75.price N p
local notation "item" => Article169.Incidence75.item
local notation "core" => Article169.Incidence75.core

private theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    (9773/16224) * core N p + 0.00625 * item N p 1 + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + 0.00003 * pair11 N p +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) ≤
        Recovery67.extra N p + bill N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  unfold Article169.Incidence75.core Article169.Incidence75.item pair11 bill Article169.Incidence75.price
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

private theorem kept11 (hn : threshold ≤ N) :
    Fine66.tri N 0 1 - 1210 * (H N / 10^150) ≤
      (∑ p ∈ Base57.clean N \ single N, pair11 N p) + Next75A15.singlePairs N := by
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have he : (∑ p ∈ V20.survivors N \ Base57.clean N, pair11 N p) ≤
      ((V20.survivors N \ Base57.clean N).card:ℝ) * 605 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    have hv := (mem_sdiff.mp hp).1
    have hl := Article169.R70A15.budget hv
    have ht := Nat.choose_le_choose 2 (Article169.Incidence75.cap hv 1 (by decide))
    unfold pair11
    exact_mod_cast (show (start N p).card * (countAt N p 1).choose 2 ≤ 605 from
      Nat.mul_le_mul (show (start N p).card ≤ 11 by omega) ht)
  have hs : (∑ p ∈ single N, pair11 N p) = Next75A15.singlePairs N := by
    refine sum_congr rfl fun p hp ↦ ?_
    simp only [pair11,(mem_filter.mp hp).2,Nat.cast_one,one_mul]
  rw [← hs,sum_sdiff (show single N ⊆ Base57.clean N from filter_subset _ _)]
  rw [sum_sdiff_eq_sub sub] at he
  change (∑ p ∈ V20.survivors N, pair11 N p) - _ ≤ _
  linarith only [he,BN09.exceptional_card hn]

open Side75A15 (collisions positive_at_most_one)
open private Article169.Side75A15.sub Article169.Side75A15.clean Article169.Side75A15.pos
  from Side75A15

private theorem singleton_fee {j v : ℕ} (hj : 2 ≤ j) (hv : v ≤ j) (hu : j ≤ 8) :
    0.13074 + 0.106*(v.choose 2:ℝ) ≤ (160/283)*(j:ℝ) + (15/283)*v - 1 := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hv' : (v:ℝ) ≤ j := by exact_mod_cast hv
  have hv8 : v ≤ 8 := by omega
  interval_cases v <;> norm_num [Nat.choose] <;> push_cast at hv' <;> linarith only [hj',hv']

/-- Only the unused part of singleton spill is spent. The full old
collision rebate is retained and the unused panel is untouched. -/
theorem single_refund (hn : threshold ≤ N) :
    outside N + (0.13074 * ((collisions N).card:ℝ) + 0.106 * Next75A15.singlePairs N)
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
  have hc : 0.13074 * ((collisions N).card:ℝ) + 0.106 * Next75A15.singlePairs N ≤
      ∑ p ∈ collisions N, Recovery67.extra N p := by
    rw [he,mul_comm (0.13074:ℝ),← nsmul_eq_mul,← sum_const,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨h,hb⟩ := mem_filter.mp hp
    have hv := (mem_inter.mp (mem_filter.mp h).1).1
    have hk := (mem_filter.mp h).2
    have hu := sum_le_sum (s := start N p) fun r hr ↦
      sub_le_sub_left (Article169.Incidence75.paid_rows hv hr) (1:ℝ)
    rw [← R66A11.net,sum_const,nsmul_eq_mul,hk] at hu
    have ht := singleton_fee hb (Next75A15.one_le_side hv) (BQ04.side_cap hv hk)
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack,hk]
    norm_num [Nat.choose] at hu ⊢
    linarith only [hu,hi,ht,Nat.cast_nonneg (α := ℝ) (countAt N p 3),
      Nat.cast_nonneg (α := ℝ) (countAt N p 4)]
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

/-- A single charge on each of 001, 003, 004 and 011. The 011 coefficient
on a singleton is 0.106, of which 0.00003 funds the unrestricted moment. -/
theorem aggregate (hn : threshold ≤ N) :
    (9773/16224) * (missed N - 1210 * (H N / 10^150)) +
      0.00625 * (Fine66.tri N 1 0 - 1210 * (H N / 10^150)) +
      (2999/5094) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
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
  have hs' := single_refund hn
  unfold outside at hs'
  linarith only [hw,h1,h3,h04,ht,h4,hp,hv,kept11 hn,hs']

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.6061143218738124 * H N + 0.6059543107430979 * (H N / Real.log N) +
      3 * Base58.triples N - (429972418829/14348100000) * totalErr N -
      Reduction74.cost N + Rank75.credit N + 0.10597 * Next75A15.singlePairs N <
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
      Reduction74.cost N + Rank75.credit N + 0.10597 * Next75A15.singlePairs N <
      (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [before hn he,R71A13.triples_with_log_finer hn he,hq]


/-- Compare with Rank75.floor_count, including the increased error
coefficient. The gain is measured with the old costs and credits intact. -/
theorem improved (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (0.6284429378743807 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 9) * totalErr N - Reduction74.cost N + Rank75.credit N) +
      0.0001709557356016 * H N + 0.10597 * Next75A15.singlePairs N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [floor_count hn he, Band55.small_error hn hb,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

open Filter
theorem eventual_floor : ∀ᶠ N : ℕ in atTop, Even N →
    0.6286138936099823 * H N - Reduction74.cost N + Rank75.credit N +
    0.10597 * Next75A15.singlePairs N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  linarith only [floor_count hn he, Band55.small_error hn hb,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

/-- The remaining cost estimate is not supplied by the moment inequalities. -/
def Remaining (N : ℕ) : Prop :=
  Reduction74.cost N - Rank75.credit N - 0.10597 * Next75A15.singlePairs N +
    (429972418829/14348100000 + 9) * totalErr N ≤
    0.6286104543519824 * H N + 0.6284538824790428 * (H N / Real.log N)

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 := by
  intro N he hn
  have hr := h N he hn
  unfold Remaining at hr
  linarith only [floor_count hn he,hr]

#print axioms finite
#print axioms single_refund
#print axioms aggregate
#print axioms before
#print axioms floor_count
#print axioms improved
#print axioms eventual_floor
#print axioms printed
end Article169.A76N16
