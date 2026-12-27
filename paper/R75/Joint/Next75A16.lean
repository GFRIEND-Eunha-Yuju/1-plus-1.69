import Side75A16
import Side75A14
import Side75A04

/-! Quantitative use of the remaining exponent in the two critical rows.
On a common anchor/side pair, combine the actual two payments before
taking the tangent in the anchor exponent. All side marks stay pooled. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 580000
open scoped Classical
namespace Article169.Next75A16
open Finset Sift Anchor57 Base59 Charge55 R70A15
open Base60 (b missed off)
open private Article169.R70A15.budget from R70A15
open private Article169.Refund74.pair Article169.Refund74.incidence from Refund74
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
open private Article169.R66A11.spent Article169.R66A11.term_nonneg from R66A11
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.Side75A16.paid_rows from Side75A16
variable {N p r q : ℕ}

private def fee (N r q : ℕ) := Base57.pay N q / (0.178 + V04.size N r)

private theorem paid (hr : r ∈ start N p) :
    ((start N p).card : ℝ) - 1 + (∑ q ∈ off N p, fee N r q) ≤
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
  refine le_trans (b := ∑ i ∈ range 3, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 3 ≤ 16)) (fun i _ _ ↦ pos i))
  have hd : Disjoint (J12a.band N 1) (J12a.band N 2) :=
    disjoint_left.mpr fun _ hx hy ↦ (by decide : (1 : ℕ) ≠ 2)
      ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [Base60.off,Article169.BQ01.other_eq,filter_union,sum_union (disjoint_filter_filter hd)]
  simp only [sum_range_succ,sum_range_zero,zero_add,h0]
  linarith only [side 1 (by decide),side 2 (by decide)]

private theorem panel (hp : p ∈ V20.survivors N) :
    (∑ r ∈ start N p, ∑ q ∈ off N p, R70A04.price N (r,q)) ≤
      Article169.R66A12.row N p (R70A04.price N) := by
  let t := start N p ×ˢ off N p
  have ht (x : ℕ × ℕ) (hx : x ∈ t) :=
    Article169.Refund74.pair hp (mem_product.mp hx).1 (mem_product.mp hx).2
  have hs : t ⊆ R66A12.panel N (R70A04.price N) := fun x hx ↦ (ht x hx).1
  have he : (∑ r ∈ start N p, ∑ q ∈ off N p, R70A04.price N (r,q)) =
      ∑ x ∈ t, R70A04.price N x := by rw [show t = start N p ×ˢ off N p from rfl, sum_product]
  rw [he, Article169.R66A12.row]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ hx _ ↦ ite_nonneg (mem_filter.mp hx).2.le le_rfl))
  refine sum_le_sum fun x hx ↦ ?_
  rw [ite_eq_left (ht x hx).2.1]

/-- Budget of the two disjoint sets of actual prime factors. -/
theorem sizes (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (∑ r ∈ start N p, V04.size N r) + (∑ q ∈ off N p, V04.size N q) ≤ 1 := by
  have hlt : p < N := by have h := (mem_filter.mp hp).2.1; omega
  have hs := BM19.start_subset hlt
  have ho := BQ03.off_subset_rest hp
  have h : (∑ q ∈ off N p, V04.size N q) ≤ ∑ q ∈ rest N p, V04.size N q :=
    sum_le_sum_of_subset_of_nonneg ho fun q _ _ ↦
      div_nonneg (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg N)
  rw [rest,sum_sdiff_eq_sub hs] at h
  linarith only [h,BG02.sum_size (above hn) (Nat.sub_le N p)]

/-- The tangency point solves 5x + 4(0.1345) = 1.
The side slope is valid because 0.283 * 4840625 / 1370928 < 1. -/
theorem tangent {x y : ℝ} (hx : 0 < 0.178 + x) (hu : x ≤ 0.105) (hy : y ≤ 0.1345) :
    7745/8112 + (4840625/1370928) * (0.0924 - x + (0.1345 - y)) ≤
      (589/1500 - y) / (0.178 + x) := by
  rw [le_div_iff₀ hx]
  have h : 0 ≤ 1 - (4840625/1370928) * (0.178 + x) := by linarith only [hu]
  linarith only [sq_nonneg (x-0.0924),mul_nonneg (sub_nonneg.mpr hy) h]

private theorem pair_tangent (hr : r ∈ start N p) (hq : q ∈ off N p) :
    7745/8112 + (4840625/1370928) * (0.0924 - V04.size N r + (0.1345 - V04.size N q)) ≤
      fee N r q + R70A04.price N (r,q) := by
  obtain ⟨hl,hu⟩ := BM19.start_size hr
  unfold ordinary at hl
  have hy := BQ03.off_size hq
  have hs : V04.size N q ≤ 0.2945 := by linarith only [hy]
  refine (tangent (by linarith only [hl]) hu.le hy.le).trans_eq ?_
  unfold fee Base57.pay Base57.y R70A04.price R70A04.share R66A12.high
  dsimp only
  rw [max_eq_right (sub_nonneg.mpr hs),max_eq_left (sub_nonpos.mpr hs),
    max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945 / 3 - 0),← add_div]
  congr 1
  ring

private def receipts (N p : ℕ) :=
  ∑ r ∈ start N p, ∑ q ∈ off N p, (fee N r q + R70A04.price N (r,q))

private theorem dense (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : (start N p).card = 5) (hj : 4 ≤ b N p) :
    (9773/16224) * (10 * (b N p:ℝ)) - 5 ≤ receipts N p := by
  have ht := sum_le_sum (s := start N p) fun r hr ↦
    sum_le_sum (s := off N p) fun q hq ↦ pair_tangent hr hq
  have hs := sizes hn hp
  have hy := sum_le_sum (s := off N p) fun q hq ↦ (BQ03.off_size hq).le
  have ho := (BQ01.card hp).symm
  have hb := Article169.R70A15.budget hp
  have cases' : b N p = 4 ∨ b N p = 5 := by omega
  unfold receipts
  refine le_trans ?_ ht
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    hk,ho,Nat.cast_ofNat] at hy ⊢
  rcases cases' with hj'|hj' <;> rw [hj'] at hy ⊢ <;> push_cast at hy ⊢ <;>
    linarith only [hs,hy]

/- Outside the two critical cells the uniform lower tariff suffices. -/
set_option maxHeartbeats 3000000 in
theorem finite {k j : ℕ} (hk : 2 ≤ k) (hc : 100*k + 120*j ≤ 1148)
    (hn : ¬ (k = 5 ∧ 4 ≤ j)) :
    (9773/16224) * ((k.choose 2 : ℝ) * j) + 3 * (k.choose 3 : ℝ) - 4 * (k.choose 4 : ℝ) ≤
      (k:ℝ) * ((k:ℝ) - 2 + (1549/1698) * j) := by
  have hk' : k ≤ 11 := by omega
  have hu : 100 * (k:ℝ) + 120 * j ≤ 1148 := by exact_mod_cast hc
  have hl : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hf : k = 5 → (j:ℝ) ≤ 3 := fun _ ↦ by exact_mod_cast (show j ≤ 3 by omega)
  interval_cases k <;> norm_num [Nat.choose] at hu ⊢ <;>
    (first | linarith only [hl,hu] | linarith only [hl,hf rfl])

/-- Feasibility on the entire closed rectangle subject to the logarithmic
budget, even at real endpoints that cannot be occupied by distinct primes. -/
theorem scalar (k j : ℕ) (x y : ℝ) (hk : 2 ≤ k) (hx : ordinary ≤ x)
    (hu : x ≤ 0.105) (hy : 0.105 ≤ y) (hv : y ≤ 0.1345) (hs : (k:ℝ)*x + j*y ≤ 1) :
    (9773/16224) * ((k.choose 2:ℝ) * j) + 3 * (k.choose 3:ℝ) - 4 * (k.choose 4:ℝ) ≤
      (k:ℝ) * ((k:ℝ) - 2 + (589/1500 - y)/(0.178 + x) * j) := by
  unfold ordinary at hx
  have hd : 0 < 0.178 + x := by linarith only [hx]
  have hc : 100*k + 120*j ≤ 1148 := by
    have hr : 100*(k:ℝ) + 120*j ≤ 1149 := by
      linarith only [hs,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k),
        mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg j),Nat.cast_nonneg (α := ℝ) j]
    have hn : 100*k + 120*j ≤ 1149 := by exact_mod_cast hr
    omega
  by_cases he : k = 5 ∧ 4 ≤ j
  · obtain ⟨rfl,hj⟩ := he
    have hj' : j = 4 ∨ j = 5 := by omega
    have ht := tangent hd hu hv
    rcases hj' with rfl|rfl <;> norm_num [Nat.choose] at hs ⊢ <;>
      linarith only [hs,ht,hv]
  · have hr : 1549/1698 ≤ (589/1500 - y)/(0.178 + x) :=
      (le_div_iff₀ hd).mpr (by linarith only [hu,hv])
    exact (finite hk hc he).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg j)))
      (Nat.cast_nonneg k))

/-- In the closed real-exponent relaxation, the three data rows below
give a matching dual upper bound, even if the cubic and quartic rates
are variable. This does not assert attainability by primes. -/
theorem optimal {a t c : ℝ}
    (h : ∀ (k j : ℕ) (x y : ℝ), 2 ≤ k → ordinary ≤ x → x ≤ 0.105 →
      0.105 ≤ y → y ≤ 0.1345 → (k:ℝ)*x + j*y ≤ 1 →
      a * ((k.choose 2:ℝ) * j) + t * (k.choose 3:ℝ) - c * (k.choose 4:ℝ) ≤
      (k:ℝ) * ((k:ℝ) - 2 + (589/1500 - y)/(0.178 + x) * j)) :
    Side75A16.objective a t c ≤ Side75A16.objective (9773/16224) 3 4 := by
  have u := h 3 0 0.0924 0.1345 (by decide) (by norm_num [ordinary]) (by norm_num)
    (by norm_num) le_rfl (by norm_num)
  have v := h 4 0 0.0924 0.1345 (by decide) (by norm_num [ordinary]) (by norm_num)
    (by norm_num) le_rfl (by norm_num)
  have w := h 5 4 0.0924 0.1345 (by decide) (by norm_num [ordinary]) (by norm_num)
    (by norm_num) le_rfl (by norm_num)
  norm_num [Nat.choose,Side75A16.objective] at u v w ⊢
  linarith only [u,v,w]

/-- Improvement of the principal coefficient with the other inputs fixed. -/
theorem increment :
    (0.00056812585143459:ℝ) <
    Side75A16.objective (9773/16224) 3 4 - Side75A16.objective (9443/16980) 3 4 := by
  norm_num [Side75A16.objective]

theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    (9773/16224) * (((start N p).card.choose 2:ℝ) * b N p) +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) ≤
        Recovery67.extra N p + Article169.R66A12.row N p (R70A04.price N) := by
  by_cases hk : 2 ≤ (start N p).card
  · have hv := (mem_inter.mp hp).1
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    by_cases hx : (start N p).card = 5 ∧ 4 ≤ b N p
    · have h := sum_le_sum (s := start N p) fun r hr ↦ sub_le_sub_left (paid hr) (1:ℝ)
      rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
        nsmul_eq_mul,nsmul_eq_mul,hx.1] at h
      have ht := dense hn hv hx.1 hx.2
      simp only [receipts,sum_add_distrib] at ht
      norm_num [hx.1,Nat.choose] at h ⊢
      linarith only [h,hi,ht,panel hv]
    · have h := sum_le_sum (s := start N p) fun r hr ↦
        sub_le_sub_left (Article169.Side75A16.paid_rows hv hr) (1:ℝ)
      rw [← R66A11.net,sum_const,nsmul_eq_mul] at h
      linarith only [finite hk (Article169.R70A15.budget hv) hx,hi,h,
        Article169.Refund74.incidence hv]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 3),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 4)]
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero]
    exact add_nonneg (Recovery67.nonnegative hn hp) (Article169.R66A12.row_nonneg _ _ _)

theorem mixed_panel (hn : threshold ≤ N) :
    (9773/16224) * (missed N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N ≤ outside N + Panel74.unused N := by
  let w (p : ℕ) := ((start N p).card.choose 2:ℝ) * Base60.b N p
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have he : missed N - (∑ p ∈ Base57.clean N, w p) ≤
      ((V20.survivors N \ Base57.clean N).card:ℝ) * 605 := by
    change (∑ p ∈ V20.survivors N, w p) - _ ≤ _
    rw [← sum_sdiff_eq_sub sub]
    refine le_trans (sum_le_sum (s := V20.survivors N \ Base57.clean N)
      (g := fun _ ↦ (605:ℝ)) fun p hp ↦ ?_) ?_
    · have hc := Article169.R70A15.budget (mem_sdiff.mp hp).1
      have ha := Nat.choose_le_choose 2 (show (start N p).card ≤ 11 by omega)
      unfold w
      exact_mod_cast (show (start N p).card.choose 2 * Base60.b N p ≤ 605 from
        Nat.mul_le_mul ha (show Base60.b N p ≤ 11 by omega))
    · simp only [sum_const,nsmul_eq_mul,le_refl]
  have h0 : (∑ p ∈ single N, w p) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [w,(mem_filter.mp hp).2]
  have hw : missed N - 1210 * (H N / 10^150) ≤ ∑ p ∈ Base57.clean N \ single N, w p := by
    rw [sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _),h0]
    linarith only [he,BN09.exceptional_card hn]

  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have h3 := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at h3
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans sub) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦ point hn (mem_sdiff.mp hp).1
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  have hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    obtain ⟨hv,hx⟩ := mem_sdiff.mp hp
    refine mem_sdiff.mpr ⟨sub hv,fun h ↦ hx ?_⟩
    exact (mem_filter.mp (show p ∈ BQ19.positive N from
      (mem_union.mp h).elim R64A06.active_positive R64A06.active_positive)).1
  have hr : (∑ p ∈ Base57.clean N \ single N,
      Article169.R66A12.row N p (R70A04.price N)) ≤ Panel74.unused N :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Article169.R66A12.row_nonneg _ _ _)
  unfold w at hw
  unfold outside
  linarith only [hw,h3,h4,hv,hr]


open Filter
/-- Keep the triple unpriced for cancellation in a subsequent sieve estimate.
The small strip and normalized pair inputs are the frozen Side75A04 and
Side75A14 bounds. No second refund of the unused panel is allowed. -/
theorem ranks_panel (hn : threshold ≤ N) (he : Even N) :
    0.6040188437785734 * H N + 0.604150795148261 * (H N / Real.log N) +
      3 * Base58.triples N - (957409/27040 - 9 + 41/566) * totalErr N -
      Reduction74.cost N + Panel74.surplus N < ((Band59.short N).card:ℝ) := by
  have hd := Rank70.debit_le hn
  unfold Rank70.debit at hd
  unfold Reduction74.cost
  linarith only [Side75A14.short_raw hn he,mixed_panel hn,R71A12.mixed_lower hn he,
    QuarticEnvelope74.bound hn he,hd,Side75A04.priced hn he,P13.hpos (above hn)]

theorem floor_count (hn : threshold ≤ N) (he : Even N) {β : ℝ} (hb : Band59.index ≤ β) :
    0.6265184155147434 * H N + 0.626650366884206 * (H N / Real.log N) -
      (957409/27040 + 41/566) * totalErr N - Reduction74.cost N + Panel74.surplus N <
      (D β N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ranks_panel hn he,R71A13.triples_with_log_finer hn he,hq]

theorem eventual_floor : ∀ᶠ N : ℕ in atTop, Even N →
    0.626518415514743 * H N - Reduction74.cost N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hs : 0 ≤ Panel74.surplus N := sum_nonneg fun _ hk ↦ (R70A04.surplus_pos hk).le
  linarith only [floor_count hn he (by norm_num [Band59.index,b170] : Band59.index ≤ b170),
    hp,hq,hs,Band55.small_error hn hb]

/-- Cancel the triple before using any lower bound for it. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * (65.04547545797390154 * H N + Count74.correction N -
      469.11068400000018 * totalErr N - Sharp54.bill N) +
    35.7946184 * (0.6662954704639734 * H N + 0.604150795148261 * (H N / Real.log N) -
      (957409/27040 - 18 + 41/566) * totalErr N - Reduction74.cost N + Panel74.surplus N) <
    89.7946184 * (D b170 N:ℝ) := by
  have h := Count74.rows hn he
  unfold Pool74.slack at h
  have hs : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  linarith only [h,ranks_panel hn he,hs]

#print axioms sizes
#print axioms tangent
#print axioms finite
#print axioms scalar
#print axioms optimal
#print axioms increment
#print axioms point
#print axioms mixed_panel
#print axioms ranks_panel
#print axioms floor_count
#print axioms eventual_floor
#print axioms joint
end Article169.Next75A16
