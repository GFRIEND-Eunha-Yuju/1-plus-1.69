import Route60.Pool60

/-! Keep the unused part of the first-band cap, including all side payments.
The rank-four reduction below charges the actual three side primes only once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000
open scoped Classical

namespace Article169.R64A06
open Finset Base59 Anchor57 BM19 BQ19
open private Article169.BQ19.account Article169.BQ19.repeated Article169.BQ19.on_pool
  Article169.BQ19.exchange_one Article169.BQ19.exchange_two from Route60.Q19
open private Article169.BP07.price Article169.BP07.exchange from Route59.P07

variable {N p j : ℕ}

/-- This uses actual first-band divisors and primes outside that band. -/
def saving (N p : ℕ) : ℝ :=
  (∑ r ∈ start N p, max 0 (0.099455 - V04.size N r)) +
    ∑ q ∈ rest N p, Base57.pay N q

theorem saving_nonneg (N p : ℕ) : 0 ≤ saving N p :=
  add_nonneg (sum_nonneg fun _ _ => le_max_left _ _)
    (sum_nonneg fun _ _ => le_max_left _ _)

/-- No loss in splitting at the premium threshold, even below the cap. -/
theorem point (hp : p ∈ single N) :
    boosted N p + saving N p = 0.277455 + ∑ r ∈ start N p, premium N r := by
  obtain ⟨hc,hk⟩ := mem_filter.mp hp
  obtain ⟨hv,he⟩ := mem_inter.mp hc
  have hlt := (Exceptions.conditions he (mem_filter.mp hv).2).2.1
  obtain ⟨r,hr⟩ := card_eq_one.mp hk
  have hm : r ∈ start N p := by simp [hr]
  rw [saving,boosted,hk,Nat.cast_one,one_mul,Base57.cost,rest,
    sum_sdiff_eq_sub (start_subset hlt),hr,sum_singleton,sum_singleton,sum_singleton,
    start_pay hm,premium]
  rcases le_total (V04.size N r) 0.099455 with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    ring

theorem active_positive (hp : p ∈ active N j) : p ∈ positive N := by
  have ho := (mem_filter.mp hp).1
  rw [BP13.once_eq] at ho
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ho).1).1,(mem_filter.mp ho).2⟩

/-- The shift in the excess formula is 0.017045 at rank four,
and 0.311545 at rank three. No uniform positive saving is assumed. -/
theorem rank_shift (hp : p ∈ active N j) :
    saving N p + (0.2945 * (5 - (j:ℝ)) - 0.277455) =
      BP19.excess N p + (1 - V04.size N (N-p)) + ∑ r ∈ start N p, premium N r := by
  have hs := (mem_filter.mp (active_positive hp)).1
  have h := point hs
  rw [BP19.point hs,(mem_filter.mp hp).2] at h
  linarith only [h]

/-- One large factor alone gives a strict saving above the rank-four edge. -/
theorem large_four (hp : p ∈ active N 4) {q : ℕ} (hq : q ∈ (N-p).primeFactors) :
    V04.size N q - 0.311545 < saving N p := by
  have hx : V04.size N q - 0.2945 ≤ BP19.excess N p :=
    (le_max_right _ _).trans (single_le_sum
      (f := fun t => max 0 (V04.size N t - 0.2945)) (fun _ _ => le_max_left _ _) hq)
  have hu : 0 ≤ ∑ r ∈ start N p, premium N r := sum_nonneg fun _ _ => le_max_left _ _
  have hr := rank_shift hp
  rw [Nat.cast_ofNat] at hr
  linarith only [hx,hu,hr,BP19.size_lt_one (mem_filter.mp (active_positive hp)).1]

/-- The two smaller side divisors can both be charged, and the largest
one is free at the article threshold. -/
theorem four_exact (hn : threshold ≤ N) (hp : p ∈ active N 4) :
    ∃ r s t u : ℕ, start N p = {r} ∧ rest N p = {s,t,u} ∧ s < t ∧ t < u ∧
      N-p = r*s*t*u ∧ saving N p =
        max 0 (0.099455 - V04.size N r) + Base57.pay N s + Base57.pay N t := by
  obtain ⟨r,s,t,u,hr,hf,hst,htu,_,_,_,_,he⟩ := BP01.ordered_factorization hp
  refine ⟨r,s,t,u,hr,hf,hst,htu,he,?_⟩
  rw [saving,hr,sum_singleton,hf,sum_insert (by simp [hst.ne,(hst.trans htu).ne]),
    sum_pair htu.ne,(BP02.last_free hn hp hr hf hst htu).2]
  ring

private theorem account_saved (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (if p ∈ positive N then boosted N p + saving N p else 0) +
      (if p ∈ Article169.BQ19.repeated N then boosted N p else 0) +
      (∑ x ∈ (start N p).offDiag, premium N x.1) ≤
    (if p ∈ positive N then (0.277455:ℝ) else 0) + (∑ r ∈ start N p, premium N r) +
      ∑ x ∈ (start N p).offDiag, Article169.BP07.price N x := by
  by_cases hh : p ∈ positive N
  · have hs := (mem_filter.mp hh).1
    have hk := (mem_filter.mp hs).2
    have hnot : p ∉ Article169.BQ19.repeated N := by
      intro h
      have h2 := (mem_filter.mp h).2
      omega
    have hd : (start N p).offDiag = ∅ := by
      rw [← card_eq_zero,offDiag_card,hk]
    rw [ite_eq_left hh,ite_eq_right hnot,ite_eq_left hh,hd,sum_empty,sum_empty,point hs,add_zero]
  · simpa only [ite_eq_right hh] using Article169.BQ19.account hn hp

theorem capped_saved (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ positive N, boosted N p) + (∑ p ∈ positive N, saving N p) + multi N ≤
      0.277455 * ((positive N).card : ℝ) + 0.038862829203 * H N := by
  have hs : positive N ⊆ V20.survivors N :=
    fun _ hp => (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have ht : Article169.BQ19.repeated N ⊆ V20.survivors N :=
    fun _ hp => (mem_inter.mp (mem_filter.mp hp).1).1
  have h := sum_le_sum (s := V20.survivors N) fun _ hp => account_saved hn hp
  simp only [sum_add_distrib] at h
  rw [← Article169.BQ19.on_pool hs (fun p => boosted N p + saving N p),
    ← Article169.BQ19.on_pool ht (boosted N), ← Article169.BQ19.exchange_two,
    ← Article169.BQ19.on_pool hs (fun _ => 0.277455),sum_const,nsmul_eq_mul,
    ← Article169.BQ19.exchange_one,← Article169.BP07.exchange,sum_add_distrib] at h
  unfold Article169.BP07.price Article169.BQ19.repeated at h
  unfold multi
  linarith only [h,premium_net hn he hb,BP05.weighted_strong hn he hb]

/-- Above and below the two edges, measure the distance from that
particular anchor's interval of possible free side primes. -/
def core (N : ℕ) (d : ℝ) : Finset ℕ :=
  (active N 4).filter fun p =>
    ∀ r ∈ start N p, 0.099455 - d < V04.size N r ∧
      ∀ q ∈ rest N p,
        0.2945 + max 0 (0.099455 - V04.size N r) - d < V04.size N q ∧
        V04.size N q < 0.311545 - premium N r + d

/-- The definition of the narrow residual set involves no boosted weights.
A point of saving less than d must place all three side factors inside it. -/
theorem small_saving_mem_core {d : ℝ} (hp : p ∈ active N 4) (hd : saving N p < d) :
    p ∈ core N d := by
  refine mem_filter.mpr ⟨hp,fun r hr => ?_⟩
  obtain ⟨a,ha⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have he : start N p = {r} := by
    rw [ha] at hr
    rw [ha,mem_singleton.mp hr]
  have h0 := hd
  rw [saving,he,sum_singleton] at h0
  have hs : 0 ≤ ∑ q ∈ rest N p, Base57.pay N q := sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨by linarith only [h0,hs,le_max_right (0:ℝ) (0.099455 - V04.size N r)],?_⟩
  intro q hq
  have hc : 0.2945 - V04.size N q ≤ ∑ z ∈ rest N p, Base57.pay N z :=
    (le_max_right _ _).trans (single_le_sum (f := Base57.pay N)
      (fun _ _ => le_max_left _ _) hq)
  have hx : V04.size N q - 0.2945 ≤ BP19.excess N p :=
    (le_max_right _ _).trans (single_le_sum
      (f := fun t => max 0 (V04.size N t - 0.2945)) (fun _ _ => le_max_left _ _)
      (mem_sdiff.mp hq).1)
  have ht := rank_shift hp
  rw [Nat.cast_ofNat,he,sum_singleton] at ht
  have hu := BP19.size_lt_one (mem_filter.mp (active_positive hp)).1
  exact ⟨by linarith only [hc,h0],by linarith only [hd,hx,ht,hu]⟩

theorem core_saving (N : ℕ) (d : ℝ) :
    d * (((active N 4).card:ℝ) - ((core N d).card:ℝ)) ≤
      ∑ p ∈ active N 4, saving N p := by
  have hsub : core N d ⊆ active N 4 := filter_subset _ _
  have h := sum_le_sum (s := active N 4 \ core N d) (f := fun _ => d)
    (g := saving N) fun p hp => le_of_not_gt fun hlt =>
      (mem_sdiff.mp hp).2 (small_saving_mem_core (mem_sdiff.mp hp).1 hlt)
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),
    mul_comm] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ => saving_nonneg N p)

/-- The full positive-pool saving is available, including both active ranks. -/
theorem candidates_saved (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.277455 * (0.58584965117 * H N) + (∑ p ∈ positive N, saving N p) <
      0.277455 * ((positive N).card : ℝ) := by
  linarith only [capped_saved hn he hb,positive_eq hn,BP09.clean hn,BQ15.bonus hn he hb,
    BP19.tailLoss_nonneg N,BP19.clippedLoss_nonneg N 3,BP19.clippedLoss_nonneg N 4,
    P13.hpos (above hn)]

/-- Drop only the nonnegative savings outside the fourth rank. -/
theorem count_saved (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : 0.277455 * (((active N 3).card:ℝ) + ((active N 4).card:ℝ)) -
      (∑ p ∈ active N 4, saving N p) ≤ 0.277455 * (0.58584621191 * H N)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hsub : active N 4 ⊆ positive N := fun _ hp => active_positive hp
  have hs : (∑ p ∈ active N 4, saving N p) ≤ ∑ p ∈ positive N, saving N p :=
    sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => saving_nonneg N p
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  linarith only [h,hs,candidates_saved hn he hb,support_card hn,P13.hpos (above hn)]

/-- The old unweighted sufficient condition is recovered at d = 0.
For d positive only the residual core pays the full fourth-rank price. -/
theorem count_core (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) (d : ℝ)
    (h : 0.277455 * ((active N 3).card:ℝ) + (0.277455 - d) * ((active N 4).card:ℝ) +
      d * ((core N d).card:ℝ) ≤ 0.277455 * (0.58584621191 * H N)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply count_saved hn he hb
  linarith only [h,core_saving N d]

#print axioms point
#print axioms rank_shift
#print axioms four_exact
#print axioms large_four
#print axioms small_saving_mem_core
#print axioms candidates_saved
#print axioms count_saved
#print axioms count_core

/-- The penalty inferred from just one observable pair. The two bounds
overlap, so combine them by a maximum. -/
def penalty (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  max (max 0 (0.099455 - V04.size N x.1) + Base57.pay N x.2)
    (V04.size N x.2 + premium N x.1 - 0.311545)

theorem penalty_le (hp : p ∈ active N 4) {r q : ℕ}
    (hr : r ∈ start N p) (hq : q ∈ rest N p) :
    penalty N (r,q) ≤ saving N p := by
  by_contra! h
  obtain ⟨ha,hb⟩ := (mem_filter.mp (small_saving_mem_core hp h)).2 r hr
  obtain ⟨hl,hu⟩ := hb q hq
  have hh : penalty N (r,q) < penalty N (r,q) := by
    conv_lhs => unfold penalty
    dsimp only
    refine max_lt ?_ (by linarith only [hu])
    rw [Base57.pay,Base57.y,← lt_sub_iff_add_lt',max_lt_iff]
    have h0 := saving_nonneg N p
    refine ⟨sub_pos.mpr (max_lt (h0.trans_lt h) ?_),by linarith only [hl]⟩
    linarith only [ha]
  exact lt_irrefl _ hh

/-- Only mark pairs with a positive remaining cost. -/
def panel (N : ℕ) (d : ℝ) :=
  (BM11.region N Sift.shifted (0.311545 + d)).filter fun x => penalty N x < d

theorem panel_level {d : ℝ} {x : ℕ × ℕ} (hx : x ∈ panel N d) :
    V04.size N x.1 + V04.size N x.2 < 0.411 + d := by
  have hu := (max_lt_iff.mp (mem_filter.mp hx).2).2
  have ht : V04.size N x.1 - 0.099455 ≤ premium N x.1 := le_max_right _ _
  linarith only [hu,ht]

def hits (N p : ℕ) (d : ℝ) := (panel N d).filter fun x => Sift.modulus {x.1,x.2} ∣ N-p

private theorem all_hits {d : ℝ} (hp : p ∈ active N 4) (hd : saving N p < d) :
    start N p ×ˢ rest N p ⊆ hits N p d := by
  rintro ⟨r,q⟩ hx
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  have ht := (penalty_le hp hr hq).trans_lt hd
  have hu : V04.size N q < 0.311545 + d := by
    have h := (max_lt_iff.mp ht).2
    have h0 : 0 ≤ premium N r := le_max_left _ _
    dsimp only at h
    linarith only [h,h0]
  have hn : r ≠ q := fun e => (mem_sdiff.mp hq).2 (e ▸ hr)
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (active_positive hp)).1).1).1
  obtain ⟨hpool,hl⟩ := mem_filter.mp hv
  have hpr := Nat.prime_of_mem_primeFactors (start_subset (BP01.active_data hp).1 hr)
  have hpq := BP01.prime_of_mem_rest hq
  have hdq := Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hq).1
  have hqn : q < N := (Nat.le_of_dvd (zero_lt_one.trans hl.1) hdq).trans_lt
    (Nat.sub_lt (zero_lt_one.trans (hl.1.trans_le (Nat.sub_le N p)))
      (mem_filter.mp (mem_filter.mp hpool).1).2.pos)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨(mem_filter.mp hr).1,V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqn,hpq⟩,
    F11.not_dvd_of_hit hpool hpq hdq,BP02.rest_lower hp hq,hu⟩⟩,hn⟩,ht⟩,?_⟩
  change Sift.modulus {r,q} ∣ N-p
  rw [Sift.modulus,prod_pair hn]
  exact ((Nat.coprime_primes hpr hpq).mpr hn).mul_dvd_of_dvd_of_dvd (mem_filter.mp hr).2 hdq

/-- Every active complement below the proposed discount has three
distinct witnesses in the pair table, each covering its remaining cost. -/
theorem triple (hp : p ∈ active N 4) (d : ℝ) :
    3 * (d - saving N p) ≤ ∑ x ∈ hits N p d, (d - penalty N x) := by
  have nn : ∀ x ∈ hits N p d, 0 ≤ d - penalty N x :=
    fun _ hx => sub_nonneg.mpr (mem_filter.mp (mem_filter.mp hx).1).2.le
  by_cases hd : saving N p < d
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (all_hits hp hd) fun x hx _ => nn x hx)
    have hc : (start N p ×ˢ rest N p).card = 3 := by
      rw [card_product,(BP01.active_data hp).2.2,BP01.rest_card hp]
    calc
      _ = ∑ _x ∈ start N p ×ˢ rest N p, (d - saving N p) := by
        rw [sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat]
      _ ≤ _ := sum_le_sum fun x hx => sub_le_sub_left
        (penalty_le hp (mem_product.mp hx).1 (mem_product.mp hx).2) d
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sub_nonpos.mpr (le_of_not_gt hd))).trans (sum_nonneg nn)

def bill (N : ℕ) (d : ℝ) : ℝ :=
  ∑ x ∈ panel N d, (d - penalty N x) * actual N x

theorem triple_sum (N : ℕ) (d : ℝ) :
    3 * (d * ((active N 4).card:ℝ) - ∑ p ∈ active N 4, saving N p) ≤ bill N d := by
  have hs : active N 4 ⊆ V20.survivors N :=
    fun _ hp => (mem_inter.mp (mem_filter.mp (mem_filter.mp (active_positive hp)).1).1).1
  have h := sum_le_sum (s := active N 4) fun _ hp => triple hp d
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ d] at h
  refine h.trans ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
    sum_nonneg (fun _ hx => sub_nonneg.mpr (mem_filter.mp (mem_filter.mp hx).1).2.le))) ?_
  unfold hits bill
  simp only [sum_filter]
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun x hx => ?_)
  rw [actual,← Prime55.count_eq,S14.count,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]

/-- At d = 0.089 every modulus in the weighted bill has logarithmic
size strictly below 1/2. No bound for that bill is assumed in triple_sum. -/
theorem count_pairs (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) (d : ℝ)
    (h : 0.277455 * ((active N 3).card:ℝ) + (0.277455 - d) * ((active N 4).card:ℝ) +
      bill N d / 3 ≤ 0.277455 * (0.58584621191 * H N)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply count_saved hn he hb
  linarith only [h,triple_sum N d]

#print axioms penalty_le
#print axioms panel_level
#print axioms triple
#print axioms triple_sum
#print axioms count_pairs

/-- The cutoff 0.089 is valid for the actual progression modulus, including
the strict upper endpoint resulting from the positive price filter. -/
theorem panel_half {x : ℕ × ℕ} (hx : x ∈ panel N 0.089) :
    (Sift.modulus {x.1,x.2} : ℝ) < (N:ℝ) ^ (0.5:ℝ) := by
  obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have pr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
  obtain ⟨hqN,pq⟩ := mem_filter.mp (V04.mem_band.mp hq).1
  have hN : (1:ℝ) < N := by exact_mod_cast pq.one_lt.trans (mem_range.mp hqN)
  have hr0 : (0:ℝ) < x.1 := by exact_mod_cast pr.pos
  have hq0 : (0:ℝ) < x.2 := by exact_mod_cast pq.pos
  have he : V04.size N x.1 + V04.size N x.2 < 0.5 := by linarith only [panel_level hx]
  rw [V04.size,V04.size,← add_div,div_lt_iff₀ (Real.log_pos hN)] at he
  rw [Sift.modulus,prod_pair hne,Nat.cast_mul,
    ← Real.log_lt_log_iff (mul_pos hr0 hq0) (Real.rpow_pos_of_pos (zero_lt_one.trans hN) _),
    Real.log_mul hr0.ne' hq0.ne',Real.log_rpow (zero_lt_one.trans hN)]
  exact he

/-- Numerical specialization. The rank-four count now carries 0.188455,
with the remaining price transferred to a weighted sum below half level. -/
theorem count_half (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : 0.277455 * ((active N 3).card:ℝ) + 0.188455 * ((active N 4).card:ℝ) +
      bill N 0.089 / 3 ≤ 0.277455 * (0.58584621191 * H N)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply count_pairs hn he hb 0.089
  linarith only [h]

#print axioms panel_half
#print axioms count_half

end Article169.R64A06
