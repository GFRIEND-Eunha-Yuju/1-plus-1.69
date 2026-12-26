import Route59.Base59

/-! Exact rank-four pricing for a supplied ordered decomposition of the complement. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
open scoped Classical

namespace Article169.BP02
open Finset Sift Anchor57 Base57 Base59 BM19 V04

variable {N p r s t u : ℕ}

private theorem clean_pos (hp : p ∈ active N 4) :
    p ∈ Base57.clean N ∧ 0 < boosted N p :=
  mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

/-- A factor outside the start set cannot have label zero. -/
theorem rest_lower (hp : p ∈ active N 4) (hs : s ∈ rest N p) :
    shifted ≤ size N s := by
  obtain ⟨hpool,hr⟩ := mem_filter.mp (mem_inter.mp (clean_pos hp).1).1
  obtain ⟨hm,ha⟩ := mem_sdiff.mp hs
  have he : start N p = (N-p).primeFactors.filter fun q ↦ Tables.level N q = 0 :=
    (J12a.band_hits (by decide) hpool hr).symm
  apply le_of_not_gt
  intro hl
  apply ha
  rw [he]
  exact mem_filter.mpr ⟨hm,(Q01.level_zero_iff N s).mpr hl⟩

private theorem size_strict (hp : p ∈ active N 4) (hs : s ∈ rest N p) (hst : s < t) :
    size N s < size N t := by
  have hm := (mem_filter.mp (mem_inter.mp (clean_pos hp).1).1).2.1
  have hn : 1 < N := hm.trans_le (Nat.sub_le N p)
  have hpos := (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hs).1).pos
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (by exact_mod_cast hpos) (by exact_mod_cast hst))
    (Real.log_pos (by exact_mod_cast hn))

/-- The same partition evaluates the logarithmic budget and the payment sum. -/
theorem sum_factors (hp : p ∈ active N 4) (hr : start N p = {r})
    (he : rest N p = {s,t,u}) (hst : s < t) (htu : t < u) (f : ℕ → ℝ) :
    ∑ q ∈ (N-p).primeFactors, f q = f r + f s + f t + f u := by
  have hm := (mem_filter.mp (mem_inter.mp (clean_pos hp).1).1).2.1
  have hsub := start_subset (show p < N by omega)
  have h : ∑ q ∈ rest N p, f q =
      (∑ q ∈ (N-p).primeFactors, f q) - ∑ q ∈ start N p, f q :=
    sum_sdiff_eq_sub hsub
  rw [he,sum_insert (by simp [hst.ne,(hst.trans htu).ne]),sum_pair htu.ne,
    hr,sum_singleton] at h
  linarith only [h]

/-- The full pointwise price retains every payment, without a lower bound on N. -/
theorem pointwise (hp : p ∈ active N 4) (hr : start N p = {r})
    (he : rest N p = {s,t,u}) (hst : s < t) (htu : t < u) :
    shifted ≤ size N s ∧ size N s ≤ size N t ∧ size N t ≤ size N u ∧
      boosted N p = 0.178 + size N r - pay N s - pay N t - pay N u := by
  have hs : s ∈ rest N p := by simp [he]
  have ht : t ∈ rest N p := by simp [he]
  refine ⟨rest_lower hp hs,(size_strict hp hs hst).le,(size_strict hp ht htu).le,?_⟩
  have ha : r ∈ start N p := by simp [hr]
  rw [boosted,hr,card_singleton,Nat.cast_one,one_mul,cost,
    sum_factors hp hr he hst htu (pay N),start_pay ha]
  ring

theorem sum_sizes (hp : p ∈ active N 4) (hr : start N p = {r})
    (he : rest N p = {s,t,u}) (hst : s < t) (htu : t < u) :
    size N r + size N s + size N t + size N u = size N (N-p) :=
  (sum_factors hp hr he hst htu (size N)).symm.trans (BG19.clean_sizes (clean_pos hp).1).2

/-- Positivity cuts the support further than the logarithmic budget alone. -/
theorem bounds (hp : p ∈ active N 4) (hr : start N p = {r})
    (he : rest N p = {s,t,u}) (hst : s < t) (htu : t < u) :
    size N s < 0.30433 ∧ 0.153 < size N t ∧ size N t < 0.404 ∧
      0.411 < size N r + size N s + size N t ∧ size N u < 0.589 := by
  obtain ⟨hc,hpos⟩ := clean_pos hp
  obtain ⟨hv,hc'⟩ := mem_inter.mp hc
  have hf := (mem_filter.mp hv).2
  obtain ⟨hpr,hpN,_⟩ := Exceptions.conditions hc' hf
  have hm := Nat.sub_lt (hpr.pos.trans hpN) hpr.pos
  have hlt : size N (N-p) < 1 := by
    rw [size,div_lt_one (Real.log_pos (by exact_mod_cast hf.1.trans hm))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hf.1) (by exact_mod_cast hm)
  rw [← sum_sizes hp hr he hst htu] at hlt
  obtain ⟨hl,hu⟩ := start_size (show r ∈ start N p by simp [hr])
  obtain ⟨hs,h₁,h₂,hb⟩ := pointwise hp hr he hst htu
  have hcut : 0.411 < size N r + size N s + size N t := by
    have hpay (q : ℕ) : 0.2945 - size N q ≤ pay N q := le_max_right _ _
    have hzero : 0 ≤ pay N u := le_max_left _ _
    linarith only [hpos,hb,hpay s,hpay t,hzero]
  unfold ordinary at hl
  unfold shifted at hs
  exact ⟨by linarith only [hlt,hl,h₁,h₂],by linarith only [hcut,hu,h₁],
    by linarith only [hlt,hl,hs,h₂],hcut,by linarith only [hlt,hcut]⟩

/-- At the article threshold the largest remaining prime is above the payment cutoff. -/
theorem last_free (hn : threshold ≤ N) (hp : p ∈ active N 4) (hr : start N p = {r})
    (he : rest N p = {s,t,u}) (hst : s < t) (htu : t < u) :
    0.29833 < size N u ∧ pay N u = 0 := by
  have hm := (mem_filter.mp (mem_filter.mp hp).1).1
  rw [BN19.removed_eq hn] at hm
  have hl : 1 - 1 / 18384000 < size N (N-p) := Z18.live_log_lower hn (mem_filter.mp hm).1
  have ha := (start_size (show r ∈ start N p by simp [hr])).2
  obtain ⟨_,h₁,h₂,_⟩ := pointwise hp hr he hst htu
  have hu : 0.29833 < size N u := by
    linarith only [hl,ha,h₁,h₂,sum_sizes hp hr he hst htu]
  exact ⟨hu,max_eq_left (by unfold y; linarith only [hu])⟩

/-- The correction to the rank-three price is exactly the middle payment. -/
theorem price_eq (hn : threshold ≤ N) (hp : p ∈ active N 4) (hr : start N p = {r})
    (he : rest N p = {s,t,u}) (hst : s < t) (htu : t < u) :
    boosted N p = BN11.price N (r,s) - pay N t := by
  rw [(pointwise hp hr he hst htu).2.2.2,(last_free hn hp hr he hst htu).2,sub_zero]
  rfl

/-- Sum the supplied decompositions on the actual rank-four support. -/
theorem part_four (hn : threshold ≤ N) (R S T U : ℕ → ℕ)
    (h : ∀ p ∈ active N 4, start N p = {R p} ∧ rest N p = {S p,T p,U p} ∧
      S p < T p ∧ T p < U p) :
    Single58.part N 4 = (∑ p ∈ active N 4, BN11.price N (R p,S p)) -
      ∑ p ∈ active N 4, pay N (T p) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hr,he,hst,htu⟩ := h p hp
  exact price_eq hn hp hr he hst htu

end Article169.BP02
