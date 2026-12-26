import Route59.Base59

/-! Identify the exact factor geometry forced by the first band, before
bounding the signed contributions of the longer complements. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5600000
open scoped Classical
namespace Article169.Band59
open Finset Real Base59 Anchor57 BM19
variable {N p r q : ℕ}

def index : ℝ := 0.11731845
def short (N : ℕ) := (Base59.single N).filter fun p => (N-p).primeFactorsList.length < 3
def take (N : ℕ) := ∑ p ∈ short N, boosted N p

theorem cut (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    1 - 1 / 18384000 < V04.size N (N-p) := by
  obtain ⟨hv,hc⟩ := mem_inter.mp hp
  obtain ⟨_,hle,_,ht,_⟩ := Exceptions.conditions hc (mem_filter.mp hv).2
  have hl := Sector.at_tower hn
  have h1 : 2 ≤ log N := by linarith only [hl]
  have hz : 0 < log N := by linarith only [hl]
  have h2 : 1 + log N ≤ log N ^ 2 := by nlinarith only [h1]
  have h3 : (1 + log N)^12 ≤ log N ^ 24 := by
    rw [show 24 = 2*12 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h2 _
  have h4 : (N:ℝ)/log N ^ 24 ≤ ((N-p:ℕ):ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h3).trans ht.le
  rw [Nat.cast_sub hle.le] at h4
  exact Z18.log_lower (k := 24) hn (by decide) (by linarith only [h4])

theorem structure_short (hn : threshold ≤ N) (hp : p ∈ short N) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ N-p = r*q ∧ start N p = {r} ∧
      100/1149 ≤ V04.size N r ∧ V04.size N r < 0.105 ∧
      1 - 1 / 18384000 - 0.105 < V04.size N q ∧
      BM19.boosted N p = 0.178 + V04.size N r := by
  obtain ⟨hs,hl⟩ := mem_filter.mp hp
  obtain ⟨hc,hk⟩ := mem_filter.mp hs
  obtain ⟨r,hr⟩ := card_eq_one.mp hk
  have hs : r ∈ start N p := by simp [hr]
  have hu := start_size hs
  have hg := cut hn hc
  have hfact := Exceptions.conditions (mem_inter.mp hc).2 (mem_filter.mp (mem_inter.mp hc).1).2
  have hm := start_subset hfact.2.1 hs
  have hsq := hfact.2.2.2.2
  obtain ⟨hcard,hlog⟩ := BG19.clean_sizes hc
  have hc2 : (N-p).primeFactors.card = 2 := by
    by_contra h
    have eq : (N-p).primeFactors = {r} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by rw [card_singleton]; omega)).symm
    rw [eq,sum_singleton] at hlog
    linarith only [hg,hlog,hu.2]
  have he : ((N-p).primeFactors.erase r).card = 1 := by rw [card_erase_of_mem hm,hc2]
  obtain ⟨q,hq⟩ := card_eq_one.mp he
  have hq' := mem_erase.mp (show q ∈ (N-p).primeFactors.erase r by simp [hq])
  have eq : (N-p).primeFactors = {r,q} := by rw [← insert_erase hm,hq]
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [eq,prod_insert (by simp [hq'.1.symm]),prod_singleton] at hprod
  rw [eq,sum_insert (by simp [hq'.1.symm]),sum_singleton] at hlog
  have hbig : 1 - 1 / 18384000 - 0.105 < V04.size N q := by linarith only [hlog,hu.2,hg]
  refine ⟨r,q,Nat.prime_of_mem_primeFactors hm,Nat.prime_of_mem_primeFactors hq'.2,hprod.symm,
    hr,hu.1,hu.2,hbig,?_⟩
  have hpay : Base57.pay N q = 0 := max_eq_left (by unfold Base57.y; linarith only [hbig])
  rw [boosted,hr,card_singleton,Base57.cost,eq,sum_insert (by simp [hq'.1.symm]),
    sum_singleton,hpay,start_pay hs]
  push_cast
  ring

theorem price (hn : threshold ≤ N) (hp : p ∈ short N) :
    0.178 + 100/1149 ≤ boosted N p ∧ boosted N p < 0.283 := by
  obtain ⟨_,_,_,_,_,_,ha,hb,_,hx⟩ := structure_short hn hp
  constructor <;> linarith only [ha,hb,hx]

theorem strict (hn : threshold ≤ N) (hp : p ∈ short N) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ N = p + r*q ∧ r < q ∧
      (r:ℝ) < (q:ℝ)^index := by
  obtain ⟨r,q,hpr,hpq,he,_,_,hr,hq,_⟩ := structure_short hn hp
  have ht := (mem_filter.mp (mem_filter.mp hp).1).1
  have hpN := (Exceptions.conditions (mem_inter.mp ht).2 (mem_filter.mp (mem_inter.mp ht).1).2).2.1
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h1 : 0 < (r:ℝ) := by exact_mod_cast hpr.pos
  have h2 : 0 < (q:ℝ) := by exact_mod_cast hpq.pos
  rw [V04.size,div_lt_iff₀ hl] at hr
  rw [V04.size,lt_div_iff₀ hl] at hq
  have hrq : (r:ℝ) < q := (log_lt_log_iff h1 h2).mp (by linarith only [hr,hq,hl])
  refine ⟨r,q,hpr,hpq,by omega,by exact_mod_cast hrq,?_⟩
  apply (log_lt_log_iff h1 (rpow_pos_of_pos h2 _)).mp
  rw [log_rpow h2,index]
  linarith only [hr,hq,hl]

theorem lower_count (hn : threshold ≤ N) {b : ℝ} (hb : index ≤ b) :
    (short N).card ≤ D b N := by
  refine card_le_card fun p hp => ?_
  have ht := (mem_filter.mp (mem_filter.mp hp).1).1
  have hv := (mem_sdiff.mp (mem_inter.mp ht).2).1
  obtain ⟨r,q,hpr,hpq,he,hrq,hi⟩ := strict hn hp
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hpq.one_lt.le
  exact mem_filter.mpr ⟨hv,Or.inr ⟨r,q,hpr,hpq,hrq.le,by omega,
    hi.le.trans (Real.rpow_le_rpow_of_exponent_le h1 hb)⟩⟩

theorem signed_identity (N : ℕ) : pureMass N = take N + net N := by
  unfold pureMass take net short
  simp only [sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun p _ => by
    by_cases h : (N-p).primeFactorsList.length < 3
    · simp [h,not_le.mpr h]
    · simp [h,le_of_not_gt h]

theorem bounds (hn : threshold ≤ N) :
    (0.178 + 100/1149) * ((short N).card:ℝ) ≤ take N ∧
      take N ≤ 0.283 * ((short N).card:ℝ) := by
  constructor
  · simpa only [take,sum_const,nsmul_eq_mul,mul_comm] using
      (sum_le_sum (s := short N) fun _ hp => (price hn hp).1)
  · simpa only [take,sum_const,nsmul_eq_mul,mul_comm] using
      (sum_le_sum (s := short N) fun _ hp => (price hn hp).2.le)

end Article169.Band59
