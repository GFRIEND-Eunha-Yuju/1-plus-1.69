import R64A03
import R64A05
import R64A06
import R64A07

/-! Keep the unused part of the first-band cap, including all side payments.
The rank-four reduction below charges the actual three side primes only once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000
open scoped Classical

namespace Article169.Candidate64
open Finset Base59 Anchor57 BM19 BQ19
open private Article169.BQ19.repeated Article169.BQ19.on_pool
  from Route60.Q19
open private Article169.R64A05.account Article169.R64A05.exchange_one Article169.R64A05.exchange_two from R64A05
open private Article169.BP07.price Article169.BP07.exchange from Route59.P07

variable {N p j : ℕ}

/-- This uses actual first-band divisors and primes outside that band. -/
def saving (N p : ℕ) : ℝ :=
  (∑ r ∈ start N p, max 0 (0.0992 - V04.size N r)) +
    ∑ q ∈ rest N p, Base57.pay N q

theorem saving_nonneg (N p : ℕ) : 0 ≤ saving N p :=
  add_nonneg (sum_nonneg fun _ _ => le_max_left _ _)
    (sum_nonneg fun _ _ => le_max_left _ _)

/-- No loss in splitting at the premium threshold, even below the cap. -/
theorem point (hp : p ∈ single N) :
    boosted N p + saving N p = 0.2772 + ∑ r ∈ start N p, R64A05.premium N r := by
  obtain ⟨hc,hk⟩ := mem_filter.mp hp
  obtain ⟨hv,he⟩ := mem_inter.mp hc
  have hlt := (Exceptions.conditions he (mem_filter.mp hv).2).2.1
  obtain ⟨r,hr⟩ := card_eq_one.mp hk
  have hm : r ∈ start N p := by simp [hr]
  rw [saving,boosted,hk,Nat.cast_one,one_mul,Base57.cost,rest,
    sum_sdiff_eq_sub (start_subset hlt),hr,sum_singleton,sum_singleton,sum_singleton,
    start_pay hm,R64A05.premium]
  rcases le_total (V04.size N r) 0.0992 with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    ring


theorem compare_saving (hp : p ∈ single N) :
    R64A06.saving N p ≤ saving N p + 0.000255 := by
  have h : (∑ r ∈ start N p, BQ19.premium N r) ≤
      ∑ r ∈ start N p, R64A05.premium N r := by
    refine sum_le_sum fun r _ ↦ max_le_max le_rfl ?_
    linarith
  linarith only [h, R64A06.point hp,point hp]

private theorem account_saved (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (if p ∈ positive N then boosted N p + saving N p else 0) +
      (if p ∈ Article169.BQ19.repeated N then boosted N p else 0) +
      (∑ x ∈ (start N p).offDiag, R64A05.premium N x.1) ≤
    (if p ∈ positive N then (0.2772:ℝ) else 0) + (∑ r ∈ start N p, R64A05.premium N r) +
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
  · simpa only [ite_eq_right hh] using Article169.R64A05.account hn hp

theorem capped_saved (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ positive N, boosted N p) + (∑ p ∈ positive N, saving N p) + multi N ≤
      0.2772 * ((positive N).card : ℝ) + 0.03809224445 * H N := by
  have hs : positive N ⊆ V20.survivors N :=
    fun _ hp => (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have ht : Article169.BQ19.repeated N ⊆ V20.survivors N :=
    fun _ hp => (mem_inter.mp (mem_filter.mp hp).1).1
  have h := sum_le_sum (s := V20.survivors N) fun _ hp => account_saved hn hp
  simp only [sum_add_distrib] at h
  rw [← Article169.BQ19.on_pool hs (fun p => boosted N p + saving N p),
    ← Article169.BQ19.on_pool ht (boosted N), ← Article169.R64A05.exchange_two,
    ← Article169.BQ19.on_pool hs (fun _ => 0.2772),sum_const,nsmul_eq_mul,
    ← Article169.R64A05.exchange_one,← Article169.BP07.exchange,sum_add_distrib] at h
  unfold Article169.BP07.price Article169.BQ19.repeated at h
  unfold multi
  linarith only [h,R64A05.joint_bound hn he hb]

theorem retained (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.1633830047731650245 * H N + (∑ p ∈ positive N, saving N p) +
      BP19.tailLoss N + BP19.clippedLoss N 3 + BP19.clippedLoss N 4 <
      0.2772 * ((positive N).card:ℝ) := by
  linarith only [capped_saved hn he hb,positive_eq hn,BP09.clean hn,R64A03.bonus hn he hb,
    P13.hpos (above hn)]

theorem candidates (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.58940477912397 * H N < ((positive N).card:ℝ) := by
  have hs : 0 ≤ ∑ p ∈ positive N, saving N p := sum_nonneg fun p _ ↦ saving_nonneg N p
  linarith only [retained hn he hb,hs,BP19.tailLoss_nonneg N,BP19.clippedLoss_nonneg N 3,
    BP19.clippedLoss_nonneg N 4,P13.hpos (above hn)]

theorem floor (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.1633830047731650245 * H N + (∑ p ∈ active N 4, saving N p) <
      0.2772 * ((positive N).card:ℝ) := by
  have hs : (∑ p ∈ active N 4, saving N p) ≤ ∑ p ∈ positive N, saving N p :=
    sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ R64A06.active_positive hp)
      fun p _ _ ↦ saving_nonneg N p
  linarith only [retained hn he hb,hs,BP19.tailLoss_nonneg N,BP19.clippedLoss_nonneg N 3,
    BP19.clippedLoss_nonneg N 4]

theorem count_saved (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : 0.2772 * (((active N 3).card:ℝ) + ((active N 4).card:ℝ)) -
        (∑ p ∈ active N 4, saving N p) ≤ 0.1633820514108474245 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170])))
  linarith only [h,floor hn he hb,BQ19.support_card hn]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : ((active N 3).card:ℝ) + ((active N 4).card:ℝ) ≤ 0.58940133986597 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170])))
  linarith only [h,candidates hn he hb,BQ19.support_card hn]

/-- The panel sum has moduli below the square root by R64A06.panel_half. -/
theorem panel_count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : 0.2772 * (∑ t ∈ R64A07.pairs N,
        V04.restricted N Sift.ordinary (R64A07.window N t) (t.1*t.2)) +
      0.188455 * ((active N 4).card:ℝ) + R64A06.bill N 0.089 / 3 ≤
      0.1633820514108474245 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rw [← R64A07.sieve_eq hn] at h
  have hs : (∑ p ∈ active N 4, R64A06.saving N p) ≤
      (∑ p ∈ active N 4, saving N p) + 0.000255 * ((active N 4).card:ℝ) := by
    have ht := sum_le_sum (s := active N 4) fun p hp ↦
      compare_saving (mem_filter.mp (R64A06.active_positive hp)).1
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at ht
    linarith only [ht]
  apply count_saved hn he hb
  linarith only [h,hs,R64A06.triple_sum N 0.089]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.58940477912397 * H N < ((positive N).card:ℝ) ∧
    0.1633830047731650245 * H N + (∑ p ∈ active N 4, saving N p) <
      0.2772 * ((positive N).card:ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨candidates hn he hb, floor hn he hb⟩

#print axioms eventual
#print axioms count
#print axioms panel_count
end Article169.Candidate64
