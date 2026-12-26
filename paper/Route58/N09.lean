import Route58.Base58

/-! The boosted mass on clean complements. Pool primes cannot divide the
target, so only tiny complements and repeated factors enter the error. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
open scoped Classical

namespace Article169.BN09
open Finset Base58 BM19

variable {N p : ℕ}

theorem hot_subset (N : ℕ) : hot N ⊆ V20.survivors N :=
  fun _ hp => (mem_inter.mp (mem_filter.mp hp).1).1

private theorem sum_cap (h : ∀ p ∈ V20.survivors N, boosted N p ≤ 0.283)
    {s : Finset ℕ} (hs : s ⊆ V20.survivors N) :
    (∑ p ∈ s, boosted N p) ≤ 0.283 * (s.card : ℝ) := by
  calc
    _ ≤ ∑ _p ∈ s, (0.283 : ℝ) := sum_le_sum fun p hp => h p (hs hp)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Restrict the exceptional count to the actual sieve pool. -/
theorem exceptional_card (hn : threshold ≤ N) :
    ((V20.survivors N \ Base57.clean N).card : ℝ) ≤ 2 * (H N / 10^150) := by
  have sub : V20.survivors N \ Base57.clean N ⊆ Q18.u N ∪ Exceptions.squares N := by
    intro p hp
    obtain ⟨hs, hout⟩ := mem_sdiff.mp hp
    obtain ⟨hpr, _, hnd⟩ := mem_filter.mp (mem_filter.mp hs).1
    by_contra he
    refine hout (mem_inter.mpr ⟨hs, mem_sdiff.mpr ⟨hpr, ?_⟩⟩)
    intro hr
    exact hnd (Nat.mem_primeFactors.mp ((mem_union.mp hr).resolve_left he)).2.1
  have hc : ((V20.survivors N \ Base57.clean N).card : ℝ) ≤
      ((Q18.u N).card : ℝ) + ((Exceptions.squares N).card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  linarith only [hc, Q18.card_u_le hn, Exceptions.square_bound hn]

/-- Only positive clean terms are retained. -/
theorem bonus_clean (hn : threshold ≤ N)
    (h : ∀ p ∈ V20.survivors N, boosted N p ≤ 0.283) :
    bonus N ≤ (∑ p ∈ hot N, boosted N p) + 0.566 * (H N / 10^150) := by
  have hc : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have he := (sum_cap h (s := V20.survivors N \ Base57.clean N) sdiff_subset).trans
    (mul_le_mul_of_nonneg_left (exceptional_card hn) (by norm_num))
  rw [sum_sdiff_eq_sub hc] at he
  have hp : (∑ p ∈ Base57.clean N, boosted N p) ≤ ∑ p ∈ hot N, boosted N p := by
    rw [hot, sum_filter]
    refine sum_le_sum fun p _ => ?_
    split
    · exact le_rfl
    · exact le_of_not_gt ‹¬ 0 < boosted N p›
  unfold bonus
  linarith only [he, hp]

private theorem error_le (hn : threshold ≤ N) :
    0.566 * (H N / 10^150) ≤ H N / 10^107 := by
  linarith only [P13.hpos (above hn)]

theorem mass (hn : threshold ≤ N)
    (h : ∀ p ∈ V20.survivors N, BM19.boosted N p ≤ 0.283) :
    Base58.bonus N ≤ 0.283 * ((Base58.hot N).card : ℝ) + H N / 10^107 :=
  (bonus_clean hn h).trans (add_le_add (sum_cap h (hot_subset N)) (error_le hn))

/-- Removing the bill leaves precisely the positive terms of rank below three. -/
theorem hot_cost (h : ∀ p ∈ V20.survivors N, boosted N p ≤ 0.283)
    (hf : ∀ p ∈ hot N, (N-p).primeFactorsList.length < 3 → Fits b170 (N-p)) :
    (∑ p ∈ hot N, boosted N p) ≤ 0.283 * (D b170 N : ℝ) + bill N := by
  have sub : hot N \ removed N ⊆ (primes N).filter (fun p => Fits b170 (N-p)) := by
    intro p hp
    obtain ⟨hh, hr⟩ := mem_sdiff.mp hp
    have hpr := (mem_filter.mp (mem_filter.mp (hot_subset N hh)).1).1
    exact mem_filter.mpr ⟨hpr, hf p hh (lt_of_not_ge fun hl => hr (mem_filter.mpr ⟨hh,hl⟩))⟩
  have hc : ((hot N \ removed N).card : ℝ) ≤ D b170 N :=
    Nat.cast_le.mpr (card_le_card sub)
  have hu := (sum_cap h (s := hot N \ removed N) (sdiff_subset.trans (hot_subset N))).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))
  rw [sum_sdiff_eq_sub (show removed N ⊆ hot N from filter_subset _ _)] at hu
  exact sub_le_iff_le_add.mp hu

theorem balance (hn : threshold ≤ N)
    (h : ∀ p ∈ V20.survivors N, BM19.boosted N p ≤ 0.283)
    (hf : ∀ p ∈ Base58.hot N, (N-p).primeFactorsList.length < 3 → Fits b170 (N-p)) :
    Base58.bonus N ≤ 0.283 * (D b170 N : ℝ) + Base58.bill N + H N / 10^107 :=
  (bonus_clean hn h).trans (add_le_add (hot_cost h hf) (error_le hn))

/-- Positivity forces a level-zero divisor, excluding the high sector.
A clean complement of rank below three therefore meets the ratio test. -/
theorem hot_fits (hn : threshold ≤ N) (hp : p ∈ hot N)
    (hl : (N-p).primeFactorsList.length < 3) : Fits b170 (N-p) := by
  obtain ⟨hc, hw⟩ := mem_filter.mp hp
  obtain ⟨hv, he⟩ := mem_inter.mp hc
  have hr := (mem_filter.mp hv).2
  have hstart : (Anchor57.start N p).Nonempty := by
    by_contra! hempty
    simp [boosted, hempty] at hw
  obtain ⟨r, hr'⟩ := hstart
  have hcore : p ∈ Thin.core N := by
    refine mem_filter.mpr ⟨he, hr, ?_⟩
    intro hh
    have hmem := start_subset (Exceptions.conditions he hr).2.1 hr'
    have high := Q13.high_level N (N-p) (tower_facts.2.1.trans hn) hh r hmem
    have low : Tables.level N r = 0 := (mem_filter.mp (mem_filter.mp hr').1).2
    omega
  apply (CoreFits.two_iff hn hcore).mp
  by_contra ht
  have ha : p ∈ Angle.live N := mem_filter.mpr ⟨he, hr, ht⟩
  exact (Pricing.live_rank hn ha).1.not_gt hl

theorem mass_sharp (hn : threshold ≤ N) :
    bonus N ≤ 0.283 * ((hot N).card : ℝ) + 0.566 * (H N / 10^150) := by
  have h : ∀ p ∈ V20.survivors N, boosted N p ≤ 0.283 := fun _ hp => boosted_le hp
  exact (bonus_clean hn h).trans (add_le_add (sum_cap h (hot_subset N)) le_rfl)

theorem balance_sharp (hn : threshold ≤ N) :
    bonus N ≤ 0.283 * (D b170 N : ℝ) + bill N + 0.566 * (H N / 10^150) := by
  have h : ∀ p ∈ V20.survivors N, boosted N p ≤ 0.283 := fun _ hp => boosted_le hp
  exact (bonus_clean hn h).trans (add_le_add (hot_cost h (fun _ => hot_fits hn)) le_rfl)

end Article169.BN09
