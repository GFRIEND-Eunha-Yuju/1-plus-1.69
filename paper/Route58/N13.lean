import Route58.Base58
import Route57.G02

/-! Positive boosted weight forces a first-band divisor and at most four factors. -/
set_option autoImplicit false
open scoped Classical
namespace Article169.BN13
open Finset
variable {N : ℕ}

/-- A first-band divisor rules out the high sector, where every factor has level 24. -/
theorem hot_core (hn : threshold ≤ N) : Base58.hot N ⊆ Thin.core N := by
  intro p hp
  obtain ⟨hm,hw⟩ := mem_filter.mp hp
  obtain ⟨hs,hc⟩ := mem_inter.mp hm
  have hr := (mem_filter.mp hs).2
  have hlt := (Exceptions.conditions hc hr).2.1
  refine mem_filter.mpr ⟨hc,hr,fun h => ?_⟩
  have he : Anchor57.start N p = ∅ := by
    apply eq_empty_of_forall_notMem
    intro r hmem
    have hzero := (mem_filter.mp (mem_filter.mp hmem).1).2
    have hlevel := Q13.high_level N (N-p) (tower_facts.2.1.trans hn) h r
      (BM19.start_subset hlt hmem)
    omega
  simp [BM19.boosted,he] at hw

/-- A positive complement of length below three satisfies the target ratio. -/
theorem fit (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ Base58.hot N)
    (hl : (N-p).primeFactorsList.length < 3) : Fits b170 (N-p) := by
  have hc := hot_core hn hp
  apply (CoreFits.two_iff hn hc).mp
  by_contra ht
  obtain ⟨hm,hr,_⟩ := mem_filter.mp hc
  have h : p ∈ Angle.live N := mem_filter.mpr ⟨hm,hr,ht⟩
  exact hl.not_ge (Pricing.live_rank hn h).1

/-- At five factors the strict size budget exhausts the full boosted credit. -/
theorem late (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ Base58.hot N) :
    (N-p).primeFactorsList.length ≤ 4 := by
  obtain ⟨hc,hw⟩ := mem_filter.mp hp
  have hcost : 0 < 0.4725 - Base57.cost N p :=
    pos_of_mul_pos_right hw (Nat.cast_nonneg _)
  have hs := BG02.score_lt hn hc
  unfold Base57.score Base57.y at hs
  by_contra! h
  have h5 : (5:ℝ) ≤ (N-p).primeFactorsList.length := by
    exact_mod_cast (show 5 ≤ (N-p).primeFactorsList.length from h)
  linarith only [hs,hcost,h5]

end Article169.BN13
