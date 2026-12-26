import Route57.Anchor57

/-! A level-zero divisor excludes the high sector from the anchored count. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.BM05
open Finset Anchor57

variable {N : ℕ}

/-- Every prime factor in the high sector has level 24, so the sum over
starting factors is empty. -/
theorem high_zero (hN : 4 ≤ N) {p : ℕ} (h : Sector.high (N-p) N) :
    Anchor57.weight N p = 0 := by
  have hm := (Q13.high_rough N (N-p) hN h).1
  have hs : start N p = ∅ := by
    apply eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨hb, hd⟩ := mem_filter.mp hr
    obtain ⟨hl, hzero⟩ := mem_filter.mp hb
    have hpr := (F18.mem_late.mp (mem_filter.mp hl).1).1
    have hfac := Nat.mem_primeFactors.mpr ⟨hpr, hd, show N-p ≠ 0 by omega⟩
    have hlevel := Q13.high_level N (N-p) hN h r hfac
    omega
  rw [Anchor57.weight, hs, sum_empty]

theorem survivors_core (hn : threshold ≤ N) : Anchor57.survivors N ⊆ Thin.core N := by
  intro p hp
  obtain ⟨hm,hw⟩ := mem_filter.mp hp
  obtain ⟨hs,hc⟩ := mem_inter.mp hm
  exact mem_filter.mpr ⟨hc, (mem_filter.mp hs).2,
    fun h => hw.ne' (high_zero (tower_facts.2.1.trans hn) h)⟩

/-- On the anchored set every two-factor complement satisfies the target ratio. -/
theorem fits (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ Anchor57.survivors N)
    (h : Two (N-p)) : Fits b170 (N-p) :=
  (CoreFits.two_iff hn (survivors_core hn hp)).mp h

/-- Only ranks three and four need to be deducted from the anchored count. -/
theorem split (hn : threshold ≤ N)
    (hlen : ∀ p ∈ Anchor57.survivors N, (N-p).primeFactorsList.length ≤ 4) :
    (Anchor57.survivors N).card ≤ D b170 N + (Anchor57.bad N 3).card +
      (Anchor57.bad N 4).card := by
  let good := (primes N).filter fun p => Fits b170 (N-p)
  have sub : survivors N ⊆ (good ∪ bad N 3) ∪ bad N 4 := by
    intro p hp
    obtain ⟨hc,hr,_⟩ := mem_filter.mp (survivors_core hn hp)
    by_cases ht : Two (N-p)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨(mem_sdiff.mp hc).1, fits hn hp ht⟩))
    have hlive : p ∈ Angle.live N := mem_filter.mpr ⟨hc,hr,ht⟩
    have hlo := (Pricing.live_rank hn hlive).1
    have hhi := hlen p hp
    by_cases h3 : (N-p).primeFactorsList.length = 3
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h3⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, by omega⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le good (bad N 3)) le_rfl))

end Article169.BM05
