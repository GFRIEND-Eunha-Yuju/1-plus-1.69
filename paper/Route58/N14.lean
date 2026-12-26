import Route58.Base58

/-! Pointwise bounds for the boosted weight on the positive clean pool. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.BN14
open Finset Anchor57

variable {N : ℕ}

/-- The survivor bound at the stated threshold. -/
theorem upper (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ V20.survivors N) :
    BM19.boosted N p ≤ 0.283 := by
  rw [R55.survivors_eq hn] at hp
  have hpool := (mem_filter.mp hp).1
  have hlt : p < N := mem_range.mp (mem_filter.mp (mem_filter.mp hpool).1).1
  exact (BM19.boosted_lt hlt).le

/-- Positivity excludes both an empty first band and three or more anchors.
The strict cap is smaller when two anchors occur. -/
theorem hot_cases {p : ℕ} (hp : p ∈ Base58.hot N) :
    ((start N p).card = 1 ∧ BM19.boosted N p < 0.283) ∨
    ((start N p).card = 2 ∧ BM19.boosted N p < 0.187) := by
  obtain ⟨hc,hpos⟩ := mem_filter.mp hp
  have hs := (mem_inter.mp hc).1
  have hlt : p < N := by
    have h := (mem_filter.mp hs).2.1
    omega
  have hne : (start N p).card ≠ 0 := by
    intro h
    simp [BM19.boosted,h] at hpos
  have hsmall : ¬ 3 ≤ (start N p).card :=
    fun h => hpos.asymm (BM19.boosted_negative hlt h)
  by_cases h : 2 ≤ (start N p).card
  · exact Or.inr ⟨by omega, BM19.boosted_multiple hlt h⟩
  exact Or.inl ⟨by omega, BM19.boosted_lt hlt⟩

/-- The anchor count bound needs no threshold or parity assumption. -/
theorem hot_card {p : ℕ} (hp : p ∈ Base58.hot N) :
    (Anchor57.start N p).card ≤ 2 := by
  rcases hot_cases hp with ⟨h,_⟩ | ⟨h,_⟩ <;> omega

end Article169.BN14
