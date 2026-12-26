import Article169.M50

/-! The prime support of the Selberg mass and cancellation of the singular series. -/

set_option autoImplicit false
namespace Article169.M57
open Article169.M50 Finset Real Y15

variable {N p : ℕ}

/-- The odd support includes prime divisors even above the cutoff. -/
theorem mem_box_iff :
    p ∈ box N ↔ p.Prime ∧ 2 < p ∧ (p ≤ Level.cap N ∨ p ∈ N.primeFactors) := by
  constructor
  · intro hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨hne, hle⟩ := mem_erase.mp h
      obtain ⟨hc, hpr⟩ := Nat.mem_primesLE.mp hle
      exact ⟨hpr, lt_of_le_of_ne hpr.two_le hne.symm, Or.inl hc⟩
    · exact ⟨X02.divisor_prime h, (mem_filter.mp h).2, Or.inr (mem_filter.mp h).1⟩
  · rintro ⟨hpr, ho, hc | hd⟩
    · exact mem_union_left _ (mem_erase.mpr ⟨ho.ne', Nat.mem_primesLE.mpr ⟨hc, hpr⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hd, ho⟩)

theorem box_spec (N : ℕ) : ∀ p ∈ box N, p.Prime ∧ 2 < p := by
  intro p hp
  obtain ⟨hpr, ho, _⟩ := mem_box_iff.mp hp
  exact ⟨hpr, ho⟩

theorem divisors_subset_box (N : ℕ) : X02.divisors N ⊆ box N :=
  fun _ hp ↦ mem_union_right _ hp

theorem two_notMem_box (N : ℕ) : 2 ∉ box N :=
  fun hp ↦ lt_irrefl _ (box_spec N 2 hp).2

theorem S_spec (N : ℕ) : ∀ p ∈ S N, p.Prime := by
  intro p hp
  rcases mem_insert.mp hp with rfl | h
  · exact Nat.prime_two
  · exact (box_spec N p h).1

/-- The full support contains the inclusive prime interval, even for a small cutoff. -/
theorem cap_subset_S (N : ℕ) : (Level.cap N).primesLE ⊆ S N := by
  intro p hp
  by_cases h : p = 2
  · exact mem_insert.mpr (Or.inl h)
  exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨h, hp⟩))

theorem mem_S_iff (hn : threshold ≤ N) :
    p ∈ S N ↔ p.Prime ∧ (p ≤ Level.cap N ∨ p ∣ N) := by
  have hcap : 2 ≤ Level.cap N := by
    have h := Level.twice hn
    have hD := K14.two_le_D hn
    omega
  constructor
  · intro hp
    refine ⟨S_spec N p hp, ?_⟩
    rcases mem_insert.mp hp with rfl | h
    · exact Or.inl hcap
    exact (mem_box_iff.mp h).2.2.imp_right Nat.dvd_of_mem_primeFactors
  · rintro ⟨hpr, hle | hd⟩
    · exact cap_subset_S N (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
    by_cases h : p = 2
    · exact mem_insert.mpr (Or.inl h)
    have hN := above hn
    exact mem_insert_of_mem (mem_box_iff.mpr ⟨hpr, lt_of_le_of_ne hpr.two_le (Ne.symm h),
      Or.inr (Nat.mem_primeFactors.mpr ⟨hpr, hd, by omega⟩)⟩)

theorem a_bounds (he : Even N) : ∀ p ∈ S N, 0 < a N p ∧ a N p < 1 :=
  fun p hp ↦ a_mem_Ioo he (S_spec N p hp)

/-- At the even prime the two forbidden classes coincide, giving a factor of two. -/
theorem A_S (he : Even N) : M50.A N (S N) = 2 * M50.A N (box N) := by
  have htwo : (1 - a N 2)⁻¹ = 2 := by norm_num [a, even_iff_two_dvd.mp he]
  rw [M50.A, S, prod_insert (two_notMem_box N), htwo, M50.A]

/-- Cancel every odd local factor before estimating the remaining Euler product. -/
theorem cancel (he : Even N) :
    CN N * M50.A N (S N) ≤ 2 * (∏ p ∈ box N, X02.factor p) ^ 2 := by
  rw [A_S he, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (Z09.cancel N (box N) (box_spec N) (divisors_subset_box N)) (by norm_num)

theorem A_bound_sharp (he : Even N)
    (hb : ∏ p ∈ box N, X02.factor p ≤ 0.252 * log N) :
    CN N * M50.A N (S N) ≤ 0.127008 * (log N)^2 := by
  have hp := X02.factor_prod_nonneg (s := box N) fun p h ↦ (box_spec N p h).1
  refine (cancel he).trans ?_
  calc
    _ ≤ 2 * (0.252 * log N)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hb 2) (by norm_num)
    _ = _ := by ring

theorem A_bound (hn : threshold ≤ N) (he : Even N)
    (hb : ∏ p ∈ box N, X02.factor p ≤ 0.252 * log N) :
    CN N * M50.A N (S N) ≤ 0.1271 * (log N)^2 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  exact (A_bound_sharp he hb).trans (mul_lt_mul_of_pos_right (by norm_num)
    (pow_pos hl 2)).le

end Article169.M57
