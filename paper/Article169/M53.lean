import Article169.M50

/-! Normalization and insertion rules for the finite Selberg moments. -/

set_option autoImplicit false
namespace Article169.M53
open Article169.M50 Finset Real Y05 Y15

variable {N p : ℕ} {s u : Finset ℕ}

/-- Each subset of the prime support has strictly positive weight. -/
theorem g_pos_of_mem (hs : ∀ p ∈ s, p.Prime) (he : Even N) (hu : u ∈ s.powerset) :
    0 < g (a N) u :=
  Y05.g_pos fun p hp => a_mem_Ioo he (hs p (mem_powerset.mp hu hp))

theorem g_nonneg (hs : ∀ p ∈ s, p.Prime) (he : Even N) (hu : u ∈ s.powerset) :
    0 ≤ g (a N) u :=
  (g_pos_of_mem hs he hu).le

theorem A_pos (hs : ∀ p ∈ s, p.Prime) (he : Even N) : 0 < M50.A N s :=
  prod_pos fun p hp => inv_pos.mpr (sub_pos.mpr (a_mem_Ioo he (hs p hp)).2)

/-- Summing over both choices at each prime gives the full Euler product. -/
theorem full_mass (hs : ∀ p ∈ s, p.Prime) (he : Even N) :
    (∑ u ∈ s.powerset, g (a N) u) = M50.A N s := by
  unfold g M50.A
  rw [← prod_one_add]
  refine prod_congr rfl fun p hp => ?_
  have hd := sub_pos.mpr (a_mem_Ioo he (hs p hp)).2
  field_simp
  ring

/-- The zeroth moment includes the empty subset and all zero deviations. -/
theorem M_zero (hs : ∀ p ∈ s, p.Prime) (he : Even N) : M N s 0 = M50.A N s := by
  simpa only [M, pow_zero, mul_one] using full_mass hs he

@[simp] theorem A_insert (hp : p ∉ s) :
    M50.A N (insert p s) = (1 - a N p)⁻¹ * M50.A N s := by
  rw [M50.A, prod_insert hp, M50.A]

@[simp] theorem V_insert (hp : p ∉ s) :
    V N (insert p s) = v N p + V N s := by
  rw [V, sum_insert hp, V]

@[simp] theorem C_insert (hp : p ∉ s) :
    C N (insert p s) = c N p + C N s := by
  rw [C, sum_insert hp, C]

@[simp] theorem K_insert (hp : p ∉ s) :
    K N (insert p s) = k N p + K N s := by
  rw [K, sum_insert hp, K]

@[simp] theorem mu_insert (hp : p ∉ s) :
    mu N (insert p s) = t N p * a N p + mu N s := by
  rw [mu, sum_insert hp, mu]

end Article169.M53
