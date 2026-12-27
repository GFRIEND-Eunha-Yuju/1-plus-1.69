import Close85
/-! Reduce each prime-product twist to one-dimensional prime character sums.
The restriction rt ≤ N is exact. The upper endpoint is the integer N / r. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
open scoped Classical
namespace Article169.Product86
open Product85 Finset Real
variable {N q : ℕ}

def primePrefix (N : ℕ) (χ : DirichletCharacter ℂ q) (y : ℕ) : ℂ :=
  ∑ p ∈ (OffDiagonal.outer N).filter (fun t => t ≤ y), χ p

theorem decompose (N : ℕ) (χ : DirichletCharacter ℂ q) :
    twist N χ = ∑ r ∈ OffDiagonal.outer N, χ r * primePrefix N χ (N/r) := by
  unfold twist region
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro r hr
  have hr0 := (mem_filter.mp (mem_filter.mp hr).1).2.pos
  unfold primePrefix
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [Nat.le_div_iff_mul_le hr0,Nat.mul_comm t r]
  simp [mul_ite]

theorem outside (N : ℕ) (χ : DirichletCharacter ℂ q) {y : ℕ}
    (hy : log y ≤ 0.41175 * log N) : primePrefix N χ y = 0 := by
  have ht : (OffDiagonal.outer N).filter (fun t => t ≤ y) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hpy⟩ := mem_filter.mp hp
    have hpos : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.pos
    exact (not_lt.mpr ((log_le_log hpos (Nat.cast_le.mpr hpy)).trans hy))
      (mem_filter.mp hp).2
  rw [primePrefix,ht,sum_empty]

theorem reciprocal (N : ℕ) :
    ∑ r ∈ OffDiagonal.outer N, (r:ℝ)⁻¹ ≤ 1 + log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) h
  intro r hr
  obtain ⟨hr,_⟩ := mem_filter.mp hr
  obtain ⟨hr,ht⟩ := mem_filter.mp hr
  exact mem_Icc.mpr ⟨ht.pos,(mem_range.mp hr).le⟩

theorem scaled (χ : DirichletCharacter ℂ q) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : ℕ, y ≤ N → 0.41175 * log N < log y → ‖primePrefix N χ y‖ ≤ c * y) :
    ‖twist N χ‖ ≤ c * N * (1+log N) := by
  rw [decompose]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (reciprocal N) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  have h0 := (mem_filter.mp (mem_filter.mp hr).1).2.pos
  have hr' : (0:ℝ) < r := by exact_mod_cast h0
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  rcases le_or_gt (log (N/r : ℕ)) (0.41175 * log N) with hl|hl
  · rw [outside N χ hl, norm_zero]; positivity
  refine (h _ (Nat.div_le_self N r) hl).trans ?_
  rw [mul_assoc,← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hc
  exact (le_div_iff₀ hr').mpr (by exact_mod_cast Nat.div_mul_le_self N r)

theorem ordinary (hn : threshold ≤ N) (χ : DirichletCharacter ℂ q)
    (h : ∀ y : ℕ, y ≤ N → 0.41175 * log N < log y →
      ‖primePrefix N χ y‖ ≤ 10^7 * (y:ℝ) / log N ^ 13) :
    ‖twist N χ‖ ≤ 10^8 * (N:ℝ) / log N ^ 12 := by
  have hL := Sector.at_tower hn
  have h0 : 0 < log N := by linarith only [hL]
  refine (scaled (N:=N) χ (c:=10^7 / log N^13) (by positivity)
    (fun y hy hl => (h y hy hl).trans_eq (by ring))).trans ?_
  have hne : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := above hn; omega)
  field_simp
  linarith only [hL]

#print axioms decompose
#print axioms ordinary
end Article169.Product86
