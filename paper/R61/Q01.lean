import R61.Base61

/-! Basic support and cardinality estimates for the mixed strip. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Base61
open Finset Base60 Anchor57 Base59 Base57
variable {N p q : ℕ}

/-- Membership in `middle` is exactly strip membership together with the
corresponding divisibility condition. -/
theorem middle_mem_iff : q ∈ middle N p ↔ q ∈ BQ12.strip N ∧ q ∣ N - p := by
  simp only [middle, mem_filter]

/-- Every middle divisor lies in the BQ12 strip. -/
theorem middle_subset_strip : middle N p ⊆ BQ12.strip N := by
  intro q hq
  exact (middle_mem_iff (N := N) (p := p) (q := q)).mp hq |>.1

/-- Every middle divisor divides the shifted integer. -/
theorem middle_dvd (hq : q ∈ middle N p) : q ∣ N - p := by
  exact (middle_mem_iff (N := N) (p := p) (q := q)).mp hq |>.2

/-- The middle count is bounded above by the size of the ambient strip. -/
theorem c_upper : c N p ≤ (BQ12.strip N).card := by
  unfold c
  exact card_le_card (middle_subset_strip (N := N) (p := p))

/-- The middle count is nonnegative. -/
theorem c_lower : 0 ≤ c N p := by
  exact Nat.zero_le _

/-- A strip subset whose elements all divide `N-p` gives a lower bound for `c`. -/
theorem c_lower_of_subset (s : Finset ℕ) (hs : s ⊆ BQ12.strip N)
    (hd : ∀ q ∈ s, q ∣ N - p) : s.card ≤ c N p := by
  unfold c
  apply card_le_card
  intro q hq
  exact (middle_mem_iff (N := N) (p := p) (q := q)).mpr ⟨hs hq, hd q hq⟩

/-- The natural-number lower and upper estimates for `c`. -/
theorem c_bounds : 0 ≤ c N p ∧ c N p ≤ (BQ12.strip N).card := by
  exact ⟨c_lower, c_upper⟩

/-- The same estimates after casting to the reals. -/
theorem c_bounds_real : 0 ≤ (c N p : ℝ) ∧
    (c N p : ℝ) ≤ ((BQ12.strip N).card : ℝ) := by
  exact ⟨by exact_mod_cast c_lower, by exact_mod_cast c_upper⟩

end Article169.Base61
