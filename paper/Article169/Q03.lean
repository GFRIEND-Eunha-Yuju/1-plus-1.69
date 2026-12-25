import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q03
open Tables

def reduced (N : ℕ) (d : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (primes N).filter (fun p ↦ ¬ Two (N-p)), max (W N (N-p) - d (N-p)) 0

def charge (N : ℕ) (d : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (primes N).filter (fun p ↦ ¬ Two (N-p)), d (N-p)

theorem loss_le (N : ℕ) (d : ℕ → ℝ) (hd : ∀ m, 0 ≤ d m) :
    loss N (W N) ≤ reduced N d + charge N d := by
  unfold loss reduced charge
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ max_le ?_ ?_
  · exact sub_le_iff_le_add.mp (le_max_left _ _)
  · exact add_nonneg (le_max_right _ _) (hd _)

theorem angular (N : ℕ) (d : ℕ → ℝ) (e₁ e₂ : ℝ) (hd : ∀ m, 0 ≤ d m)
    (h1 : reduced N d ≤ (P + 18*e₁)*H N) (h2 : charge N d ≤ (A + 18*e₂)*H N) :
    Tables.Angular N (e₁+e₂) := by
  unfold Tables.Angular
  refine (loss_le N d hd).trans ((add_le_add h1 h2).trans ?_)
  exact le_of_eq (by ring)

theorem interpolate (w d D : ℝ) (hd : 0 ≤ d) (hD : d ≤ D) :
    max (w - d) 0 ≤ (1 - d / D) * max w 0 + (d / D) * max (w - D) 0 := by
  rcases (hd.trans hD).eq_or_lt with h | h
  · subst D
    simp [le_antisymm hD hd]
  have ht : 0 ≤ d / D := div_nonneg hd h.le
  have hs : 0 ≤ 1 - d / D := sub_nonneg.mpr ((div_le_one h).mpr hD)
  apply max_le
  · calc
      w - d = (1 - d / D) * w + (d / D) * (w - D) := by field_simp; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
  · exact add_nonneg (mul_nonneg hs (le_max_right _ _)) (mul_nonneg ht (le_max_right _ _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
example : Nat.Prime 23 ∧ 95 - 23 = (2 : ℕ)^3 * 3^2 ∧
    (2 : ℕ)^46 > 95^7 ∧ (2 : ℕ)^6 < 95 ∧ (3 : ℕ)^13 > 95^3 ∧ (3 : ℕ)^800 < 95^193 ∧
    edges.getD 5 0 ≤ 7/46 ∧ (1 : ℚ)/6 ≤ edges.getD 6 0 ∧
    edges.getD 12 0 ≤ 3/13 ∧ (193 : ℚ)/800 ≤ edges.getD 13 0 ∧
    units [5, 12] = -1 := by decide +kernel

end Article169.Q03
