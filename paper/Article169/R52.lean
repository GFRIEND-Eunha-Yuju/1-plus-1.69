import Article169.Cut

/-! Density bounds for odd primes below a strict logarithmic cutoff. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.R52
open Finset Real

variable {N z : ℕ}

/-- Separate the initial product through 101 from the remaining prime interval. -/
private theorem density_split (h : 101 ≤ z - 1) :
    Q11.density ((primes z).erase 2) =
      Q11.density ((101 : ℕ).primesLE.erase 2) * Window.V 101 (z - 1) := by
  have he : (primes z).erase 2 =
      (101 : ℕ).primesLE.erase 2 ∪ ((z - 1).primesLE \ (101 : ℕ).primesLE) := by
    rw [show primes z = (z - 1).primesLE from Nat.primesBelow_eq_primesLE_sub_one z]
    ext p
    simp only [mem_erase, mem_union, mem_sdiff]
    by_cases hp : p ∈ (101 : ℕ).primesLE
    · simp [hp, Nat.primesLE_mono h hp]
    · have hne : p ≠ 2 := fun e ↦ hp (e ▸ Nat.mem_primesLE.mpr ⟨by decide, Nat.prime_two⟩)
      simp [hp, hne]
  have hd : Disjoint ((101 : ℕ).primesLE.erase 2)
      ((z - 1).primesLE \ (101 : ℕ).primesLE) :=
    disjoint_left.mpr fun _ hp hq ↦ (mem_sdiff.mp hq).2 (mem_of_mem_erase hp)
  rw [he, Window.V, Q11.density, Q11.density, Q11.density, prod_union hd]

/-- Control the density in terms of the logarithm of the strict cutoff itself. -/
theorem density_bound (hn : threshold ≤ N) (hz : 3 ≤ z) (hz' : 0.01 * log N ≤ log z)
    (hint : Window.B 101 ≤ 4.19 ∧ Q11.density ((101 : ℕ).primesLE.erase 2) ≤ 0.15756) :
    Q11.density ((primes z).erase 2) * log z ≤ 0.82 := by
  let m := z - 1
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by unfold m; omega)
  have hzm : (z : ℝ) ≤ 2 * m := by exact_mod_cast (show z ≤ 2 * m by unfold m; omega)
  have hlog := log_le_log (by exact_mod_cast (show 0 < z by omega) : (0 : ℝ) < z) hzm
  rw [log_mul (by norm_num) hm.ne'] at hlog
  have hl : 10 ^ 14 ≤ log z := by linarith only [hz', Sector.at_tower hn]
  have hml : 0.9999 * log z ≤ log m := by linarith only [hl, hlog, log_two_lt_d9]
  have h101 : 101 ≤ m := by
    exact_mod_cast (show (101 : ℝ) ≤ m by linarith only [hl, hml, log_le_sub_one_of_pos hm])
  have hw := (Window.weighted (by decide : 2 ≤ 101) h101).2
  have hv := Window.V_nonneg 101 m
  have hB := hml.trans (sub_le_iff_le_add.mp (Window.bracket (by omega : 2 ≤ m)).1)
  have hu : Window.V 101 m * log z ≤ 5.2 := by
    linarith only [hw, hint.1, mul_le_mul_of_nonneg_left hB hv]
  rw [density_split h101, mul_assoc]
  exact (mul_le_mul hint.2 hu (mul_nonneg hv (by linarith only [hl]))
    (by norm_num)).trans (by norm_num)

/-- Transfer the bound to the ambient logarithm at any admissible slope. -/
theorem density_bound_div {b : ℝ} (hn : threshold ≤ N) (hz : 3 ≤ z) (hb : 0.01 ≤ b)
    (hz' : b * log N ≤ log z)
    (hint : Window.B 101 ≤ 4.19 ∧ Q11.density ((101 : ℕ).primesLE.erase 2) ≤ 0.15756) :
    Q11.density ((primes z).erase 2) * log N ≤ 0.82 / b := by
  have hl : 0 ≤ log N := by linarith only [Sector.at_tower hn]
  have hd := Q11.density_nonneg ((primes z).erase 2) fun _ h ↦
    (mem_filter.mp (mem_of_mem_erase h)).2
  rw [le_div_iff₀ (by linarith only [hb]), mul_assoc, mul_comm (log N) b]
  exact (mul_le_mul_of_nonneg_left hz' hd).trans
    (density_bound hn hz ((mul_le_mul_of_nonneg_right hb hl).trans hz') hint)

end Article169.R52
