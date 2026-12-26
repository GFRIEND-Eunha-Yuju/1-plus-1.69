import Route52.Dominance
import Route52.L07

/-! Uniform comparison of all two-form supports with a harmonic divisor sum. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000
open scoped Classical
namespace Article169.WeightCompare
open Finset Real Dominance
variable {N D p r : ℕ}

theorem ratio_pos (hp : p.Prime) : 0 < ratio p := by
  obtain ⟨_,hl,hu⟩ := prime_rate hp
  exact div_pos (sub_pos.mpr (hl.trans_lt hu)) (sub_pos.mpr hu)

theorem ratio_le (h : 7 ≤ p) : ratio p ≤ L07.factor p := by
  have ht : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hp : 2 < (p:ℝ) := by exact_mod_cast (show 2 < p by omega)
  have ha : 0 < (p:ℝ) := by linarith
  have hs : 0 < (p:ℝ)-2 := by linarith
  rw [ratio,rate,ite_eq_right (by omega : ¬p ≤ 5),Y15.a,ite_eq_right ht,L07.factor,
    show 1-(2:ℝ)/p = ((p:ℝ)-2)/p by field_simp]
  field_simp
  nlinarith only [ha]

theorem small (r : ℕ) : (∏ p ∈ primes r with ¬ 7 ≤ p, ratio p) ≤ 10 := by
  have sub : (primes r).filter (fun p => ¬ 7 ≤ p) ⊆ ({2,3,5} : Finset ℕ) := by
    intro q hq
    obtain ⟨hq, h⟩ := mem_filter.mp hq
    have hp := (mem_filter.mp hq).2
    have h₁ := hp.two_le
    interval_cases q <;> simp
    all_goals norm_num at hp
  refine le_trans (prod_le_prod_of_subset_of_one_le₀ sub
    (fun _ hp => (ratio_pos (mem_filter.mp (mem_filter.mp hp).1).2).le) ?_) ?_
  · intro q hq _
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num [ratio,rate,Y15.a]
  · norm_num [ratio,rate,Y15.a]

theorem correction (r : ℕ) : (∏ p ∈ primes r, ratio p) ≤ 12.798 := by
  rw [← prod_filter_mul_prod_filter_not _ (fun p => 7 ≤ p)]
  have h : (∏ p ∈ primes r with 7 ≤ p, ratio p) ≤ 1.2798 := by
    refine le_trans (prod_le_prod₀ ?_ ?_) (L07.product_le r)
    · exact fun _ hp => (ratio_pos (mem_filter.mp (mem_filter.mp hp).1).2).le
    exact fun _ hp => ratio_le (mem_filter.mp hp).2
  refine (mul_le_mul h (small r) ?_ (by norm_num)).trans (by norm_num)
  exact prod_nonneg fun _ hp => (ratio_pos (mem_filter.mp (mem_filter.mp hp).1).2).le

theorem comparison (he : Even N) (r D : ℕ) : Selberg.G N r D ≤ 12.798 * model D := by
  refine (dominated he r D).trans ((Dominance.compare r D).trans (mul_le_mul
    (correction r) (mass_le r D) ?_ (by norm_num)))
  refine sum_nonneg fun s hs => prod_nonneg fun p hp => ?_
  obtain ⟨ha,hb,hc⟩ := prime_rate (Y15.all_prime hs hp)
  exact div_nonneg ha (sub_pos.mpr (hb.trans_lt hc)).le

end Article169.WeightCompare
