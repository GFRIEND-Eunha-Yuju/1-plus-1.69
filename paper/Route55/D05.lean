import Route55.Duo55
import Route55.L09

/-! The reciprocal totient mass of unordered pairs in the first three bands. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.BD05
open Finset Sift Duo55

variable {N : ℕ}

theorem early_prime (N : ℕ) : ∀ q ∈ early N, q.Prime :=
  fun _ h => (F18.mem_late.mp (mem_filter.mp (mem_filter.mp h).1).1).1

/-- Each pair contributes the product of its two local Euler factors. -/
theorem reciprocal_euler (N : ℕ) :
    reciprocal N = ∑ t ∈ duo N, ∏ q ∈ t, 1 / ((q : ℝ) - 1) := by
  refine sum_congr rfl fun t ht => ?_
  exact (Z13.rho_eq (s := t) fun q h => early_prime N q ((mem_powersetCard.mp ht).1 h)).symm

/-- Partition by label before applying the certified band widths. -/
theorem early_mass (hn : threshold ≤ N) :
    Z10.mass (early N) ≤ 0.435286014 := by
  have hm : ∀ q ∈ early N, Tables.level N q ∈ range 3 :=
    fun _ h => mem_range.mpr (mem_filter.mp h).2
  have hw : (∑ i ∈ range 3, BL09.width i) ≤ (435286014 / 10^9 : ℚ) := by
    decide +kernel
  have hw' := (Rat.cast_le (K := ℝ)).mpr hw
  push_cast at hw'
  unfold Z10.mass
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (hw'.trans (by norm_num))
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  have hs : (early N).filter (fun q => Tables.level N q = i) = J12a.band N i := by
    ext q
    simp only [early, J12a.band, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_lt hi'⟩, h.2⟩⟩
  rw [hs]
  exact BL09.band_numeric hn (by omega)

/-- The second Euler layer counts each distinct pair once. -/
theorem half_square (N : ℕ) :
    reciprocal N ≤ Z10.mass (early N) ^ 2 / 2 := by
  change Z10.layer (early N) 2 ≤ _
  simpa only [Nat.factorial_two, Nat.cast_ofNat] using Z10.layer_le (early N) (early_prime N) 2

theorem harmonic (hn : threshold ≤ N) : Duo55.reciprocal N ≤ 0.09475 := by
  have h := pow_le_pow_left₀ (Z10.mass_nonneg _ (early_prime N)) (early_mass hn) 2
  exact (half_square N).trans ((div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans
    (by norm_num))

end Article169.BD05
