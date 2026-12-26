import Route57.Anchor57

/-! Level support for a label-zero prime paired with a prime in any low band. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Article169.BM07
open Finset Real Sift Anchor57

variable {N i : ℕ}

/-- The ordinary cutoff never increases the prescribed pair level. -/
theorem level_eq (hn : threshold ≤ N) (hi : i < 16) :
    Kernel53.level N ordinary (levelD N i) = levelD N i := by
  have hedge : ∀ j ∈ range 16, Tables.edges.getD (j+1) 0 ≤ (589:ℚ)/2000 := by
    decide +kernel
  have hu := (Rat.cast_le (K := ℝ)).mpr (hedge i (mem_range.mpr hi))
  push_cast at hu
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  apply max_eq_right
  unfold Core53.z levelD
  apply rpow_le_rpow_of_exponent_le hN
  unfold ordinary Range52.edge
  linarith only [hu]

private theorem band_lt (hn : threshold ≤ N) (hi : i < 16) {p : ℕ}
    (hp : p ∈ J12a.band N i) : (p:ℝ) < (N:ℝ)^(Range52.edge (i+1)) := by
  have h : p < Cut.z N (Range52.edge (i+1)) :=
    mem_range.mp (mem_filter.mp (mem_sdiff.mp (BL09.band_subset hn hi hp)).1).1
  exact Nat.lt_ceil.mp h

/-- The anchor, second prime and remaining level fit the common distribution range. -/
theorem size (hn : threshold ≤ N) {i : ℕ} (hi : i < 16) {t : Finset ℕ}
    (ht : t ∈ Anchor57.bag N i) :
    (Sift.modulus t:ℝ) * Kernel53.level N Sift.ordinary (Anchor57.levelD N i) ≤
      (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨⟨p,q⟩, hpq, rfl⟩ := mem_image.mp ht
  obtain ⟨hpair, hne⟩ := mem_filter.mp hpq
  obtain ⟨hp,hq⟩ := mem_product.mp hpair
  have hN : 0 < (N:ℝ) := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hp' := band_lt hn (by decide : 0 < 16) hp
  have hq' := band_lt hn hi hq
  rw [show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge, Tables.edges, List.getD]] at hp'
  change (modulus {p,q}:ℝ) * _ ≤ _
  rw [modulus, prod_pair (show p ≠ q from hne), Nat.cast_mul, level_eq hn hi, levelD]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hp'.le hq'.le (by positivity)
    (by positivity)) (by positivity)).trans ?_
  rw [← rpow_add hN, ← rpow_add hN]
  exact le_of_eq (congrArg (fun x : ℝ => (N:ℝ)^x) (by ring))

end Article169.BM07
